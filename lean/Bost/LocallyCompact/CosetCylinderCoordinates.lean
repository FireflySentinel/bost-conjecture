module

public import Bost.LocallyCompact.CosetWindowSeparation
public import Bost.LocallyCompact.KernelMeasureSeparation
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology

namespace Bost.LocallyCompact.Timeline

variable {X : Type*} [DecidableEq X]

def decodeWindow (w : WindowCoordinates X) : Timeline X :=
  ⟨w.1,List.ofFn fun i : Fin w.2.1 => w.2.2 i.val⟩

omit [DecidableEq X] in
@[simp] theorem decodeWindow_windowCoordinates (o : X) (p : Timeline X) :
    decodeWindow (windowCoordinates o p) = p := by
  have hc : (List.ofFn fun i : Fin p.cuts.length => (p.cuts[i.val]?).getD (0,o)) = p.cuts := by
    apply List.ext_getElem (by simp)
    intro i hi hp
    simp only [List.getElem_ofFn,List.getElem?_eq_getElem hp,Option.getD_some]
  change (⟨p.initial,List.ofFn fun i : Fin p.cuts.length => (p.cuts[i.val]?).getD (0,o)⟩ : Timeline X) = p
  rw [hc]

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

omit [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
private theorem measurable_sample_fixedList {S L : Type*} [MeasurableSpace S]
    (q : S → ℝ) (hq : Measurable q) (f : L → S → ℝ × X) (hf : ∀ i, Measurable (f i))
    (l : List L) {x : S → X} (hx : Measurable x) :
    Measurable fun z => (⟨x z,l.map fun i => f i z⟩ : Timeline X).sample (q z) := by
  induction l generalizing x with
  | nil => exact hx
  | cons c l ih =>
    have he : Measurable (fun z => if (f c z).1 ≤ q z then (f c z).2 else x z) :=
      Measurable.ite (measurableSet_le (hf c).fst hq) (hf c).snd hx
    simpa only [sample,List.map_cons,List.foldl_cons] using ih he

omit [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
theorem measurable_decodeWindow_sample :
    Measurable fun z : WindowCoordinates X × ℝ => (decodeWindow z.1).sample z.2 := by
  let F (n : ℕ) (z : WindowCoordinates X × ℝ) :=
    (⟨z.1.1,List.ofFn fun i : Fin n => z.1.2.2 i.val⟩ : Timeline X).sample z.2
  have hF (n : ℕ) : Measurable (F n) := by
    have h := measurable_sample_fixedList Prod.snd measurable_snd
      (fun i : Fin n => fun z : WindowCoordinates X × ℝ => z.1.2.2 i.val)
      (fun i => (measurable_pi_apply i.val).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      (List.ofFn id) (measurable_fst.comp measurable_fst)
    simpa only [F,List.map_ofFn,Function.comp_def,id_eq] using h
  intro E hE
  have he : (fun z : WindowCoordinates X × ℝ => (decodeWindow z.1).sample z.2) ⁻¹' E =
      ⋃ n : ℕ, {z : WindowCoordinates X × ℝ | z.1.2.1 = n} ∩ F n ⁻¹' E := by
    ext z
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    refine ⟨fun h => ⟨z.1.2.1,rfl,h⟩,fun ⟨n,hn,h⟩ => ?_⟩
    change F z.1.2.1 z ∈ E
    rwa [hn]
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun (measurable_fst.snd.fst) measurable_const).inter (hF n hE)

theorem measurable_decoded_pathCylinder (φ : ℝ → ℝ) (hφ : Measurable φ) (v : X) :
    Measurable fun w : WindowCoordinates X => pathCylinder φ v (decodeWindow w) := by
  let f : WindowCoordinates X × ℝ → ℝ := fun z => φ z.2 * (if (decodeWindow z.1).sample z.2 = v then 1 else 0)
  have hf : Measurable f := (hφ.comp measurable_snd).mul
    (Measurable.ite (measurableSet_eq_fun measurable_decodeWindow_sample measurable_const) measurable_const measurable_const)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

abbrev WindowCylinderIndex (X : Type*) := X × {qr : ℚ × ℚ //
  tsupport (rationalCylinderBump qr.1 qr.2) ⊆ Ioo (-1:ℝ) 0}

theorem integrable_rationalCylinderBump (q r : ℚ) : Integrable (rationalCylinderBump q r) := by
  unfold rationalCylinderBump
  split
  · exact (ContDiffBump.continuous _).integrable_of_hasCompactSupport (ContDiffBump.hasCompactSupport _)
  · exact integrable_zero _ _ _

def normalizedCylinderCoordinates (w : WindowCoordinates X) : CylinderCoordinates (WindowCylinderIndex X) := fun j =>
  let φ := rationalCylinderBump j.2.val.1 j.2.val.2
  let B := ∫ t, ‖φ t‖
  ⟨pathCylinder φ j.1 (decodeWindow w)/(B+1),by
    have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
    have hnorm : ‖pathCylinder φ j.1 (decodeWindow w)‖ ≤ B := by
      unfold pathCylinder
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ => norm_nonneg _) (integrable_rationalCylinderBump _ _).norm ?_)
      exact ae_of_all _ fun t => by
        change ‖φ t * (if (decodeWindow w).sample t = j.1 then 1 else 0)‖ ≤ ‖φ t‖
        split <;> simp
    have hdiv : |pathCylinder φ j.1 (decodeWindow w)/(B+1)| ≤ 1 := by
      rw [abs_div,abs_of_nonneg (by linarith : 0 ≤ B+1),div_le_one (by linarith)]
      simpa only [Real.norm_eq_abs] using hnorm.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    exact abs_le.mp hdiv⟩

theorem measurable_normalizedCylinderCoordinates :
    Measurable (normalizedCylinderCoordinates : WindowCoordinates X → CylinderCoordinates (WindowCylinderIndex X)) := by
  refine Measurable.of_eval fun j => ?_
  exact ((measurable_decoded_pathCylinder _ (contDiff_rationalCylinderBump _ _).continuous.measurable j.1).div_const _).subtype_mk

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem eq_of_normalizedCylinderCoordinates_eq (o : X) (p q : Timeline X)
    (hp : p.cuts.Pairwise fun c d => c.1 < d.1) (hq : q.cuts.Pairwise fun c d => c.1 < d.1)
    (hpi : ∀ c ∈ p.cuts, c.1 ∈ Ioo (-1:ℝ) 0) (hqi : ∀ c ∈ q.cuts, c.1 ∈ Ioo (-1:ℝ) 0)
    (hpc : ChangesLabel p.initial p.cuts) (hqc : ChangesLabel q.initial q.cuts)
    (h : normalizedCylinderCoordinates (windowCoordinates o p) = normalizedCylinderCoordinates (windowCoordinates o q)) : p = q := by
  refine eq_of_reduced_pathCylinder_eq (by norm_num) p q hp hq hpi hqi hpc hqc ?_
  intro v u r hr
  let j : WindowCylinderIndex X := (v,⟨(u,r),hr⟩)
  have he := congrArg Subtype.val (congrFun h j)
  let B := ∫ t, ‖rationalCylinderBump u r t‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hv : (B+1) ≠ 0 := by linarith
  simp only [normalizedCylinderCoordinates,decodeWindow_windowCoordinates,j] at he
  change pathCylinder (rationalCylinderBump u r) v p/(B+1) = pathCylinder (rationalCylinderBump u r) v q/(B+1) at he
  exact ((div_mul_cancel₀ _ hv).symm.trans (congrArg (·*(B+1)) he)).trans (div_mul_cancel₀ _ hv)

end Bost.LocallyCompact.Timeline
