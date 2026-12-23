module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Module

@[expose] public section

noncomputable section
open MeasureTheory

namespace Bost.LocallyCompact

abbrev HaarLabel (G : Type*) := Unit ⊕ G

namespace HaarLabel

universe u

variable {G : Type*}

def star : HaarLabel G := Sum.inl ()

def ofGroup (g : G) : HaarLabel G := Sum.inr g

def groupValue [One G] : HaarLabel G → G := Sum.elim (fun _ => 1) id

@[simp] theorem groupValue_star [One G] : groupValue (star : HaarLabel G) = 1 := rfl

@[simp] theorem groupValue_ofGroup [One G] (g : G) : groupValue (ofGroup g) = g := rfl

def mul [Mul G] : HaarLabel G → HaarLabel G → HaarLabel G
  | Sum.inl _, y => y
  | Sum.inr g, Sum.inl _ => ofGroup g
  | Sum.inr g, Sum.inr h => ofGroup (g*h)

@[simp] theorem star_mul [Mul G] (g : HaarLabel G) : mul star g = g := rfl

@[simp] theorem mul_star [Mul G] (g : HaarLabel G) : mul g star = g := by cases g <;> rfl

@[simp] theorem mul_ofGroup [Mul G] (g h : G) : mul (ofGroup g) (ofGroup h) = ofGroup (g*h) := rfl

@[simp] theorem mul_eq_star [Mul G] (g h : HaarLabel G) :
    mul g h = star ↔ g = star ∧ h = star := by
  cases g with
  | inl g => cases g; simp [star, mul]
  | inr g => cases h <;> simp [mul, star, ofGroup]

theorem mul_assoc [Semigroup G] (g h k : HaarLabel G) : mul (mul g h) k = mul g (mul h k) := by
  cases g <;> cases h <;> cases k <;> simp [mul, ofGroup, _root_.mul_assoc]

@[simp] theorem groupValue_mul [Monoid G] (g h : HaarLabel G) :
    groupValue (mul g h) = groupValue g * groupValue h := by
  cases g <;> cases h <;> simp [mul, groupValue, ofGroup]

theorem continuous_groupValue [One G] [TopologicalSpace G] :
    Continuous (groupValue (G := G)) :=
  continuous_sum_dom.mpr ⟨continuous_const, continuous_id⟩

theorem measurable_groupValue [One G] [MeasurableSpace G] :
    Measurable (groupValue (G := G)) := measurable_const.sumElim measurable_id

instance [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G] :
    OpensMeasurableSpace (HaarLabel G) := opensMeasurableSpace_iff_forall_measurableSet.mpr
  fun _ h => measurableSet_sum_iff.mpr
    ⟨(h.preimage continuous_inl).measurableSet, (h.preimage continuous_inr).measurableSet⟩

def measure [MeasurableSpace G] (μ : Measure G) : Measure (HaarLabel G) :=
  Measure.dirac star + Measure.map ofGroup μ

theorem measurableEmbedding_ofGroup [MeasurableSpace G] : MeasurableEmbedding (ofGroup (G := G)) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩

instance [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ] : SigmaFinite (measure μ) := by
  let : SigmaFinite (Measure.map (ofGroup (G := G)) μ) := measurableEmbedding_ofGroup.sigmaFinite_map
  unfold measure
  infer_instance

theorem integral_split [MeasurableSpace G] {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [CompleteSpace R] {μ : Measure G} {f : HaarLabel G → R}
    (hf : Integrable f (measure μ)) (hs : StronglyMeasurable f) :
    (∫ g, f g ∂measure μ) = f star + ∫ g, f (ofGroup g) ∂μ := by
  obtain ⟨h₀,h₁⟩ := integrable_add_measure.mp hf
  rw [measure, integral_add_measure h₀ h₁, integral_dirac' _ _ hs,
    measurableEmbedding_ofGroup.integral_map]

@[simp] theorem measure_star [MeasurableSpace G] (μ : Measure G) :
    measure μ {star} = 1 := by
  have hleft : Sum.inl ⁻¹' ({star} : Set (HaarLabel G)) = Set.univ := by
    ext g
    cases g
    simp [star]
  have hm : Set.preimage (ofGroup (G := G)) {star} = ∅ := by
    ext g
    simp [star, ofGroup]
  have hs : MeasurableSet ({star} : Set (HaarLabel G)) := by
    rw [measurableSet_sum_iff, hleft]
    change MeasurableSet (Set.univ : Set Unit) ∧ MeasurableSet (ofGroup ⁻¹' {star})
    rw [hm]
    exact ⟨MeasurableSet.univ, MeasurableSet.empty⟩
  have hmap : (Measure.map (ofGroup (G := G)) μ) {star} = μ (ofGroup ⁻¹' {star}) :=
    Measure.map_apply measurable_inr hs
  rw [measure, Measure.add_apply, Measure.dirac_apply' _ hs, hmap, hm]
  simp

def patternMeasure [MeasurableSpace G] (μ : Measure G) : Bool → Measure (HaarLabel G)
  | false => Measure.dirac star
  | true => Measure.map ofGroup μ

instance [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ] (b : Bool) :
    SigmaFinite (patternMeasure μ b) := by
  cases b
  · exact inferInstanceAs (SigmaFinite (Measure.dirac (star : HaarLabel G)))
  · exact measurableEmbedding_ofGroup.sigmaFinite_map

theorem pi_measure_eq_sum_patterns [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ] (n : ℕ) :
    Measure.pi (fun _ : Fin n => measure μ) =
      ∑ b : Fin n → Bool, Measure.pi (fun i => patternMeasure μ (b i)) := by
  classical
  apply Measure.pi_eq
  intro s _
  rw [Measure.finsetSum_apply]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_sum (fun i : Fin n => fun b : Bool => patternMeasure μ b (s i))]
  congr 1
  funext i
  simp [patternMeasure, measure, Measure.add_apply, add_comm]

abbrev PatternSpace (G : Type u) : Bool → Type u
  | false => ULift.{u} Unit
  | true => G

instance [MeasurableSpace G] (b : Bool) : MeasurableSpace (PatternSpace G b) :=
  match b with
  | false => inferInstanceAs (MeasurableSpace (ULift Unit))
  | true => inferInstanceAs (MeasurableSpace G)

def patternEmbedding : (b : Bool) → PatternSpace G b → HaarLabel G
  | false => fun x => Sum.inl x.down
  | true => ofGroup

theorem measurableEmbedding_patternEmbedding [MeasurableSpace G] (b : Bool) :
    MeasurableEmbedding (patternEmbedding (G := G) b) := by
  cases b
  · exact (show MeasurableEmbedding (Sum.inl : Unit → HaarLabel G) from
      ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩).comp
      MeasurableEquiv.ulift.measurableEmbedding
  · exact measurableEmbedding_ofGroup

def nativeMeasure [MeasurableSpace G] (μ : Measure G) : (b : Bool) → Measure (PatternSpace G b)
  | false => Measure.dirac (ULift.up ())
  | true => μ

instance [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ] (b : Bool) :
    SigmaFinite (nativeMeasure μ b) := by
  cases b
  · exact inferInstanceAs (SigmaFinite (Measure.dirac (ULift.up ())))
  · exact ‹SigmaFinite μ›

@[simp] theorem map_nativeMeasure [MeasurableSpace G] (μ : Measure G) (b : Bool) :
    (nativeMeasure μ b).map (patternEmbedding b) = patternMeasure μ b := by
  cases b
  · exact Measure.map_dirac' (measurable_inl.comp measurable_down) (ULift.up ())
  · rfl

theorem map_pi_nativeMeasure [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ]
    {ι : Type*} [Fintype ι] (b : ι → Bool) :
    (Measure.pi (fun i => nativeMeasure μ (b i))).map (fun x i => patternEmbedding (b i) (x i)) =
      Measure.pi (fun i => patternMeasure μ (b i)) := by
  let (i : ι) : SigmaFinite ((nativeMeasure μ (b i)).map (patternEmbedding (b i))) :=
    (measurableEmbedding_patternEmbedding (b i)).sigmaFinite_map
  simpa only [map_nativeMeasure] using Measure.pi_map_pi
    (fun i : ι => (measurableEmbedding_patternEmbedding (G := G) (b i)).measurable.aemeasurable
      (μ := nativeMeasure μ (b i)))

end HaarLabel
end Bost.LocallyCompact
