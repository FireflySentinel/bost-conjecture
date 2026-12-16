import Bost.An.Grass
import Bost.An.Channel.Pattern
import OAI.Analysis.Conductivity.Variational.CompactParametricIntegral

/-! # Smooth dependence uniformly over an arbitrary family of labels -/
noncomputable section
open scoped ContDiff
open BoundedContinuousFunction Function Filter Topology MeasureTheory
namespace Bost.An.Rows

abbrev BFamily (ι : Type*) (A : Type*) [NormedAddCommGroup A] :=
  WithDiscreteTopology ι →ᵇ A

variable {ι κ E : Type} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

def bf (g : ι → A) (C : ℝ) (h : ∀ i, ‖g i‖ ≤ C) : BFamily ι A :=
  mkOfDiscrete (fun i => g i.ofTopology) (C+C) fun _ _ =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (h _) (h _))

abbrev atLabel (i : ι) : BFamily ι A →L[ℝ] A := evalCLM ℝ (WithTopology.toTopology ⊥ i)

structure SmoothFamily (f : ι → (ℤ → ℝ) → A) : Prop where
  run : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (v : E → ℤ → ℝ), (∀ i, ContDiff ℝ ∞ fun x => v x i) →
      ∃ g : E → BFamily ι A, ContDiff ℝ ∞ g ∧ ∀ x i, atLabel i (g x) = f i (v x)

namespace SmoothFamily
variable {f g : ι → (ℤ → ℝ) → A}

theorem cd (h : SmoothFamily f) (i : ι) : Gr.CD ∞ (f i) := by
  intro S v
  obtain ⟨g,hg,he⟩ := h.run (updateFinset v S) (Gr.contDiff_updateFinset_apply S v)
  simp_rw [← he]
  exact (atLabel i).contDiff.comp hg

theorem bound (h : SmoothFamily f) (v : ℤ → ℝ) : ∃ C : ℝ, ∀ i, ‖f i v‖ ≤ C := by
  obtain ⟨g,_,he⟩ := h.run (fun _ : ℝ => v) fun i => contDiff_const
  exact ⟨‖g 0‖,fun i => by rw [← he 0]; exact norm_coe_le_norm (g 0) (WithTopology.toTopology ⊥ i)⟩

theorem local_bound (h : SmoothFamily f) (v : ℤ → ℝ) (j : ℤ) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (v j), ∀ i, ‖f i (update v j t)‖ ≤ C := by
  obtain ⟨g,hg,he⟩ := h.run (update v j) fun i => by
    by_cases e : i = j
    · subst i; simp only [update_self]; exact contDiff_id
    simp only [update_of_ne e]; exact contDiff_const
  refine ⟨‖g (v j)‖ + 1,?_⟩
  filter_upwards [hg.continuous.norm.continuousAt.eventually
    (gt_mem_nhds (lt_add_one ‖g (v j)‖))] with t ht i
  rw [← he]
  exact (norm_coe_le_norm (g t) (WithTopology.toTopology ⊥ i)).trans ht.le

theorem const {x : ι → A} {C : ℝ} (h : ∀ i, ‖x i‖ ≤ C) : SmoothFamily fun i _ => x i :=
  ⟨fun _ _ => ⟨fun _ => bf x C h,contDiff_const,fun _ _ => rfl⟩⟩

theorem zero : SmoothFamily (fun _ : ι => fun _ => (0 : A)) :=
  const (C := 0) (by simp)

theorem add (h : SmoothFamily f) (k : SmoothFamily g) :
    SmoothFamily fun i v => f i v + g i v := by
  constructor
  intro E _ _ _ v hv
  obtain ⟨a,ha,ea⟩ := h.run v hv
  obtain ⟨b,hb,eb⟩ := k.run v hv
  refine ⟨fun x => a x + b x,ha.add hb,fun x i => ?_⟩
  rw [map_add,ea,eb]

theorem sum {F : κ → ι → (ℤ → ℝ) → A} (s : Finset κ) (h : ∀ i ∈ s, SmoothFamily (F i)) :
    SmoothFamily fun i v => ∑ j ∈ s, F j i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (ι:=ι) (A:=A))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem zsmul (h : SmoothFamily f) (n : ℤ) : SmoothFamily fun i v => n • f i v := by
  constructor
  intro E _ _ _ v hv
  obtain ⟨a,ha,ea⟩ := h.run v hv
  refine ⟨fun x => (n:ℝ) • a x, (contDiff_const (c := (n:ℝ))).smul ha,fun x i => ?_⟩
  rw [map_smul,ea,Int.cast_smul_eq_zsmul]

theorem reindex (h : SmoothFamily f) (r : κ → ι) : SmoothFamily fun j v => f (r j) v := by
  constructor
  intro E _ _ _ v hv
  obtain ⟨a,ha,ea⟩ := h.run v hv
  let R : C(WithDiscreteTopology κ, WithDiscreteTopology ι) :=
    ⟨fun j => WithTopology.toTopology ⊥ (r j.ofTopology),continuous_of_discreteTopology⟩
  exact ⟨_,(compContinuousCLM A ℝ R).contDiff.comp ha,fun x j => ea x (r j)⟩

theorem comp (h : SmoothFamily f) (r : (ℤ → ℝ) → ℤ → ℝ)
    (hr : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (v : E → ℤ → ℝ), (∀ i, ContDiff ℝ ∞ fun x => v x i) →
      ∀ i, ContDiff ℝ ∞ fun x => r (v x) i) :
    SmoothFamily fun j v => f j (r v) :=
  ⟨fun v hv => h.run (fun x => r (v x)) (hr v hv)⟩

theorem pd (h : SmoothFamily f) (j : ℤ) : SmoothFamily fun i v => Gr.pd j (f i) v := by
  constructor
  intro E _ _ _ v hv
  let w := fun z : E × ℝ => update (v z.1) j z.2
  have hw (i : ℤ) : ContDiff ℝ ∞ fun z => w z i := by
    by_cases e : i = j
    · subst i; simp only [w,update_self]; exact contDiff_snd
    simp only [w,update_of_ne e]
    exact (hv i).comp contDiff_fst
  obtain ⟨a,ha,ea⟩ := h.run w hw
  let d := fun x => fderiv ℝ a (x,v x j) (0,1)
  refine ⟨d,((ha.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_id.prodMk (hv j))).clm_apply contDiff_const,?_⟩
  intro x i
  have hd := ((ha.differentiable (by simp)) (x,v x j)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => ((x,t) : E × ℝ)) (0,1) (v x j) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have he := ((atLabel (A:=A) i).hasFDerivAt.comp_hasDerivAt (v x j)
    (hd.comp_hasDerivAt _ hl)).deriv
  simpa only [Function.comp_def,ea,w,Gr.pd,d] using he.symm

end SmoothFamily
end Bost.An.Rows
