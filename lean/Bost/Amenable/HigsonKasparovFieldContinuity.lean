module

public import Bost.Amenable.HigsonKasparovCovariant

@[expose] public noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.FockSpace.Diagonalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {D : Submodule ℝ H} {h k : D →ₗ[ℝ] H} {ι : Type*}
  (E : Diagonalization D h ι) (F : Diagonalization D k ι)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem actMap_sub (h₁ h₂ : D →ₗ[ℝ] H) (c : Mode D →₀ ℂ) :
    actMap D (h₂-h₁) c=actMap D h₂ c-actMap D h₁ c := by
  have h₃ : image D h₂=fun p => image D h₁ p+image D (h₂-h₁) p := by
    have h₄ : h₂=h₁+(h₂-h₁) := (add_sub_cancel _ _).symm
    conv_lhs => rw [h₄]
    exact funext (image_add D _ _)
  have h₅ : actMap D h₂ c=actMap D h₁ c+actMap D (h₂-h₁) c := by
    simp only [actMap,h₃,Finsupp.linearCombination_apply,smul_add,Finsupp.sum_add]
  rw [h₅,add_sub_cancel_left]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem comparable_of_weights (hb : E.basis=F.basis) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ i,|F.weight i-E.weight i| ≤ δ*|E.weight i|) :
    OddTransform.Comparable E.oddTransform F.oddTransform δ := by
  refine ⟨rfl,{u | E.root u ∈ LinearMap.range (coreMap D)},E.dense_coreDomain,fun u hu => ?_⟩
  obtain ⟨c,hc⟩ := hu
  obtain ⟨u',hu₁,hu₂⟩ := E.exists_graph c
  obtain ⟨v,hv₁,hv₂⟩ := F.exists_graph c
  have he : u=u' := E.root_injective (hc.symm.trans hu₁.symm)
  refine ⟨v,hv₁.trans hc,?_⟩
  change ‖F.transform v-E.transform u‖ ≤ δ*‖E.transform u‖
  rw [he,hu₂,hv₂,← actMap_sub]
  refine E.norm_actMap_le (k-h) (fun i => F.weight i-E.weight i) (fun i => ?_) (fun x y => ?_) hδ hw c
  · have h₁ := F.eigen i
    have h₂ := E.eigen i
    have h₃ : (⟨E.basis i,E.mem i⟩ : D)=⟨F.basis i,F.mem i⟩ :=
      Subtype.ext (congrArg (fun b : HilbertBasis ι ℝ H => b i) hb)
    rw [LinearMap.sub_apply,h₂,h₃,h₁,sub_smul,show F.basis i=E.basis i from
      (congrArg (fun b : HilbertBasis ι ℝ H => b i) hb).symm]
  · rw [LinearMap.sub_apply,LinearMap.sub_apply,inner_sub_left,inner_sub_right,F.symmetric,
      E.symmetric]

def fieldSize (a b : ℝ) : ℝ := max |Real.sqrt (b/a)-1| |Real.sqrt (b/a)*(b/a)-1|

theorem fieldWeight_bound {a b w : ℝ} (ha : 0<a) (hb : 0<b) (hw : 0 ≤ w) :
    |Real.sqrt b*(1+b*w)-Real.sqrt a*(1+a*w)| ≤ fieldSize a b*|Real.sqrt a*(1+a*w)| := by
  have hsa : 0<Real.sqrt a := Real.sqrt_pos.mpr ha
  have hpos : 0<Real.sqrt a*(1+a*w) := mul_pos hsa (by positivity)
  have hs : Real.sqrt b=Real.sqrt (b/a)*Real.sqrt a := by
    rw [← Real.sqrt_mul (div_nonneg hb.le ha.le),div_mul_cancel₀ _ ha.ne']
  have h₁ : Real.sqrt b*(1+b*w)-Real.sqrt a*(1+a*w)=
      (Real.sqrt (b/a)-1)*Real.sqrt a+(Real.sqrt (b/a)*(b/a)-1)*(Real.sqrt a*(a*w)) := by
    rw [hs]
    field_simp
    ring
  rw [h₁,abs_of_pos hpos]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hsa,abs_of_nonneg (mul_nonneg hsa.le (mul_nonneg ha.le hw)),
    mul_add,mul_one,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hsa.le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hsa.le (mul_nonneg ha.le hw)))

theorem tendsto_fieldSize {a : ℝ} (ha : 0<a) : Tendsto (fieldSize a) (𝓝 a) (𝓝 0) := by
  have h : Continuous fun b => fieldSize a b := by
    unfold fieldSize
    fun_prop
  have h' := h.tendsto a
  rwa [show fieldSize a a=0 by
    rw [fieldSize,div_self ha.ne',Real.sqrt_one,mul_one,sub_self,abs_zero,max_self]] at h'

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem continuous_fieldHom_perturb (hp : ∀ i,0 ≤ E.weight i) (f : C₀(ℝ,ℂ)) :
    Continuous fun a : Ioi (0:ℝ) => (E.perturb (Real.sqrt a.val) a.val).oddTransform.fieldHom f := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hε : Tendsto (fun b : Ioi (0:ℝ) => fieldSize a.val b.val) (𝓝 a) (𝓝 0) :=
    (tendsto_fieldSize a.property).comp (continuous_subtype_val.tendsto a)
  have h₁ := OddTransform.tendsto_fieldHom_sub (l:=𝓝 a)
    (fun _ => (E.perturb (Real.sqrt a.val) a.val).oddTransform)
    (fun b : Ioi (0:ℝ) => (E.perturb (Real.sqrt b.val) b.val).oddTransform)
    (fun b => fieldSize a.val b.val) hε (.of_forall fun b => le_max_of_le_left (abs_nonneg _))
    (.of_forall fun b => comparable_of_weights (E.perturb (Real.sqrt a.val) a.val)
      (E.perturb (Real.sqrt b.val) b.val) rfl (le_max_of_le_left (abs_nonneg _))
      fun i => fieldWeight_bound (a:=a.val) (b:=b.val) a.property b.property (hp i)) f
  exact h₁.congr fun b => norm_sub_rev _ _

end Bost.Amenable.HigsonKasparov.FockSpace.Diagonalization
