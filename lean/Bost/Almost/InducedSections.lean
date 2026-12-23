module

public import Bost.Lafforgue.Dirac.Induced
public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction Pointwise
open Set Topology Filter
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) {B : Type*} [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ K B} (E : EquivariantHilbertModule β)

def inducedSections : Submodule ℂ (G →ᵇ E.hilbert.V) where
  carrier := {f | (∀ (g : G) (k : K), f (g*k) = E.act k⁻¹ (f g)) ∧ VanishesModulo K fun g => ‖f g‖}
  zero_mem' := ⟨fun g k => by simp, VanishesModulo.zero.mono fun g => by simp⟩
  add_mem' {f h} hf hh := by
    refine ⟨fun g k => ?_,(hf.2.add hh.2).mono fun g => norm_add_le _ _⟩
    simp only [BoundedContinuousFunction.coe_add,Pi.add_apply,hf.1 g k,hh.1 g k,map_add]
  smul_mem' c {f} hf := by
    refine ⟨fun g k => ?_,(hf.2.const_mul ‖c‖ (norm_nonneg _) fun _ => norm_nonneg _).mono fun g => ?_⟩
    · simp only [BoundedContinuousFunction.coe_smul,hf.1 g k,map_smul]
    · change ‖c • f g‖ ≤ ‖c‖ * ‖f g‖; rw [norm_smul]

instance isClosed_inducedSections : IsClosed (inducedSections K E : Set (G →ᵇ E.hilbert.V)) := by
  have h₁ : IsClosed {f : G →ᵇ E.hilbert.V | ∀ (g : G) (k : K), f (g*k) = E.act k⁻¹ (f g)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun k =>
      isClosed_eq ((continuous_apply _).comp BoundedContinuousFunction.continuous_coe)
        ((E.act k⁻¹).continuous.comp ((continuous_apply g).comp BoundedContinuousFunction.continuous_coe))
  have h₂ : IsClosed {f : G →ᵇ E.hilbert.V | VanishesModulo K fun g => ‖f g‖} := by
    refine isClosed_of_closure_subset fun f hf ε hε => ?_
    obtain ⟨h,hh,hfh⟩ := Metric.mem_closure_iff.1 hf (ε/2) (half_pos hε)
    obtain ⟨C,hC,hCε⟩ := hh (ε/2) (half_pos hε)
    refine ⟨C,hC,fun g hg => ?_⟩
    have h1 : ‖f g-h g‖ ≤ dist f h := by rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist g
    calc ‖f g‖ ≤ ‖f g-h g‖+‖h g‖ := norm_le_norm_sub_add _ _
      _ < ε := by linarith [hCε g hg]
  exact h₁.inter h₂

instance : CompleteSpace (inducedSections K E) := (isClosed_inducedSections K E).completeSpace_coe

abbrev InducedSections := inducedSections K E

omit [IsTopologicalGroup G] in
theorem inducedSection_apply_mul (f : InducedSections K E) (g : G) (k : K) :
    f.val (g*k) = E.act k⁻¹ (f.val g) := f.property.1 g k

omit [IsTopologicalGroup G] in
theorem inducedSection_vanishes (f : InducedSections K E) : VanishesModulo K fun g => ‖f.val g‖ := f.property.2

omit [IsTopologicalGroup G] in
theorem inducedSection_norm_apply_le (f : InducedSections K E) (g : G) : ‖f.val g‖ ≤ ‖f‖ := f.val.norm_coe_le_norm g

def inducedSectionTranslate (g : G) (f : InducedSections K E) : InducedSections K E :=
  ⟨f.val.compContinuous ⟨fun x => g⁻¹*x,continuous_const_mul _⟩,by
    refine ⟨fun x k => ?_,fun ε hε => ?_⟩
    · change f.val (g⁻¹*(x*k)) = E.act k⁻¹ (f.val (g⁻¹*x))
      rw [← mul_assoc, inducedSection_apply_mul K E]
    · obtain ⟨C,hC,hCε⟩ := inducedSection_vanishes K E f ε hε
      refine ⟨(g • C),hC.smul g,fun x hx => ?_⟩
      change ‖f.val (g⁻¹*x)‖ < ε
      apply hCε
      intro hx'
      apply hx
      exact ⟨QuotientGroup.mk (g⁻¹*x),hx',by change QuotientGroup.mk (g*(g⁻¹*x)) = _; rw [mul_inv_cancel_left]⟩⟩

@[simp] theorem inducedSectionTranslate_apply (g : G) (f : InducedSections K E) (x : G) :
    (inducedSectionTranslate K E g f).val x = f.val (g⁻¹*x) := rfl

def inducedSectionAction : G →* InducedSections K E ≃ₗᵢ[ℂ] InducedSections K E where
  toFun g :=
    { toFun := inducedSectionTranslate K E g
      invFun := inducedSectionTranslate K E g⁻¹
      left_inv f := Subtype.ext (BoundedContinuousFunction.ext fun x => by rw [inducedSectionTranslate_apply,inducedSectionTranslate_apply,inv_inv,← mul_assoc,inv_mul_cancel,one_mul])
      right_inv f := Subtype.ext (BoundedContinuousFunction.ext fun x => by rw [inducedSectionTranslate_apply,inducedSectionTranslate_apply,inv_inv,← mul_assoc,mul_inv_cancel,one_mul])
      map_add' f h := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
      map_smul' a f := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
      norm_map' f := by
        apply le_antisymm
        · exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (fun x => inducedSection_norm_apply_le K E f (g⁻¹*x))
        · apply (BoundedContinuousFunction.norm_le (norm_nonneg (inducedSectionTranslate K E g f))).mpr
          intro x
          have h := inducedSection_norm_apply_le K E (inducedSectionTranslate K E g f) (g*x)
          change ‖f.val x‖ ≤ _
          rw [inducedSectionTranslate_apply,← mul_assoc,inv_mul_cancel,one_mul] at h
          exact h }
  map_one' := DFunLike.ext _ _ fun f => Subtype.ext (BoundedContinuousFunction.ext fun x => by change f.val ((1:G)⁻¹*x) = f.val x; rw [inv_one,one_mul])
  map_mul' g h := DFunLike.ext _ _ fun f => Subtype.ext (BoundedContinuousFunction.ext fun x => by change f.val ((g*h)⁻¹*x) = f.val (h⁻¹*(g⁻¹*x)); rw [mul_inv_rev,mul_assoc])

variable [LocallyCompactSpace G]

theorem inducedSectionAction_tendsto_one (f : InducedSections K E) : Tendsto (fun g : G => inducedSectionAction K E g f) (𝓝 1) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,hC,hCε⟩ := inducedSection_vanishes K E f (ε/4) (by positivity)
  obtain ⟨D,hD,hCD⟩ := exists_isCompact_image_superset K hC
  have hcont₁ : Continuous fun z : G × G => ‖f.val (z.1⁻¹*z.2)-f.val z.2‖ :=
    continuous_norm.comp ((f.val.continuous.comp (continuous_fst.inv.mul continuous_snd)).sub (f.val.continuous.comp continuous_snd))
  have hcont₂ : Continuous fun z : G × G => ‖f.val (z.1*z.2)-f.val z.2‖ :=
    continuous_norm.comp ((f.val.continuous.comp (continuous_fst.mul continuous_snd)).sub (f.val.continuous.comp continuous_snd))
  have e₁ : ∀ᶠ g in 𝓝 (1:G), ∀ y ∈ D, ‖f.val (g⁻¹*y)-f.val y‖ < ε/2 := by
    apply hD.eventually_forall_of_forall_eventually
    intro y hy
    have h := hcont₁.continuousAt (x := ((1:G),y))
    exact h.eventually (gt_mem_nhds (by simp only [inv_one,one_mul,sub_self,norm_zero]; positivity))
  have e₂ : ∀ᶠ g in 𝓝 (1:G), ∀ y ∈ D, ‖f.val (g*y)-f.val y‖ < ε/2 := by
    apply hD.eventually_forall_of_forall_eventually
    intro y hy
    have h := hcont₂.continuousAt (x := ((1:G),y))
    exact h.eventually (gt_mem_nhds (by simp only [one_mul,sub_self,norm_zero]; positivity))
  filter_upwards [e₁,e₂] with g hg₁ hg₂
  have key (x : G) : ‖f.val (g⁻¹*x)-f.val x‖ ≤ ε/2 := by
    by_cases hx : (x:G ⧸ K) ∈ C
    · obtain ⟨y,hy,hyx⟩ := hCD hx
      obtain ⟨k,rfl⟩ : ∃ k : K, x = y*k := ⟨⟨y⁻¹*x,QuotientGroup.eq.1 hyx⟩,by simp⟩
      rw [← mul_assoc,inducedSection_apply_mul K E,inducedSection_apply_mul K E,← map_sub,LinearIsometryEquiv.norm_map]
      exact (hg₁ y hy).le
    · by_cases hx' : ((g⁻¹*x:G):G ⧸ K) ∈ C
      · obtain ⟨y,hy,hyx⟩ := hCD hx'
        obtain ⟨k,hk⟩ : ∃ k : K, g⁻¹*x = y*k := ⟨⟨y⁻¹*(g⁻¹*x),QuotientGroup.eq.1 hyx⟩,by simp⟩
        have hx2 : x = g*y*k := by rw [mul_assoc,← hk,mul_inv_cancel_left]
        rw [hk,hx2,inducedSection_apply_mul K E,inducedSection_apply_mul K E,← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]
        exact (hg₂ y hy).le
      · exact (norm_sub_le _ _).trans (by linarith [hCε _ hx',hCε _ hx])
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change ‖(inducedSectionTranslate K E g f).val-f.val‖ ≤ ε/2
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr key

theorem inducedSectionAction_continuous (f : InducedSections K E) : Continuous fun g : G => inducedSectionAction K E g f := by
  rw [continuous_iff_continuousAt]
  intro g₀
  have h : Tendsto (fun g : G => g₀⁻¹*g) (𝓝 g₀) (𝓝 1) := by
    have h' := (continuous_const_mul g₀⁻¹).tendsto g₀
    rwa [inv_mul_cancel] at h'
  refine (((inducedSectionAction K E g₀).continuous.continuousAt.tendsto).comp ((inducedSectionAction_tendsto_one K E f).comp h)).congr' (Eventually.of_forall fun g => ?_)
  change inducedSectionAction K E g₀ (inducedSectionAction K E (g₀⁻¹*g) f) = inducedSectionAction K E g f
  apply Subtype.ext
  ext x
  change f.val ((g₀⁻¹*g)⁻¹*(g₀⁻¹*x)) = f.val (g⁻¹*x)
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

end Bost.Lafforgue.Dirac
