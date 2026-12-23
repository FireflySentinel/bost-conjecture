module

public import Bost.LocallyCompact.UniversalReducedCrossedProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open TopologicalSpace Set ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Criterion.Haar

variable {B D H : Type*} [NonUnitalCStarAlgebra B] [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (i : B →⋆ₙₐ[ℂ] D) (ρ : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  (hLeft : ∀ (d : D) (b : B), ∃ b' : B, i b' = d*i b)


def multiplierSupportSpan : Submodule ℂ H :=
  Submodule.span ℂ (range fun p : B × H => ρ (i p.1) p.2)

def multiplierSupport : Submodule ℂ H := (multiplierSupportSpan i ρ).topologicalClosure

local notation "S" => multiplierSupport i ρ

local instance supportComplete : CompleteSpace S :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem multiplierSupport_generator (b : B) (x : H) : ρ (i b) x ∈ S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(b,x),rfl⟩)

include hLeft in
theorem multiplierSupport_invariant (d : D) {x : H} (hx : x ∈ S) : ρ d x ∈ S := by
  change x ∈ closure (multiplierSupportSpan i ρ : Set H) at hx
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage (ρ d).continuous) hx
  change multiplierSupportSpan i ρ ≤ (S).comap (ρ d).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨b,y⟩,rfl⟩
  change ρ d (ρ (i b) y) ∈ S
  obtain ⟨b',hb'⟩ := hLeft d b
  rw [← mul_apply_eq_comp,← map_mul,← hb']
  exact multiplierSupport_generator i ρ b' y

def supportedMultiplier (d : D) : S →L[ℂ] S :=
  ((ρ d).comp (S).subtypeL).codRestrict S (fun x => multiplierSupport_invariant i ρ hLeft d x.property)

theorem supportedMultiplier_val (d : D) (x : S) :
    (supportedMultiplier i ρ hLeft d x).val = ρ d x.val := rfl

def supportedRepresentation : D →⋆ₙₐ[ℂ] (S →L[ℂ] S) where
  toFun := supportedMultiplier i ρ hLeft
  map_zero' := ContinuousLinearMap.ext fun x => Subtype.ext (by
    change ρ 0 x.val = 0
    rw [map_zero,zero_apply])
  map_add' d e := ContinuousLinearMap.ext fun x => Subtype.ext (by
    change ρ (d+e) x.val = ρ d x.val+ρ e x.val
    rw [map_add,add_apply])
  map_mul' d e := ContinuousLinearMap.ext fun x => Subtype.ext (by
    change ρ (d*e) x.val = ρ d (ρ e x.val)
    rw [map_mul]
    rfl)
  map_smul' r d := ContinuousLinearMap.ext fun x => Subtype.ext (by
    change ρ (r • d) x.val = r • ρ d x.val
    rw [map_smul,smul_apply])
  map_star' d := by
    rw [star_eq_adjoint,eq_adjoint_iff]
    intro x y
    change inner ℂ (ρ (star d) x.val) y.val = inner ℂ x.val (ρ d y.val)
    rw [map_star,star_eq_adjoint,adjoint_inner_left]

theorem supportedRepresentation_one : supportedRepresentation i ρ hLeft 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change ρ 1 x.val = x.val
  have hx : x.val ∈ closure (multiplierSupportSpan i ρ : Set H) := x.property
  apply closure_minimal _ (isClosed_eq (ρ 1).continuous continuous_id) hx
  have hle : multiplierSupportSpan i ρ ≤ ((ρ 1 - 1).ker) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,y⟩,rfl⟩
    change ρ 1 (ρ (i b) y) - ρ (i b) y = 0
    rw [← mul_apply_eq_comp,← map_mul,one_mul,sub_self]
  intro y hy
  exact sub_eq_zero.mp (hle hy)

theorem supportedRepresentation_injective_on (hi : Function.Injective i) (hρ : Function.Injective ρ) :
    Function.Injective ((supportedRepresentation i ρ hLeft).comp i) := by
  intro b c h
  have h0 : supportedRepresentation i ρ hLeft (i (b-c)) = 0 := by
    rw [map_sub,map_sub,sub_eq_zero]
    exact h
  have hmul : ρ (i (b-c) * star (i (b-c))) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    let v : S := ⟨ρ (i (star (b-c))) x,multiplierSupport_generator i ρ _ _⟩
    have hv := congrArg Subtype.val (DFunLike.congr_fun h0 v)
    change ρ (i (b-c)) (ρ (i (star (b-c))) x) = 0 at hv
    rw [map_star] at hv
    rw [map_mul]
    exact hv
  have hz : i (b-c) * star (i (b-c)) = 0 :=
    hρ (hmul.trans (map_zero ρ).symm)
  have hn := congrArg norm hz
  rw [CStarRing.norm_self_mul_star,norm_zero] at hn
  exact sub_eq_zero.mp (hi ((norm_eq_zero.mp (mul_self_eq_zero.mp hn)).trans (map_zero i).symm))

def supportedGenerator (p : B × H) : S :=
  ⟨ρ (i p.1) p.2,multiplierSupport_generator i ρ p.1 p.2⟩

theorem supportedGenerator_dense :
    Dense (Submodule.span ℂ (range (supportedGenerator i ρ)) : Set S) := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change x.val ∈ closure ((Submodule.span ℂ (range (supportedGenerator i ρ))).map (S).subtype : Set H)
  rw [Submodule.map_span]
  have he : (S).subtype '' range (supportedGenerator i ρ) =
      range (fun p : B × H => ρ (i p.1) p.2) := by
    ext y
    constructor
    · rintro ⟨z,⟨p,rfl⟩,rfl⟩
      exact ⟨p,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨supportedGenerator i ρ p,⟨p,rfl⟩,rfl⟩
  rw [he]
  exact x.property

variable {G : Type*} [Group G] [TopologicalSpace G] (u : G →* D)
  (hNorm : ∀ g, ‖u g‖ ≤ 1)
  (hCont : ∀ b, Continuous fun g => u g * i b)

def supportedGroup : G →* (S →L[ℂ] S) where
  toFun g := supportedRepresentation i ρ hLeft (u g)
  map_one' := by rw [map_one,supportedRepresentation_one]
  map_mul' g k := by rw [map_mul,map_mul]

include hNorm in
omit [TopologicalSpace G] in
theorem supportedGroup_norm (g : G) (x : S) :
    ‖supportedGroup i ρ hLeft u g x‖ = ‖x‖ := by
  have h (g : G) (x : S) : ‖supportedGroup i ρ hLeft u g x‖ ≤ ‖x‖ := by
    change ‖ρ (u g) x.val‖ ≤ ‖x.val‖
    simpa only [one_mul] using (ρ (u g)).le_of_opNorm_le ((NonUnitalStarAlgHom.norm_apply_le ρ (u g)).trans (hNorm g)) x.val
  refine le_antisymm (h g x) ?_
  calc
    ‖x‖ = ‖supportedGroup i ρ hLeft u g⁻¹ (supportedGroup i ρ hLeft u g x)‖ := by
      rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    _ ≤ _ := h g⁻¹ _

include hNorm hCont in
theorem supportedGroup_continuous (x : S) :
    Continuous fun g => supportedGroup i ρ hLeft u g x := by
  have hgen (p : B × H) : Continuous fun g =>
      supportedGroup i ρ hLeft u g (supportedGenerator i ρ p) := by
    let F : D →L[ℂ] (H →L[ℂ] H) :=
      ({ toFun := ρ, map_add' := map_add ρ, map_smul' := map_smul ρ } : D →ₗ[ℂ] _).mkContinuous 1
        (fun d => (NonUnitalStarAlgHom.norm_apply_le ρ d).trans_eq (one_mul _).symm)
    have hc : Continuous fun g => ρ (u g * i p.1) p.2 :=
      (F.continuous.comp (hCont p.1)).clm_apply continuous_const
    refine (hc.subtype_mk (fun g => by
      rw [map_mul]
      exact multiplierSupport_invariant i ρ hLeft (u g)
        (multiplierSupport_generator i ρ p.1 p.2))).congr ?_
    · intro g
      apply Subtype.ext
      change ρ (u g * i p.1) p.2 = ρ (u g) (ρ (i p.1) p.2)
      rw [map_mul]
      rfl
  have hspan : ∀ y ∈ Submodule.span ℂ (range (supportedGenerator i ρ)),
      Continuous fun g => supportedGroup i ρ hLeft u g y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨p,rfl⟩ := hy; exact hgen p
    | zero => simpa only [map_zero] using (continuous_const : Continuous fun _ : G => (0 : S))
    | add x y _ _ hx hy => exact (hx.add hy).congr fun g => (map_add (supportedGroup i ρ hLeft u g) x y).symm
    | smul r x _ hx => exact (hx.const_smul r).congr fun g => (map_smul (supportedGroup i ρ hLeft u g) r x).symm
  have hc : Continuous fun z : G × S => supportedGroup i ρ hLeft u z.1 z.2 :=
    continuous_prod_of_dense_continuous_lipschitzWith' _ 1 (supportedGenerator_dense i ρ)
      (fun g => (AddMonoidHomClass.isometry_of_norm (supportedGroup i ρ hLeft u g)
        (supportedGroup_norm i ρ hLeft u hNorm g)).lipschitzWith) hspan
  exact hc.comp (continuous_id.prodMk continuous_const)

end Bost.Criterion.Haar
