module

public import Bost.Criterion.Haar.GreenTrivialKBij
public import Bost.Criterion.Universal.FullCorner
public import Bost.LocallyCompact.UniversalReducedCrossedProduct
public import Mathlib.Topology.Maps.Basic

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Function TopologicalSpace

namespace Bost.Criterion.Haar.Green

open LocallyCompact Analytic KK Statement

universe w

variable {Λ A : Type w} [NonUnitalCStarAlgebra Λ] [SeparableSpace Λ] [NonUnitalCStarAlgebra A]
  [SeparableSpace A]

structure CornerProjection (Λ : Type w) [NonUnitalCStarAlgebra Λ] where
  left : Λ →ₗ[ℂ] Λ
  right : Λ →ₗ[ℂ] Λ
  left_idem : ∀ x, left (left x) = left x
  right_idem : ∀ x, right (right x) = right x
  left_right : ∀ x, left (right x) = right (left x)
  left_mul : ∀ x y, left (x * y) = left x * y
  right_mul : ∀ x y, right (x * y) = x * right y
  balanced : ∀ x y, right x * y = x * left y
  star_left : ∀ x, star (left x) = right (star x)
  star_right : ∀ x, star (right x) = left (star x)
  left_norm_le : ∀ x, ‖left x‖ ≤ ‖x‖
  right_norm_le : ∀ x, ‖right x‖ ≤ ‖x‖

namespace CornerProjection

def multiplier (P : CornerProjection Λ) : Universal.CornerMultiplier (trivialObj Λ) :=
  { left := P.left.mkContinuous 1 fun x => (P.left_norm_le x).trans_eq (one_mul _).symm
    right := P.right.mkContinuous 1 fun x => (P.right_norm_le x).trans_eq (one_mul _).symm
    left_idem := P.left_idem
    right_idem := P.right_idem
    left_right := P.left_right
    left_mul := P.left_mul
    right_mul := P.right_mul
    balanced := P.balanced
    star_left := P.star_left
    star_right := P.star_right
    left_norm_le := P.left_norm_le
    right_norm_le := P.right_norm_le
    left_equivariant := fun _ _ => rfl
    right_equivariant := fun _ _ => rfl }

theorem isIso_of_full (P : CornerProjection Λ) (f : A →⋆ₙₐ[ℂ] Λ) (hf : Injective f)
    (hrange : ∀ z : Λ, (P.left z = z ∧ P.right z = z) ↔ z ∈ range f)
    (hfull : Dense (Submodule.span ℂ (image2 (fun x y : Λ => x * star y) {x | P.right x = x}
      {x | P.right x = x}) : Set Λ)) :
    IsIso (ofHom (trivialHom f)) := by
  set Q := P.multiplier with hQ
  have hcorner (z : Λ) : z ∈ Q.cornerAlgebra ↔ z ∈ range f := hrange z
  have hdense : Dense (Submodule.span ℂ (range fun q : Q.moduleSub × Q.moduleSub =>
      q.1.val * star q.2.val) : Set (trivialObj Λ).alg.carrier) := by
    have hsub : image2 (fun x y : Λ => x * star y) {x | P.right x = x} {x | P.right x = x} ⊆
        range fun q : Q.moduleSub × Q.moduleSub => q.1.val * star q.2.val := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨(⟨x, (Q.mem_moduleSub x).mpr hx⟩, ⟨y, (Q.mem_moduleSub y).mpr hy⟩), rfl⟩
    exact Dense.mono (Submodule.span_mono hsub) hfull
  have hfc : IsIso (KK.ofHom Q.cornerInclusion) := Q.cornerInclusion_isIso hdense
  let g : EquivHom (trivialObj A) Q.cornerObject :=
    ⟨{ toFun := fun a => ⟨f a, (hcorner _).mpr ⟨a, rfl⟩⟩
       map_smul' := fun r a => Subtype.ext (map_smul f r a)
       map_zero' := Subtype.ext (map_zero f)
       map_add' := fun a b => Subtype.ext (map_add f a b)
       map_mul' := fun a b => Subtype.ext (map_mul f a b)
       map_star' := fun a => Subtype.ext (map_star f a) }, fun _ _ => rfl⟩
  have hg : Bijective g.toHom := by
    refine ⟨fun a b h => hf (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨a, ha⟩ := (hcorner _).mp z.property
    exact ⟨a, Subtype.ext ha⟩
  have hgi : IsIso (KK.ofHom g) := Universal.equivHom_map_isIso_of_bijective (F := KK.toKK) g hg
  have he : trivialHom f = g.comp Q.cornerInclusion := EquivHom.ext fun _ => rfl
  rw [he, KK.ofHom_comp]
  exact IsIso.comp_isIso' hgi hfc

theorem K_bijective [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (P : CornerProjection Λ) (f : A →⋆ₙₐ[ℂ] Λ) (hf : Injective f)
    (hrange : ∀ z : Λ, (P.left z = z ∧ P.right z = z) ↔ z ∈ range f)
    (hfull : Dense (Submodule.span ℂ (image2 (fun x y : Λ => x * star y) {x | P.right x = x}
      {x | P.right x = x}) : Set Λ)) :
    Bijective (nonUnitalKComparisonMap (𝕜 := ℂ) (E := A) (R := Λ) f.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom f) 0) := by
  have : IsIso (ofHom (trivialHom f)) := P.isIso_of_full f hf hrange hfull
  exact K_bijective_of_isIso f

end CornerProjection

def ClosedSub {C : Type w} [NonUnitalCStarAlgebra C] (S : NonUnitalStarSubalgebra ℂ C)
    (_hS : IsClosed (S : Set C)) : Type w := S

namespace ClosedSub

variable {C : Type w} [NonUnitalCStarAlgebra C] {S : NonUnitalStarSubalgebra ℂ C}
  {hS : IsClosed (S : Set C)}

instance : NonUnitalCStarAlgebra (ClosedSub S hS) := closedSubalgebraCStar S hS

instance [SeparableSpace S] : SeparableSpace (ClosedSub S hS) :=
  inferInstanceAs (SeparableSpace S)

def val (x : ClosedSub S hS) : C := Subtype.val (p := fun c => c ∈ S) x

def mk (c : C) (h : c ∈ S) : ClosedSub S hS := (⟨c, h⟩ : S)

theorem mem (x : ClosedSub S hS) : x.val ∈ S := Subtype.property (p := fun c => c ∈ S) x

theorem ext {x y : ClosedSub S hS} (h : x.val = y.val) : x = y :=
  Subtype.ext (p := fun c => c ∈ S) h

theorem val_mk (c : C) (h : c ∈ S) : (mk (hS := hS) c h).val = c := rfl

theorem val_add (x y : ClosedSub S hS) : (x + y).val = x.val + y.val := rfl

theorem val_smul (r : ℂ) (x : ClosedSub S hS) : (r • x).val = r • x.val := rfl

theorem val_zero : (0 : ClosedSub S hS).val = 0 := rfl

theorem val_mul (x y : ClosedSub S hS) : (x * y).val = x.val * y.val := rfl

theorem val_star (x : ClosedSub S hS) : (star x).val = star x.val := rfl

theorem norm_val (x : ClosedSub S hS) : ‖x.val‖ = ‖x‖ := rfl

def valLinear : ClosedSub S hS →ₗ[ℂ] C where
  toFun := val
  map_add' := val_add
  map_smul' := val_smul

theorem isInducing_val : Topology.IsInducing (val : ClosedSub S hS → C) :=
  Topology.IsInducing.subtypeVal (t := (S : Set C))

end ClosedSub

def subalgebraHom {K K' : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    (S : NonUnitalStarSubalgebra ℂ (K →L[ℂ] K)) (hS : IsClosed (S : Set (K →L[ℂ] K)))
    (S' : NonUnitalStarSubalgebra ℂ (K' →L[ℂ] K'))
    (hS' : IsClosed (S' : Set (K' →L[ℂ] K')))
    (g : (K' →L[ℂ] K') → (K →L[ℂ] K)) (hgS : ∀ a ∈ S', g a ∈ S) (hadd : ∀ a b, g (a + b) = g a + g b)
    (hsmul : ∀ (c : ℂ) a, g (c • a) = c • g a) (hmul : ∀ a b, g (a * b) = g a * g b)
    (hstar : ∀ a, g (star a) = star (g a)) : ClosedSub S' hS' →⋆ₙₐ[ℂ] ClosedSub S hS where
  toFun a := ClosedSub.mk (g a.val) (hgS _ a.mem)
  map_smul' c a := ClosedSub.ext (hsmul c a.val)
  map_zero' := ClosedSub.ext (by
    change g 0 = 0
    have h := hsmul 0 0
    rwa [zero_smul, zero_smul] at h)
  map_add' a b := ClosedSub.ext (hadd a.val b.val)
  map_mul' a b := ClosedSub.ext (hmul a.val b.val)
  map_star' a := ClosedSub.ext (hstar a.val)

def subalgebraKEquiv [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    {K K' : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    (S : NonUnitalStarSubalgebra ℂ (K →L[ℂ] K)) (hS : IsClosed (S : Set (K →L[ℂ] K)))
    (S' : NonUnitalStarSubalgebra ℂ (K' →L[ℂ] K'))
    (hS' : IsClosed (S' : Set (K' →L[ℂ] K')))
    [SeparableSpace S] [SeparableSpace S'] (e : K →L[ℂ] K) (hi : e * e = e) (hs : star e = e)
    (hl : ∀ z ∈ S, e * z ∈ S) (hr : ∀ z ∈ S, z * e ∈ S)
    (g : (K' →L[ℂ] K') → (K →L[ℂ] K)) (hgS : ∀ a ∈ S', g a ∈ S) (hadd : ∀ a b, g (a + b) = g a + g b)
    (hsmul : ∀ (c : ℂ) a, g (c • a) = c • g a) (hmul : ∀ a b, g (a * b) = g a * g b)
    (hstar : ∀ a, g (star a) = star (g a)) (hinj : ∀ a b, g a = g b → a = b)
    (hrange : ∀ z ∈ S, (e * z = z ∧ z * e = z) ↔ ∃ a ∈ S', g a = z)
    (T : Set (K →L[ℂ] K)) (hTS : ∀ u ∈ T, u ∈ S) (hT : ∀ u ∈ T, u * e = u)
    (hfull : ∀ W : Set (K →L[ℂ] K), IsClosed W → (0 : K →L[ℂ] K) ∈ W → (∀ a ∈ W, ∀ b ∈ W, a + b ∈ W) →
      (∀ (c : ℂ), ∀ a ∈ W, c • a ∈ W) → (∀ u ∈ T, ∀ v ∈ T, u * star v ∈ W) → ∀ z ∈ S, z ∈ W) :
    NonUnitalK ℂ (I := ClosedSub S' hS') 0 ≃+ NonUnitalK ℂ (I := ClosedSub S hS) 0 := by
  have hn : ‖e‖ ≤ 1 := IsStarProjection.norm_le e ⟨hi, hs⟩
  set f := subalgebraHom S hS S' hS' g hgS hadd hsmul hmul hstar with hfdef
  have hf : Injective f := fun a b h => ClosedSub.ext (hinj _ _ (congrArg ClosedSub.val h))
  let P : CornerProjection (ClosedSub S hS) :=
    { left :=
        { toFun := fun z => ClosedSub.mk (e * z.val) (hl _ z.mem)
          map_add' := fun _ _ => ClosedSub.ext (mul_add _ _ _)
          map_smul' := fun _ _ => ClosedSub.ext (mul_smul_comm _ _ _) }
      right :=
        { toFun := fun z => ClosedSub.mk (z.val * e) (hr _ z.mem)
          map_add' := fun _ _ => ClosedSub.ext (add_mul _ _ _)
          map_smul' := fun _ _ => ClosedSub.ext (smul_mul_assoc _ _ _) }
      left_idem := fun x => ClosedSub.ext (by
        change e * (e * x.val) = e * x.val
        rw [← mul_assoc, hi])
      right_idem := fun x => ClosedSub.ext (by
        change x.val * e * e = x.val * e
        rw [mul_assoc, hi])
      left_right := fun x => ClosedSub.ext (mul_assoc e x.val e).symm
      left_mul := fun x y => ClosedSub.ext (mul_assoc e x.val y.val).symm
      right_mul := fun x y => ClosedSub.ext (mul_assoc x.val y.val e)
      balanced := fun x y => ClosedSub.ext (mul_assoc x.val e y.val)
      star_left := fun x => ClosedSub.ext (by
        change star (e * x.val) = star x.val * e
        rw [star_mul, hs])
      star_right := fun x => ClosedSub.ext (by
        change star (x.val * e) = e * star x.val
        rw [star_mul, hs])
      left_norm_le := fun z => (norm_mul_le e z.val).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
      right_norm_le := fun z => (norm_mul_le z.val e).trans
        (mul_le_of_le_one_right (norm_nonneg _) hn) }
  have hr' (z : ClosedSub S hS) : (P.left z = z ∧ P.right z = z) ↔ z ∈ range f := by
    have h₁ : (P.left z = z ∧ P.right z = z) ↔ (e * z.val = z.val ∧ z.val * e = z.val) :=
      and_congr ⟨fun h => congrArg ClosedSub.val h, fun h => ClosedSub.ext h⟩
        ⟨fun h => congrArg ClosedSub.val h, fun h => ClosedSub.ext h⟩
    refine h₁.trans ((hrange _ z.mem).trans ?_)
    exact ⟨fun ⟨a, ha, h⟩ => ⟨ClosedSub.mk a ha, ClosedSub.ext h⟩,
      fun ⟨a, h⟩ => ⟨a.val, a.mem, congrArg ClosedSub.val h⟩⟩
  have hd : Dense (Submodule.span ℂ (image2 (fun x y : ClosedSub S hS => x * star y)
      {x | P.right x = x} {x | P.right x = x}) : Set (ClosedSub S hS)) := by
    intro z
    rw [ClosedSub.isInducing_val.closure_eq_preimage_closure_image]
    set M := Submodule.span ℂ (image2 (fun x y : ClosedSub S hS => x * star y)
      {x | P.right x = x} {x | P.right x = x}) with hM
    set N := M.map (ClosedSub.valLinear (S := S) (hS := hS)) with hN
    have hNc : (N : Set (K →L[ℂ] K)) = ClosedSub.val '' (M : Set (ClosedSub S hS)) := rfl
    change z.val ∈ closure (ClosedSub.val '' (M : Set (ClosedSub S hS)))
    rw [← hNc]
    refine hfull (closure (N : Set (K →L[ℂ] K))) isClosed_closure (subset_closure N.zero_mem)
      (fun a ha b hb => ?_) (fun c a ha => ?_) (fun u hu v hv => subset_closure ?_) _ z.mem
    · exact N.topologicalClosure.add_mem ha hb
    · exact N.topologicalClosure.smul_mem c ha
    · exact ⟨ClosedSub.mk u (hTS u hu) * star (ClosedSub.mk v (hTS v hv)), Submodule.subset_span
        ⟨ClosedSub.mk u (hTS u hu), ClosedSub.ext (hT u hu), ClosedSub.mk v (hTS v hv),
          ClosedSub.ext (hT v hv), rfl⟩, rfl⟩
  exact AddEquiv.ofBijective _ (P.K_bijective f hf hr' hd)

def starHomKEquiv [BottData ℂ] [NeZero (BottData.d ℂ)] {X Y : Type w} [NonUnitalCStarAlgebra X]
    [NonUnitalCStarAlgebra Y] (f : X →⋆ₙₐ[ℂ] Y) (hf : Bijective f) :
    NonUnitalK ℂ (I := X) 0 ≃+ NonUnitalK ℂ (I := Y) 0 := by
  let e : X ≃⋆ₐ[ℂ] Y := StarAlgEquiv.ofBijective f hf
  let g : Y →⋆ₙₐ[ℂ] X :=
    { toFun := e.symm
      map_smul' := fun r a => map_smul e.symm r a
      map_zero' := map_zero e.symm
      map_add' := map_add e.symm
      map_mul' := map_mul e.symm
      map_star' := map_star e.symm }
  refine AddEquiv.ofBijective (nonUnitalKComparisonMap (𝕜 := ℂ) (E := X) (R := Y)
    f.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) 0) ?_
  exact (CoefficientUntwisting.nonUnitalK_equiv_of_inverse 0 f.toNonUnitalAlgHom
    g.toNonUnitalAlgHom (continuous_nonUnitalCStarHom f) (continuous_nonUnitalCStarHom g)
    (NonUnitalAlgHom.ext fun a => e.symm_apply_apply a)
    (NonUnitalAlgHom.ext fun b => e.apply_symm_apply b)).bijective

theorem starHomKEquiv_apply [BottData ℂ] [NeZero (BottData.d ℂ)] {X Y : Type w}
    [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y] (f : X →⋆ₙₐ[ℂ] Y) (hf : Bijective f)
    (x : NonUnitalK ℂ (I := X) 0) :
    starHomKEquiv f hf x = nonUnitalKComparisonMap (𝕜 := ℂ) (E := X) (R := Y) f.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom f) 0 x := rfl

end Bost.Criterion.Haar.Green
