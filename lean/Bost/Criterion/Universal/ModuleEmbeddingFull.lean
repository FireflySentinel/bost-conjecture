module

public import Bost.Criterion.Universal.ModuleCorner
public import Bost.Criterion.Universal.FullCorner
public import Bost.Criterion.Universal.CompactRankDensity

@[expose] public noncomputable section

open Set Topology TopologicalSpace ContinuousLinearMap CategoryTheory

namespace Bost.Criterion.Universal.ModuleEmbedding

open KK Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    {X : Obj.{u} 𝕜 G} {E N : EquivariantHilbertModule.{u} X.alg.action}
    (i : ModuleEmbedding E N)

set_option backward.isDefEq.respectTransparency false

local instance embeddingFullCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

local notation "M" => E.hilbert
local notation "Q" => N.hilbert
local notation "K" => compact N

def projection : (Q).adjointable := i.amplify 1

theorem projection_apply (x : (Q).V) : (i.projection).val x = i.map (i.adjoint x) := rfl

theorem projection_star : star i.projection = i.projection := by
  rw [projection, ← map_star, star_one]

theorem projection_sq : i.projection * i.projection = i.projection := by
  rw [projection, ← map_mul, one_mul]

theorem projection_translate (g : G) : N.translate g i.projection = i.projection := by
  rw [projection, ← i.amplify_equivariant]
  apply congrArg i.amplify
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  exact fun x => E.act_inv g x

theorem norm_projection_le : ‖i.projection‖ ≤ 1 := by
  have h : ‖star i.projection * i.projection‖ = ‖i.projection‖ * ‖i.projection‖ :=
    CStarRing.norm_star_mul_self
  rw [i.projection_star, i.projection_sq] at h
  by_contra! hm
  nlinarith [mul_pos (zero_lt_one.trans hm) (sub_pos.mpr hm)]

def leftProjection : K →L[𝕜] K :=
  ((ContinuousLinearMap.mul 𝕜 (Q).adjointable i.projection).comp
    (K).toNonUnitalSubalgebra.toSubmodule.subtypeL).codRestrict (K).toNonUnitalSubalgebra.toSubmodule
    (fun T => (Q).adjointable_mul_mem_compact i.projection T.property)

def rightProjection : K →L[𝕜] K :=
  (((ContinuousLinearMap.mul 𝕜 (Q).adjointable).flip i.projection).comp
    (K).toNonUnitalSubalgebra.toSubmodule.subtypeL).codRestrict (K).toNonUnitalSubalgebra.toSubmodule
    (fun T => (Q).mul_adjointable_mem_compact i.projection T.property)

variable [N.StronglyContinuous] [SeparableSpace N.hilbert.V]

omit [N.StronglyContinuous] [SeparableSpace N.hilbert.V] in
theorem projection_translate_mul (g : G) (a b : (Q).adjointable) :
    N.translate g (a * b) = N.translate g a * N.translate g b :=
  Subtype.ext (N.translateMap_mul g a.val b.val)

omit [N.StronglyContinuous] [SeparableSpace N.hilbert.V] in
theorem projection_translate_left (g : G) (T : (Q).adjointable) :
    i.projection * N.translate g T = N.translate g (i.projection * T) := by
  rw [projection_translate_mul (N := N), i.projection_translate]

omit [N.StronglyContinuous] [SeparableSpace N.hilbert.V] in
theorem projection_translate_right (g : G) (T : (Q).adjointable) :
    N.translate g T * i.projection = N.translate g (T * i.projection) := by
  rw [projection_translate_mul (N := N), i.projection_translate]

def projectionMultiplier : CornerMultiplier (compactObj N) where
  left := leftProjection i
  right := rightProjection i
  left_idem T := Subtype.ext ((mul_assoc i.projection i.projection T.val).symm.trans
    (congrArg (· * T.val) i.projection_sq))
  right_idem T := Subtype.ext ((mul_assoc T.val i.projection i.projection).trans
    (congrArg (T.val * ·) i.projection_sq))
  left_right T := Subtype.ext (mul_assoc i.projection T.val i.projection).symm
  left_mul T S := Subtype.ext (mul_assoc i.projection T.val S.val).symm
  right_mul T S := Subtype.ext (mul_assoc T.val S.val i.projection)
  balanced T S := Subtype.ext (mul_assoc T.val i.projection S.val)
  star_left T := Subtype.ext ((star_mul i.projection T.val).trans (congrArg (star T.val * ·) i.projection_star))
  star_right T := Subtype.ext ((star_mul T.val i.projection).trans (congrArg (· * star T.val) i.projection_star))
  left_norm_le T := (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right i.norm_projection_le (norm_nonneg T.val)).trans_eq (one_mul _))
  right_norm_le T := (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left i.norm_projection_le (norm_nonneg T.val)).trans_eq (mul_one _))
  left_equivariant g T := Subtype.ext (i.projection_translate_left g T.val)
  right_equivariant g T := Subtype.ext (i.projection_translate_right g T.val)

local notation "P" => i.projectionMultiplier

private theorem rankOne_projection_right (x : (Q).V) (y : (M).V) :
    compactRankOne N x (i.map y) ∈ (P).moduleSub := by
  apply ((P).mem_moduleSub _).mpr
  apply Subtype.ext
  apply Subtype.ext
  change (Q).rankOne x (i.map y) * i.projection.val = (Q).rankOne x (i.map y)
  rw [HilbertModule.rankOne_mul_adjointable, i.projection_star, i.projection_apply, i.left_inverse]

omit [N.StronglyContinuous] [SeparableSpace N.hilbert.V] in
private theorem rankOne_product (x y : (Q).V) (u v : (M).V) :
    compactRankOne N x (i.map u) * star (compactRankOne N y (i.map v)) =
      compactRankOne N ((Q).right ((M).inner u v) x) y := by
  apply Subtype.ext
  apply Subtype.ext
  change (Q).rankOne x (i.map u) * (star ((Q).adjointableRankOne y (i.map v))).val =
    (Q).rankOne ((Q).right ((M).inner u v) x) y
  have hstar : (star ((Q).adjointableRankOne y (i.map v))).val =
      ((Q).adjointableRankOne (i.map v) y).val :=
    ((Q).isAdjoint_star ((Q).adjointableRankOne y (i.map v))).unique ((Q).isAdjoint_rankOne y (i.map v))
  rw [hstar]
  have h := (Q).adjointable_mul_rankOne ((Q).adjointableRankOne x (i.map u)) (i.map v) y
  change _ = _ at h
  exact h.trans (congrArg (fun z => (Q).rankOne z y) (by
    change (Q).rankOne x (i.map u) (i.map v) = _
    rw [HilbertModule.rankOne_apply, i.inner]))

def cornerFullSpan {A : Obj.{u} 𝕜 G} (C : CornerMultiplier A) : Submodule 𝕜 A.alg.carrier :=
  Submodule.span 𝕜 (Set.range fun z : C.moduleSub × C.moduleSub => z.1.val * star z.2.val)

theorem projection_full
    (hmodule : (Q).CountablyGenerated)
    (hinner : Dense (Submodule.span 𝕜
      (Set.range fun z : (M).V × (M).V => (M).inner z.1 z.2) : Set X.alg.carrier)) :
    Dense (cornerFullSpan (P) : Set K) := by
  let J : Submodule 𝕜 K := cornerFullSpan (P)
  have hclosed : IsClosed (J.topologicalClosure : Set K) := Submodule.isClosed_topologicalClosure J
  obtain ⟨seq,hseq⟩ := hmodule
  have hr (x y : (Q).V) : compactRankOne N x y ∈ J.topologicalClosure := by
    let L : (Q).V →ₗ[𝕜] K :=
      { toFun := fun z => compactRankOne N z y
        map_add' a b := Subtype.ext (adjRankOne_add_left (Q) a b y)
        map_smul' a z := Subtype.ext (adjRankOne_smul_left (Q) a z y) }
    have hL : Continuous L := (continuous_adjRankOne_left (Q) y).subtype_mk _
    refine closure_minimal ?_ (hclosed.preimage hL) (hseq x)
    change Submodule.span 𝕜 {z : (Q).V | ∃ (n : ℕ) (b : X.alg.carrier), (Q).right b (seq n) = z} ≤
      Submodule.comap L J.topologicalClosure
    apply Submodule.span_le.mpr
    rintro _ ⟨n,b,rfl⟩
    let x := seq n
    let f := L.comp ((Q).right.flip x).toLinearMap
    change f b ∈ J.topologicalClosure
    have hf : Continuous f := hL.comp ((Q).right.flip x).continuous
    refine closure_minimal ?_ (hclosed.preimage hf) (hinner b)
    change Submodule.span 𝕜 (range fun z : (M).V × (M).V => (M).inner z.1 z.2) ≤
      Submodule.comap f J.topologicalClosure
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact J.le_topologicalClosure (Submodule.subset_span
      ⟨⟨⟨compactRankOne N x (i.map u), i.rankOne_projection_right x u⟩,
          ⟨compactRankOne N y (i.map v), i.rankOne_projection_right y v⟩⟩,
        i.rankOne_product x y u v⟩)
  intro T
  exact closure_minimal (Submodule.span_le.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩; exact hr x y))
    hclosed (compactRankOne_dense N T)

variable [E.StronglyContinuous] [SeparableSpace E.hilbert.V]

private theorem injective_corner : Function.Injective i.corner.toHom := by
  intro S T h
  apply Subtype.ext
  apply Subtype.ext
  ext x
  have he := congrArg (fun a : K => a.val.val (i.map x)) h
  change i.map (S.val.val (i.adjoint (i.map x))) = i.map (T.val.val (i.adjoint (i.map x))) at he
  rw [i.left_inverse] at he
  exact (i.left_inverse _).symm.trans ((congrArg i.adjoint he).trans (i.left_inverse _))

theorem corner_projection_absorb (T : compact E) :
    (P).left (i.corner.toHom T) = i.corner.toHom T ∧ (P).right (i.corner.toHom T) = i.corner.toHom T := by
  constructor
  · apply Subtype.ext
    have h := (map_mul i.amplify 1 T.val).symm.trans (congrArg i.amplify (one_mul T.val))
    exact h
  · apply Subtype.ext
    have h := (map_mul i.amplify T.val 1).symm.trans (congrArg i.amplify (mul_one T.val))
    exact h

section Restriction

variable {A B : Obj.{u} 𝕜 G} (C : CornerMultiplier B)
    (f : EquivHom A B)
    (hf : ∀ T, C.left (f.toHom T) = f.toHom T ∧ C.right (f.toHom T) = f.toHom T)

def restrictCorner : EquivHom A C.cornerObject where
  toHom :=
    { toFun := fun T => ⟨f.toHom T, hf T⟩
      map_smul' r T := Subtype.ext (map_smul f.toHom r T)
      map_zero' := Subtype.ext (map_zero f.toHom)
      map_add' T S := Subtype.ext (map_add f.toHom T S)
      map_mul' T S := Subtype.ext (map_mul f.toHom T S)
      map_star' T := Subtype.ext (map_star f.toHom T) }
  equivariant g T := Subtype.ext (f.equivariant g T)

private theorem restrictCorner_comp : (restrictCorner C f hf).comp C.cornerInclusion = f :=
  EquivHom.ext fun _ => rfl

private theorem restrictCorner_bijective
    (hi : Function.Injective f.toHom)
    (S : Set B.alg.carrier) (hS : Dense (Submodule.span 𝕜 S : Set B.alg.carrier))
    (hr : ∀ x ∈ S, C.left (C.right x) ∈ Set.range f.toHom) :
    Function.Bijective (restrictCorner C f hf).toHom := by
  refine ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩
  intro T
  have hI : Isometry f.toHom :=
    AddMonoidHomClass.isometry_of_norm _ (RealCStar.norm_map_eq_of_injective
      A.admissible.2.1 B.admissible.2.1 f.toHom hi)
  let R := C.left.comp C.right
  let D : A.alg.carrier →ₗ[𝕜] B.alg.carrier :=
    { toFun := f.toHom
      map_add' := map_add f.toHom
      map_smul' := map_smul f.toHom }
  have hspan : Submodule.span 𝕜 S ≤ D.range.comap R.toLinearMap :=
    Submodule.span_le.mpr hr
  have hR (a : B.alg.carrier) : R a ∈ Set.range f.toHom :=
    closure_minimal hspan (hI.isClosedEmbedding.isClosed_range.preimage R.continuous) (hS a)
  have hT : R T.val = T.val := (congrArg C.left T.property.2).trans T.property.1
  obtain ⟨x,hx⟩ := hR T.val
  exact ⟨x,Subtype.ext (hx.trans hT)⟩

end Restriction

def ontoProjectionCorner : EquivHom (compactObj E) (P).cornerObject :=
  restrictCorner (P) i.corner i.corner_projection_absorb

private theorem projection_rankOne_range (x y : (Q).V) :
    (P).left ((P).right (compactRankOne N x y)) ∈ Set.range i.corner.toHom := by
  refine ⟨compactRankOne E (i.adjoint x) (i.adjoint y), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change i.amplifyCLM ((M).rankOne (i.adjoint x) (i.adjoint y)) =
    i.projection.val * ((Q).rankOne x y * i.projection.val)
  rw [i.amplifyCLM_rankOne, HilbertModule.rankOne_mul_adjointable, HilbertModule.adjointable_mul_rankOne,
    i.projection_star, i.projection_apply, i.projection_apply]

theorem ontoProjectionCorner_bijective : Function.Bijective i.ontoProjectionCorner.toHom := by
  have h := restrictCorner_bijective (P) i.corner i.corner_projection_absorb
     (i.injective_corner) (Set.range fun p : (Q).V × (Q).V => (compactRankOne N p.1 p.2 : K))
     (compactRankOne_dense N)
  exact h (by rintro _ ⟨⟨x,y⟩,rfl⟩; exact i.projection_rankOne_range x y)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem corner_isIso_of_full
    (hmodule : (Q).CountablyGenerated)
    (hinner : Dense (Submodule.span 𝕜
      (Set.range fun z : (M).V × (M).V => (M).inner z.1 z.2) : Set X.alg.carrier)) :
    IsIso (ofHom i.corner) := by
  let e := MeyerNest.KKCone.isoOfBijective i.ontoProjectionCorner i.ontoProjectionCorner_bijective
  let : IsIso (ofHom (P).cornerInclusion) := (P).cornerInclusion_isIso (i.projection_full hmodule hinner)
  have he : ofHom i.corner = e.hom ≫ ofHom (P).cornerInclusion := by
    change ofHom i.corner = ofHom i.ontoProjectionCorner ≫ ofHom (P).cornerInclusion
    rw [← ofHom_comp]
    exact congrArg ofHom (restrictCorner_comp (P) i.corner i.corner_projection_absorb).symm
  rw [he]
  infer_instance

end Bost.Criterion.Universal.ModuleEmbedding
