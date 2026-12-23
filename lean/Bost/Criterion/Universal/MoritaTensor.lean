module

public import Bost.Criterion.Universal.CornerData
public import Bost.KK.Descent.Factorization.QuasihomHomotopy

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap

namespace Bost.Criterion.Universal.CornerData

open KK Analytic Statement KK.Factorization

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (D : CornerData X)

local instance : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

local notation "B" => X.alg.carrier
local notation "E" => D.E
local notation "M" => D.E.hilbert
local notation "K" => compact (D.E)
local notation "L" => compactObj (D.E)

set_option backward.isDefEq.respectTransparency false

def compactInclusion : K →⋆ₙₐ[𝕜] ↥((M).adjointable) := NonUnitalStarSubalgebraClass.subtype _

def moritaCycle : (L).Cycle X :=
  compactRepContinuous E (D.countablyGenerated) (compactInclusion D)
    (fun _ => le_rfl) (fun _ _ => rfl) (fun a => a.property)

def vectorOp (x : (M).V) : (M).V →L[𝕜] (M).V := ((M).right.flip x).comp (D.annihilate)

theorem vectorOp_apply (x y : (M).V) : vectorOp D x y = (M).right (D.annihilate y) x := rfl

def vectorOpStar (x : (M).V) : (M).V →L[𝕜] (M).V := (D.create).comp ((M).innerCLM x)

theorem vectorOp_isAdjoint (x : (M).V) : (M).IsAdjoint (vectorOp D x) (vectorOpStar D x) := by
  intro y z
  rw [vectorOp_apply,(M).inner_right_left]
  change star (D.annihilate y) * (M).inner x z = (M).inner y (D.create ((M).inner x z))
  have h (b : B) : (M).inner y (D.create b) = star (D.annihilate y)*b := by
    rw [← (M).inner_star (D.create b) y,D.adjoint,star_mul,star_star]
  rw [h]

def vectorAdjointable (x : (M).V) : (M).adjointable :=
  ⟨vectorOp D x,vectorOpStar D x,vectorOp_isAdjoint D x⟩

theorem vectorOp_norm_le (x : (M).V) : ‖vectorOp D x‖ ≤ ‖D.annihilate‖*‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [vectorOp_apply,mul_assoc,mul_comm ‖x‖ ‖y‖,← mul_assoc]
  exact ((M).right_bound _ _).trans (mul_le_mul_of_nonneg_right ((D.annihilate).le_opNorm y) (norm_nonneg _))

def moritaTensorLin : (M).V →ₗ[𝕜] K →ₗ[𝕜] K :=
  LinearMap.mk₂ 𝕜 (fun x T => ⟨vectorAdjointable D x*T.val,
    (M).adjointable_mul_mem_compact _ T.property⟩)
    (fun x y T => by
      apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro z
      change (M).right (D.annihilate (T.val.val z)) (x+y) = _
      rw [map_add]; rfl)
    (fun r x T => by
      apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro z
      change (M).right (D.annihilate (T.val.val z)) (r • x) = _
      rw [map_smul]; rfl)
    (fun x T S => by
      apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro z
      change vectorOp D x (T.val.val z+S.val.val z) = _
      rw [map_add]; rfl)
    (fun r x T => by
      apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro z
      change vectorOp D x (r • T.val.val z) = _
      rw [map_smul]; rfl)

def moritaTensor : (M).V →L[𝕜] K →L[𝕜] K :=
  (moritaTensorLin D).mkContinuous₂ ‖D.annihilate‖ fun x _ =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (vectorOp_norm_le D x) (norm_nonneg _))

theorem moritaTensor_val (x : (M).V) (T : K) :
    (moritaTensor D x T).val = vectorAdjointable D x*T.val := rfl

theorem vector_mul (x y : (M).V) :
    star (vectorAdjointable D x) * vectorAdjointable D y = cornerAdjHom D ((M).inner x y) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  change (star (vectorAdjointable D x)).val (vectorOp D y z) = cornerOp D _ z
  rw [show (star (vectorAdjointable D x)).val = vectorOpStar D x from
    ((M).isAdjoint_star _).unique (vectorOp_isAdjoint D x)]
  change D.create ((M).inner x ((M).right (D.annihilate z) y)) = _
  rw [(M).inner_right,cornerOp_apply]

def compactRankOne (x y : (M).V) : K :=
  ⟨(M).adjointableRankOne x y,(M).rankOne_mem_compact x y⟩

theorem moritaTensor_rankOne (x y : (M).V) (b : B) :
    moritaTensor D x (compactRankOne D (D.create b) y) =
      compactRankOne D ((M).right b x) y := by
  apply Subtype.ext
  apply Subtype.ext
  change (vectorAdjointable D x).val * (M).rankOne (D.create b) y = _
  rw [(M).adjointable_mul_rankOne]
  change (M).rankOne (vectorOp D x (D.create b)) y = (M).rankOne ((M).right b x) y
  rw [vectorOp_apply,D.annihilate_create]

theorem compactRankOne_continuous (y : (M).V) : Continuous fun x => compactRankOne D x y :=
  (((M).continuous_rankOne_left y).subtype_mk _).subtype_mk _

theorem compactRankOne_dense : Dense (Submodule.span 𝕜
    (Set.range fun p : (M).V × (M).V => compactRankOne D p.1 p.2) : Set K) := by
  let S := Submodule.span 𝕜 (Set.range fun p : (M).V × (M).V => compactRankOne D p.1 p.2)
  let l : K →ₗ[𝕜] (M).adjointable := (compact (D.E)).toNonUnitalSubalgebra.toSubmodule.subtype
  have e : Subtype.val '' (S : Set K) =
      (Submodule.span 𝕜 (Set.range fun p : (M).V × (M).V => (M).adjointableRankOne p.1 p.2) : Set (M).adjointable) := by
    change ((S.map l : Submodule 𝕜 (M).adjointable) : Set (M).adjointable) = _
    rw [show S = Submodule.span 𝕜 (Set.range fun p : (M).V × (M).V => compactRankOne D p.1 p.2) from rfl,
      Submodule.map_span, ← Set.range_comp]
    rfl
  intro T
  change T ∈ closure (S : Set K)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,e]
  exact ((M).mem_closure_adjointableRankOne T.val).mpr T.property

def compactRankOneCLM (y : (M).V) : (M).V →L[𝕜] K where
  toFun x := compactRankOne D x y
  map_add' x z := by
    apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro t
    change (M).rankOne (x+z) y t = (M).rankOne x y t + (M).rankOne z y t
    simp only [(M).rankOne_apply,map_add]
  map_smul' r x := by
    apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro t
    change (M).rankOne (r • x) y t = r • (M).rankOne x y t
    simp only [(M).rankOne_apply,map_smul]
  cont := compactRankOne_continuous D y

private theorem mapsTo_closed_of_dense_span {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] (f : V →L[𝕜] W)
    (S : Set V) (hS : Dense (Submodule.span 𝕜 S : Set V))
    (T : Submodule 𝕜 W) (hT : IsClosed (T : Set W)) (h : ∀ x ∈ S, f x ∈ T) (x : V) :
    f x ∈ T := by
  have hs : Submodule.span 𝕜 S ≤ T.comap f.toLinearMap := Submodule.span_le.mpr h
  exact closure_minimal (fun x hx => hs hx) (hT.preimage f.continuous) (hS x)

def moritaTensorSpan : Submodule 𝕜 K :=
  (Submodule.span 𝕜 (Set.range fun p : (M).V × K => moritaTensor D p.1 p.2)).topologicalClosure

theorem moritaTensorSpan_mem (x : (M).V) (T : K) :
    moritaTensor D x T ∈ moritaTensorSpan D :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,T),rfl⟩)

theorem rankOne_mem_moritaTensorSpan (v w : (M).V) :
    compactRankOne D v w ∈ moritaTensorSpan D := by
  obtain ⟨x,hx⟩ := D.countablyGenerated
  apply mapsTo_closed_of_dense_span (compactRankOneCLM D w)
    {z : (M).V | ∃ n b, (M).right b (x n)=z} hx (moritaTensorSpan D)
    (Submodule.isClosed_topologicalClosure _) _ v
  rintro _ ⟨n,b,rfl⟩
  change compactRankOne D ((M).right b (x n)) w ∈ moritaTensorSpan D
  rw [← moritaTensor_rankOne]
  exact moritaTensorSpan_mem D _ _

theorem moritaTensor_dense : Dense
    (Submodule.span 𝕜 (Set.range fun p : (M).V × K => moritaTensor D p.1 p.2) : Set K) := by
  intro T
  change T ∈ moritaTensorSpan D
  apply mapsTo_closed_of_dense_span (ContinuousLinearMap.id 𝕜 K)
    (Set.range fun p : (M).V × (M).V => compactRankOne D p.1 p.2) (compactRankOne_dense D)
    (moritaTensorSpan D) (Submodule.isClosed_topologicalClosure _) _ T
  rintro _ ⟨⟨v,w⟩,rfl⟩
  exact rankOne_mem_moritaTensorSpan D v w

end Bost.Criterion.Universal.CornerData
