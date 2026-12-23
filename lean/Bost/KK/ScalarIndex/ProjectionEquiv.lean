module

public import Bost.Criterion.Haar.CompactGreenJulgProjectionCycle
public import Bost.KK.Uniqueness.Module

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar Uniqueness _root_.Bost.KK.Group

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {G : Type v} [Group G] [TopologicalSpace G]
  {β : IsometricAction 𝕜 G B} [β.StronglyContinuous]
  (E F : EquivariantHilbertModule.{w} β) [E.StronglyContinuous] [F.StronglyContinuous]
  (hE : E.hilbert.CountablyGenerated) (hF : F.hilbert.CountablyGenerated)

local notation "M" => E.hilbert
local notation "N" => F.hilbert
local notation "S" => sumModule (M) (M)
local notation "T" => sumModule (N) (N)

variable (e : E.hilbert.V ≃ₗᵢ[𝕜] F.hilbert.V)
  (he : ∀ x y, F.hilbert.inner (e x) (e y)=E.hilbert.inner x y)
  (heg : ∀ g x,e (E.act g x)=F.act g (e x))

omit [TopologicalSpace G] [β.StronglyContinuous] [E.StronglyContinuous] [F.StronglyContinuous] in
include he in
theorem pairIso_inner (x y : (S).V) :
    (T).inner (sumMk (N) (N) (e x.1) (e x.2)) (sumMk (N) (N) (e y.1) (e y.2)) = (S).inner x y := by
  change (N).inner (e x.1) (e y.1)+(N).inner (e x.2) (e y.2)=
    (M).inner x.1 y.1+(M).inner x.2 y.2
  rw [he,he]

def pairIso : (S).V ≃ₗᵢ[𝕜] (T).V where
  toFun x := sumMk (N) (N) (e x.1) (e x.2)
  invFun x := sumMk (M) (M) (e.symm x.1) (e.symm x.2)
  left_inv x := SumSpace.ext (e.symm_apply_apply x.1) (e.symm_apply_apply x.2)
  right_inv x := SumSpace.ext (e.apply_symm_apply x.1) (e.apply_symm_apply x.2)
  map_add' x y := SumSpace.ext (map_add e x.1 y.1) (map_add e x.2 y.2)
  map_smul' z x := SumSpace.ext (map_smul e z x.1) (map_smul e z x.2)
  norm_map' x := by
    let y : (T).V := sumMk (N) (N) (e x.1) (e x.2)
    change ‖y‖=‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖y‖^2 = ‖(T).inner y y‖ := ((T).inner_norm y).symm
      _ = ‖(S).inner x x‖ := congrArg norm (pairIso_inner E F e he x x)
      _ = _ := (S).inner_norm x

variable (p q : E.hilbert.adjointable) (r s : F.hilbert.adjointable)
  (hp : p*p=p) (hq : q*q=q) (hr : r*r=r) (hs : s*s=s)
  (hps : star p=p) (hqs : star q=q) (hrs : star r=r) (hss : star s=s)
  (hpg : ∀ g, E.translate g p=p) (hqg : ∀ g, E.translate g q=q)
  (hrg : ∀ g, F.translate g r=r) (hsg : ∀ g, F.translate g s=s)
  (hpq : p.val-q.val ∈ E.hilbert.compactOperators) (hrs' : r.val-s.val ∈ F.hilbert.compactOperators)
  (hpr : ∀ x,e (p.val x)=r.val (e x)) (hqs' : ∀ x,e (q.val x)=s.val (e x))

def projectionPairEquiv : CycleEquiv
    (Criterion.Haar.greenRelativeProjectionCycle E hE p q hp hq hps hqs hpg hqg hpq).toKasparovCycle
    (Criterion.Haar.greenRelativeProjectionCycle F hF r s hr hs hrs hss hrg hsg hrs').toKasparovCycle where
  map := (pairIso E F e he).toContinuousLinearEquiv
  right x b := SumSpace.ext (right_of_inner e he x.1 b) (right_of_inner e he x.2 b)
  inner := pairIso_inner E F e he
  action g x := SumSpace.ext (heg g x.1) (heg g x.2)
  grading x := SumSpace.ext rfl (map_neg e x.2)
  representation z x := by
    apply SumSpace.ext
    · change e (z • p.val x.1) = z • r.val (e x.1)
      rw [map_smul,hpr]
    · change e (z • q.val x.2) = z • s.val (e x.2)
      rw [map_smul,hqs']
  operator _ := rfl

end Bost.KK.ScalarIndex
