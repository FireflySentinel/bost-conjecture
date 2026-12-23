module

public import Bost.Criterion.Haar.CompactGreenJulgProjectionCycle
public import Bost.KK.Group.Inverse

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.ScalarIndex

open Analytic Statement _root_.Bost.KK.Group Factorization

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
local notation "D" => HilbertModule.adjointable (M)
local notation "D'" => HilbertModule.adjointable (N)
local notation "L" => sumModule (M) (N)
local notation "S" => sumModule (M) (M)
local notation "T" => sumModule (N) (N)
local notation "U" => sumModule (L) (L)
local notation "V" => sumModule (S) (T)

abbrev swapMiddle (x : (U).V) : (V).V :=
  sumMk (S) (T) (sumMk (M) (M) x.1.1 x.2.1) (sumMk (N) (N) x.1.2 x.2.2)

abbrev swapMiddleInv (x : (V).V) : (U).V :=
  sumMk (L) (L) (sumMk (M) (N) x.1.1 x.2.1) (sumMk (M) (N) x.1.2 x.2.2)

omit [TopologicalSpace G] [β.StronglyContinuous] [E.StronglyContinuous] [F.StronglyContinuous] in
theorem swapMiddle_inner (x y : (U).V) : (V).inner (swapMiddle E F x) (swapMiddle E F y) = (U).inner x y := by
  change ((M).inner x.1.1 y.1.1 + (M).inner x.2.1 y.2.1) + ((N).inner x.1.2 y.1.2 + (N).inner x.2.2 y.2.2) =
    ((M).inner x.1.1 y.1.1 + (N).inner x.1.2 y.1.2) + ((M).inner x.2.1 y.2.1 + (N).inner x.2.2 y.2.2)
  abel

def swapMiddleIso : (U).V ≃ₗᵢ[𝕜] (V).V where
  toFun := swapMiddle E F
  invFun := swapMiddleInv E F
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have h := congrArg norm (swapMiddle_inner E F x x)
    simp only [HilbertModule.inner_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

variable (p q : E.hilbert.adjointable) (r s : F.hilbert.adjointable)
  (hp : p*p=p) (hq : q*q=q) (hr : r*r=r) (hs : s*s=s)
  (hps : star p=p) (hqs : star q=q) (hrs : star r=r) (hss : star s=s)
  (hpg : ∀ g, E.translate g p=p) (hqg : ∀ g, E.translate g q=q)
  (hrg : ∀ g, F.translate g r=r) (hsg : ∀ g, F.translate g s=s)
  (hpq : p.val-q.val ∈ E.hilbert.compactOperators) (hrs' : r.val-s.val ∈ F.hilbert.compactOperators)

abbrev aCycle := Criterion.Haar.greenRelativeProjectionCycle E hE p q hp hq hps hqs hpg hqg hpq
abbrev bCycle := Criterion.Haar.greenRelativeProjectionCycle F hF r s hr hs hrs hss hrg hsg hrs'

local notation "P" => diagAdj (M) (N) (p,r)
local notation "Q" => diagAdj (M) (N) (q,s)

omit [TopologicalSpace G] [β.StronglyContinuous] [E.StronglyContinuous] [F.StronglyContinuous] in
theorem diagProjection_idem (a : D) (b : D') (ha : a*a=a) (hb : b*b=b) :
    diagAdj (M) (N) (a,b)*diagAdj (M) (N) (a,b)=diagAdj (M) (N) (a,b) := by
  rw [← map_mul]
  exact congrArg (diagAdj (M) (N)) (Prod.ext ha hb)

omit [TopologicalSpace G] [β.StronglyContinuous] [E.StronglyContinuous] [F.StronglyContinuous] in
theorem diagProjection_star (a : D) (b : D') (ha : star a=a) (hb : star b=b) :
    star (diagAdj (M) (N) (a,b))=diagAdj (M) (N) (a,b) := by
  rw [← map_star]
  exact congrArg (diagAdj (M) (N)) (Prod.ext ha hb)

omit [TopologicalSpace G] [β.StronglyContinuous] [E.StronglyContinuous] [F.StronglyContinuous] in
theorem diagProjection_equivariant (a : D) (b : D') (ha : ∀ g, E.translate g a=a) (hb : ∀ g, F.translate g b=b) (g : G) :
    (sumEquivariant E F).translate g (diagAdj (M) (N) (a,b))=diagAdj (M) (N) (a,b) := by
  apply Subtype.ext
  change (sumEquivariant E F).translateMap g (diagOp (M) (N) a.val b.val)=_
  rw [sumEquivariant_translateMap_diagOp]
  rw [show E.translateMap g a.val=a.val from congrArg Subtype.val (ha g),
    show F.translateMap g b.val=b.val from congrArg Subtype.val (hb g)]
  rfl

omit [TopologicalSpace G] [β.StronglyContinuous] [E.StronglyContinuous] [F.StronglyContinuous] in
theorem diagProjection_compact (a b : D) (c d : D')
    (hab : a.val-b.val ∈ (M).compactOperators) (hcd : c.val-d.val ∈ (N).compactOperators) :
    (diagAdj (M) (N) (a,c)).val-(diagAdj (M) (N) (b,d)).val ∈ (L).compactOperators := by
  have h : (diagAdj (M) (N) (a,c)).val-(diagAdj (M) (N) (b,d)).val =
      diagOp (M) (N) (a.val-b.val) (c.val-d.val) := by
    apply ContinuousLinearMap.ext
    intro x
    exact SumSpace.ext rfl rfl
  rw [h]
  exact diagOp_mem_compact (M) (N) hab hcd

local instance projectionSumStronglyContinuous : (sumEquivariant E F).StronglyContinuous :=
  ⟨fun z => (prodToSum E.hilbert F.hilbert).continuous.comp
    ((EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) z.1).prodMk
      (EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := F) z.2))⟩

abbrev diagCycle := Criterion.Haar.greenRelativeProjectionCycle (sumEquivariant E F)
  (sum_countablyGenerated hE hF) P Q (diagProjection_idem E F p r hp hr) (diagProjection_idem E F q s hq hs)
  (diagProjection_star E F p r hps hrs) (diagProjection_star E F q s hqs hss)
  (diagProjection_equivariant E F p r hpg hrg) (diagProjection_equivariant E F q s hqg hsg)
  (diagProjection_compact E F p q r s hpq hrs')

def diagProjectionCycleEquiv : CycleEquiv
    (diagCycle E F hE hF p q r s hp hq hr hs hps hqs hrs hss hpg hqg hrg hsg hpq hrs').toKasparovCycle
    (sumCycleC (aCycle E hE p q hp hq hps hqs hpg hqg hpq) (bCycle F hF r s hr hs hrs hss hrg hsg hrs')).toKasparovCycle where
  map := (swapMiddleIso E F).toContinuousLinearEquiv
  right _ _ := rfl
  inner := swapMiddle_inner E F
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

end Bost.KK.ScalarIndex
