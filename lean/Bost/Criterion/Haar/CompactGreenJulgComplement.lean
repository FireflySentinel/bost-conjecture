module

public import Bost.Criterion.Haar.CompactGreenJulgCompressionOperators
public import Bost.KK.Group.DirectSum
public import Bost.Analytic.GradedMultiplierCycle

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

open KK.Group Set ContinuousLinearMap Statement

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)
  (V : Submodule ℂ M.V) (hV : IsClosed (V : Set M.V))
  (hr : ∀ (b : B) (v : V), M.right b v.val ∈ V)
  (p : M.adjointable) (hp : p*p=p) (hs : star p=p)
  (he : (V : Set M.V) = Set.range p.val)

local instance greenComplementCStar : Fact (IsCStar ℂ B) := ⟨cstar_isCStar_generic B⟩

local notation "N" => M.closedModule V hV hr
local notation "q" => (1-p)

include hp in
theorem projectionComplement_square : q*q=q := by
  simp only [sub_mul,mul_sub,one_mul,mul_one,hp,sub_self,sub_zero]

include hs in
theorem projectionComplement_star : star q=q := by rw [star_sub,star_one,hs]

def complementRange : Submodule ℂ M.V := LinearMap.range (q).val.toLinearMap

theorem complementRange_eq : (complementRange M p : Set M.V) = range (q).val := rfl

include hp in
theorem complementRange_closed : IsClosed (complementRange M p : Set M.V) := by
  have h : (complementRange M p : Set M.V)={x | (q).val x=x} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact congrArg (fun T : M.adjointable => T.val y) (projectionComplement_square M p hp)
    · intro hx
      exact ⟨x,hx⟩
  rw [h]
  exact isClosed_eq (q).val.continuous continuous_id

theorem complementRange_right (b : B) (x : complementRange M p) :
    M.right b x.val ∈ complementRange M p := by
  obtain ⟨y,hy⟩ := x.property
  refine ⟨M.right b y,?_⟩
  exact ((M.isAdjoint_star q).rightLinear y b).trans (congrArg (M.right b) hy)

def complementModule : HilbertModule ℂ B :=
  M.closedModule (complementRange M p) (complementRange_closed M p hp) (complementRange_right M p)

local notation "K" => complementModule M p hp
local notation "S" => sumModule (N) (K)

def closedModuleSumTo : (S).V →ₗ[ℂ] M.V where
  toFun z := z.1.val+z.2.val
  map_add' x y := by
    change (x.1.val+y.1.val)+(x.2.val+y.2.val)=_
    abel
  map_smul' r z := by
    change r • z.1.val+r • z.2.val=_
    rw [smul_add]
    rfl

def closedModuleSumFrom : M.V →ₗ[ℂ] (S).V where
  toFun x := sumMk (N) (K) (M.closedModuleProject V hV hr p he x)
    (M.closedModuleProject (complementRange M p) (complementRange_closed M p hp)
      (complementRange_right M p) q (complementRange_eq M p) x)
  map_add' _ _ := SumSpace.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := SumSpace.ext (map_smul _ _ _) (map_smul _ _ _)

include hp hs he in
theorem closedModuleSum_orthogonal (x : (N).V) (y : (K).V) :
    M.inner x.val y.val=0 := by
  have hx : x.val ∈ range p.val := by rw [← he]; exact x.property
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := y.property
  rw [← hu,← hv,M.isAdjoint_star p,hs]
  have hzero : p*q=0 := by rw [mul_sub,mul_one,hp,sub_self]
  change M.inner u (p.val ((q).val v))=0
  exact (congrArg (M.inner u) (congrArg (fun T : M.adjointable => T.val v) hzero)).trans (M.inner_zero_right u)

include hp hs he in
theorem closedModuleSum_inner (x y : (S).V) :
    M.inner (closedModuleSumTo M V hV hr p hp x) (closedModuleSumTo M V hV hr p hp y) =
      (S).inner x y := by
  change M.inner (x.1.val+x.2.val) (y.1.val+y.2.val)=
    M.inner x.1.val y.1.val+M.inner x.2.val y.2.val
  have hx := closedModuleSum_orthogonal M V hV hr p hp hs he x.1 y.2
  have hy := closedModuleSum_orthogonal M V hV hr p hp hs he y.1 x.2
  have hy' : M.inner x.2.val y.1.val=0 := by
    rw [← M.inner_star,hy,star_zero]
  rw [M.inner_add_left,M.inner_add,M.inner_add,hx,hy',add_zero,zero_add]

include hp he in
theorem closedModuleSum_to_from (x : M.V) :
    closedModuleSumTo M V hV hr p hp (closedModuleSumFrom M V hV hr p hp he x)=x := by
  change p.val x+(q).val x=x
  change p.val x+(1-p.val) x=x
  simp

include hp he in
theorem closedModuleSum_from_to (x : (S).V) :
    closedModuleSumFrom M V hV hr p hp he (closedModuleSumTo M V hV hr p hp x)=x := by
  have hx : x.1.val ∈ range p.val := by rw [← he]; exact x.1.property
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := x.2.property
  have hpq : p*q=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : q*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  apply SumSpace.ext <;> apply Subtype.ext
  · change p.val (x.1.val+x.2.val)=x.1.val
    rw [map_add,← hu,← hv]
    change p.val (p.val u)+p.val ((q).val v)=p.val u
    rw [show p.val (p.val u)=p.val u from congrArg (fun T : M.adjointable => T.val u) hp,
        show p.val ((q).val v)=0 from congrArg (fun T : M.adjointable => T.val v) hpq,add_zero]
  · change (q).val (x.1.val+x.2.val)=x.2.val
    rw [map_add,← hu,← hv]
    change (q).val (p.val u)+(q).val ((q).val v)=(q).val v
    rw [show (q).val (p.val u)=0 from congrArg (fun T : M.adjointable => T.val u) hqp,
        show (q).val ((q).val v)=(q).val v from congrArg (fun T : M.adjointable => T.val v)
          (projectionComplement_square M p hp),zero_add]

def closedModuleSumIso : (S).V ≃ₗᵢ[ℂ] M.V where
  toFun := closedModuleSumTo M V hV hr p hp
  invFun := closedModuleSumFrom M V hV hr p hp he
  left_inv := closedModuleSum_from_to M V hV hr p hp he
  right_inv := closedModuleSum_to_from M V hV hr p hp he
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by
    have h := congrArg norm (closedModuleSum_inner M V hV hr p hp hs he x x)
    rw [M.inner_norm,(S).inner_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Bost.Analytic.HilbertModule
