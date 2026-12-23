module

public import Bost.KK.Descent.Factorization.CycleAlgebraBasic

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable

set_option backward.isDefEq.respectTransparency false

local instance cycleAlgebraCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleAlgebraRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleAlgebraRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

private theorem quasi_inverse_eq {R : Type*} [Ring R] (x u v : R)
    (hu : u+x+x*u=0) (hv : x+v+v*x=0) : u=v := by
  have hu' : (1+x)*(1+u)=1 := by
    simp only [mul_add,add_mul,one_mul,mul_one]
    calc
      _=1+(u+x+x*u) := by abel
      _=1 := by rw [hu,add_zero]
  have hv' : (1+v)*(1+x)=1 := by
    simp only [mul_add,add_mul,one_mul,mul_one]
    calc
      _=1+(x+v+v*x) := by abel
      _=1 := by rw [hv,add_zero]
  apply add_left_cancel (a:=1)
  calc
    1+u = ((1+v)*(1+x))*(1+u) := by rw [hv',one_mul]
    _ = 1+v := by rw [mul_assoc,hu',mul_one]

private theorem starGraph_isCStar {L T R : Type*} [NonUnitalNormedRing L] [NonUnitalNormedRing T]
    [StarRing L] [StarRing T] [Ring R] [StarRing R]
    [NormedSpace 𝕜 L] [NormedSpace 𝕜 T] [StarModule 𝕜 L] [StarModule 𝕜 T]
    [IsScalarTower 𝕜 L L] [IsScalarTower 𝕜 T T] [SMulCommClass 𝕜 L L] [SMulCommClass 𝕜 T T]
    (f : L →ₙ+* R) (g : T →ₙ+* R)
    (hf : ∀ a, f (star a)=star (f a)) (hg : ∀ a, g (star a)=star (g a))
    (hs : ∀ (t : 𝕜) (a : L) (b : T), g b=f a → g (t • b)=f (t • a))
    (hB : IsCStar 𝕜 L) (hT : IsCStar 𝕜 T) : IsCStar 𝕜 (starGraph f g hf hg hs) := by
  rw [isCStar_iff_quasi]
  intro a
  obtain ⟨u,hu,hu'⟩ := (isCStar_iff_quasi.mp hB) a.val.1
  obtain ⟨v,hv,hv'⟩ := (isCStar_iff_quasi.mp hT) a.val.2
  have ha : g a.val.2=f a.val.1 := a.property
  let k := g (star a.val.2*a.val.2)
  have hk : f (star a.val.1*a.val.1)=k := by rw [map_mul,hf,← ha,← hg,← map_mul]
  have h₁ : f u+k+k*f u=0 := by
    have h := congrArg f hu
    simp only [map_add,map_zero] at h
    rwa [map_mul f (star a.val.1*a.val.1) u,hk] at h
  have h₂ : k+g v+g v*k=0 := by
    have h := congrArg g hv'
    simp only [map_add,map_zero] at h
    rwa [map_mul g v (star a.val.2*a.val.2)] at h
  have hmem : (u,v) ∈ starGraph f g hf hg hs := (quasi_inverse_eq k (f u) (g v) h₁ h₂).symm
  exact ⟨⟨(u,v),hmem⟩,Subtype.ext (Prod.ext hu hv),Subtype.ext (Prod.ext hu' hv')⟩

theorem cycleAlgebra_isCStar : IsCStar 𝕜 (cycleAlgebra c hc) :=
  starGraph_isCStar (liftQuotientHom c hc) ((q c).toRingHom.toNonUnitalRingHom)
    (q_liftMatrix_star c hc) (map_star (q c)) (quotient_graph_smul c)
    (Matrix2.obj X).admissible.2.1 (adjointable_isCStar (M))

end Bost.KK.Factorization
