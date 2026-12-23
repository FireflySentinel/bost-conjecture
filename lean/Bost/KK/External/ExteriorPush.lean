module

public import Bost.KK.External.TensorOperator
public import Bost.KK.External.InteriorSpan

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap Filter
open scoped Topology

namespace Bost.KK.External.TensorModel

universe u


variable {B C N L K : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra N]
    [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra K] {M : HilbertModule.{0,u,u} ℂ B} {Q : HilbertModule.{0,u,u} ℂ C}
    (e : ModuleEmbedding (N := N) (L₀ := L) M) (f : ModuleEmbedding (N := N) (L₀ := K) Q)
    (q : B →⋆ₙₐ[ℂ] C) (T : M.V →L[ℂ] C →L[ℂ] Q.V)

local notation "Coefficient" => MinimalTensor C N
local notation "Base" => MinimalTensor B N
local instance exteriorPushOrder1 : PartialOrder (Coefficient) := CStarAlgebra.spectralOrder _
local instance exteriorPushStarOrder1 : StarOrderedRing (Coefficient) := CStarAlgebra.spectralOrderedRing _
local instance exteriorPushOrder2 : PartialOrder N := CStarAlgebra.spectralOrder _
local instance exteriorPushStarOrder2 : StarOrderedRing N := CStarAlgebra.spectralOrderedRing _

def tensorPushHom : Base →⋆ₙₐ[ℂ] Coefficient :=
  minimalMapBoth q (NonUnitalStarAlgHom.id ℂ N)

def standard (C₀ : Type*) [NonUnitalCStarAlgebra C₀] [PartialOrder C₀] [StarOrderedRing C₀] : HilbertModule ℂ C₀ :=
  HilbertModule.nonUnitalStandard (B := C₀)

def standardLeft (C₀ : Type*) [NonUnitalCStarAlgebra C₀] [PartialOrder C₀] [StarOrderedRing C₀] :
    C₀ →⋆ₙₐ[ℂ] (standard C₀).adjointable where
  toFun c := ⟨ContinuousLinearMap.mul ℂ C₀ c,ContinuousLinearMap.mul ℂ C₀ (star c),fun x y => by
    change C₀ at x y
    change star (c*x)*y = star x*(star c*y)
    rw [star_mul,mul_assoc]⟩
  map_zero' := Subtype.ext (map_zero (ContinuousLinearMap.mul ℂ C₀))
  map_add' a b := Subtype.ext (map_add (ContinuousLinearMap.mul ℂ C₀) a b)
  map_mul' a b := Subtype.ext (ContinuousLinearMap.ext fun x => mul_assoc a b x)
  map_smul' r a := Subtype.ext (map_smul (ContinuousLinearMap.mul ℂ C₀) r a)
  map_star' a := Subtype.ext (((standard C₀).isAdjoint_star _) |>.unique (show (standard C₀).IsAdjoint
    (ContinuousLinearMap.mul ℂ C₀ a) (ContinuousLinearMap.mul ℂ C₀ (star a)) from fun x y => by
      change C₀ at x y
      change star (a*x)*y = star x*(star a*y)
      rw [star_mul,mul_assoc])).symm

def tensorPushRep : Unitization ℂ (Base) →⋆ₙₐ[ℂ] (standard (Coefficient)).adjointable :=
  (Unitization.starLift ((standardLeft (Coefficient)).comp (tensorPushHom (N := N) q))).toNonUnitalStarAlgHom

theorem tensorPushRep_coeff (b : Base) :
    (coefficientRep (standard (Coefficient)) (tensorPushRep q) b).val =
      ContinuousLinearMap.mul ℂ (Coefficient) (tensorPushHom q b) := by
  have h := Unitization.starLift.symm_apply_apply ((standardLeft (Coefficient)).comp (tensorPushHom (N := N) q))
  have h₁ := congrArg (fun j : Base →⋆ₙₐ[ℂ] (standard (Coefficient)).adjointable => (j b).val) h
  exact h₁

def pushInterior : HilbertModule ℂ Coefficient :=
  tensorModule (hilb e) (standard (Coefficient)) (tensorPushRep q)

def generatorsIn (p : (M.V × N) × (C × N)) : (pushInterior e q).V :=
  moduleTmul (hilb e) (standard (Coefficient)) (tensorPushRep q) (tmul e p.1.1 p.1.2) (minimalElementary p.2.1 p.2.2)

def generatorsOut (p : (M.V × N) × (C × N)) : (hilb f).V :=
  tmul f (T p.1.1 p.2.1) (p.1.2 * p.2.2)

variable (hT : ∀ x y c d, Q.inner (T x c) (T y d) = star c * (q (M.inner x y) * d))
  (hD : Dense (Submodule.span ℂ (Set.range fun p : M.V × C => T p.1 p.2) : Set Q.V))

private theorem pushElementaryPair (b : B) (c d : C) (n n' m m' : N) :
    minimalElementary (star c * (q b * d)) (star (n * m) * (n' * m')) =
      star (minimalElementary c m) *
        (tensorPushHom q (minimalElementary b (star n * n')) * minimalElementary d m') := by
  simp only [tensorPushHom, minimalMapBoth_elementary, NonUnitalStarAlgHom.coe_id, id_eq,
    elementary_star, elementary_mul, star_mul, mul_assoc]

include hT in
theorem push_pair (p p' : (M.V × N) × (C × N)) :
    (hilb f).inner (generatorsOut f T p) (generatorsOut f T p') =
      (pushInterior e q).inner (generatorsIn e q p) (generatorsIn e q p') := by
  rcases p with ⟨⟨x,n⟩,⟨c,m⟩⟩
  rcases p' with ⟨⟨y,n'⟩,⟨d,m'⟩⟩
  have hOut :
      (hilb f).inner (generatorsOut f T ((x,n),(c,m))) (generatorsOut f T ((y,n'),(d,m'))) =
        minimalElementary (star c * (q (M.inner x y) * d)) (star (n * m) * (n' * m')) := by
    change (hilb f).inner (tmul f (T x c) (n * m)) (tmul f (T y d) (n' * m')) = _
    rw [inner_tmul, hT x y c d]
  have hIn :
      (pushInterior e q).inner (generatorsIn e q ((x,n),(c,m))) (generatorsIn e q ((y,n'),(d,m'))) =
        star (minimalElementary c m) *
          (tensorPushHom q (minimalElementary (M.inner x y) (star n * n')) * minimalElementary d m') := by
    calc
      _ = (standard Coefficient).inner (minimalElementary c m)
          ((coefficientRep (standard Coefficient) (tensorPushRep q)
            ((hilb e).inner (tmul e x n) (tmul e y n'))).val (minimalElementary d m')) :=
        moduleTmul_inner (hilb e) (standard Coefficient) (tensorPushRep q)
          (tmul e x n) (tmul e y n') (minimalElementary c m) (minimalElementary d m')
      _ = (standard Coefficient).inner (minimalElementary c m)
          (ContinuousLinearMap.mul ℂ Coefficient
            (tensorPushHom q (minimalElementary (M.inner x y) (star n * n')))
            (minimalElementary d m')) := by
        let D := standard Coefficient
        let b := (hilb e).inner (tmul e x n) (tmul e y n')
        let b' : Base := minimalElementary (M.inner x y) (star n * n')
        have hb : b = b' := inner_tmul e x y n n'
        have h := (congrArg (fun b : Base => (coefficientRep D (tensorPushRep q) b).val) hb).trans
          (tensorPushRep_coeff q b')
        exact congrArg (fun S : D.V →L[ℂ] D.V => D.inner (minimalElementary c m)
          (S (minimalElementary d m'))) h
      _ = _ := rfl
  exact hOut.trans ((pushElementaryPair q (M.inner x y) c d n n' m m').trans hIn.symm)

include hD in
theorem push_dense_out : Dense (Submodule.span ℂ (Set.range (generatorsOut f T)) : Set (hilb f).V) := by
  let S := (Submodule.span ℂ (Set.range (generatorsOut f T))).topologicalClosure
  have hS : IsClosed (S : Set (hilb f).V) := Submodule.isClosed_topologicalClosure _
  have h₁ (x : M.V) (c : C) (m : N) : tmul f (T x c) m ∈ S := by
    have hu := CStarAlgebra.increasingApproximateUnit N
    have h := ((tmulCLM f (T x c)).continuous.tendsto m).comp (hu.tendsto_mul_left m)
    exact hS.mem_of_tendsto h (Filter.Eventually.of_forall fun n =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨((x,m),(c,n)),rfl⟩))
  have h₂ (z : Q.V) (n : N) : tmul f z n ∈ S := by
    let A := (tmulCLM f).flip n
    have hsp : Submodule.span ℂ (Set.range fun p : M.V × C => T p.1 p.2) ≤ S.comap A.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,c⟩,rfl⟩
      exact h₁ x c n
    exact closure_minimal hsp (hS.preimage A.continuous) (hD z)
  have hsp : Submodule.span ℂ (Set.range fun p : Q.V × N => tmul f p.1 p.2) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z,n⟩,rfl⟩
    exact h₂ z n
  exact fun z => closure_minimal hsp hS (dense_tmul_span f z)

theorem push_dense_in : Dense (Submodule.span ℂ (Set.range (generatorsIn e q)) : Set (pushInterior e q).V) :=
  moduleTmul_dense_generators (hilb e) (standard (Coefficient)) (tensorPushRep q)
    (fun p : M.V × N => tmul e p.1 p.2) (fun p : C × N => minimalElementary p.1 p.2)
    (dense_tmul_span e) dense_minimalElementary

include hD hT in
def exteriorPushEquiv : (pushInterior e q).V ≃ₗᵢ[ℂ] (hilb f).V :=
  HilbertModule.equivalenceOfSpanningFamily (pushInterior e q) (hilb f) (generatorsIn e q) (generatorsOut f T)
    (push_dense_in e q) (push_dense_out f T hD) (push_pair e f q T hT)

include hD hT in
@[simp] theorem exteriorPushEquiv_pure (x : M.V) (n : N) (c : C) (m : N) :
    exteriorPushEquiv e f q T hT hD (generatorsIn e q ((x,n),(c,m))) = tmul f (T x c) (n*m) :=
  HilbertModule.equivalenceOfSpanningFamily_apply _ _ _ _ _ _ _ ((x,n),(c,m))

include hD hT in
def exteriorPushMap : (hilb e).V →L[ℂ] (Coefficient) →L[ℂ] (hilb f).V :=
  ((ContinuousLinearMap.compL ℂ (Coefficient) (pushInterior e q).V (hilb f).V)
    (exteriorPushEquiv e f q T hT hD).toLinearIsometry.toContinuousLinearMap).comp
    (moduleTmulCLM (hilb e) (standard (Coefficient)) (tensorPushRep q))

include hD hT in
@[simp] theorem exteriorPushMap_pure (x : M.V) (n : N) (c : C) (m : N) :
    exteriorPushMap e f q T hT hD (tmul e x n) (minimalElementary c m) = tmul f (T x c) (n*m) :=
  exteriorPushEquiv_pure e f q T hT hD x n c m

include hD hT in
theorem exteriorPushMap_inner (x y : (hilb e).V) (c d : Coefficient) :
    (hilb f).inner (exteriorPushMap e f q T hT hD x c) (exteriorPushMap e f q T hT hD y d) =
      star c * (tensorPushHom q ((hilb e).inner x y) * d) := by
  have h := HilbertModule.equivalenceOfSpanningFamily_inner (pushInterior e q) (hilb f)
    (generatorsIn e q) (generatorsOut f T) (push_dense_in e q) (push_dense_out f T hD)
    (push_pair e f q T hT) (moduleTmul (hilb e) (standard (Coefficient)) (tensorPushRep q) x c)
    (moduleTmul (hilb e) (standard (Coefficient)) (tensorPushRep q) y d)
  change _ = _
  refine h.trans ?_
  refine (moduleTmul_inner (hilb e) (standard (Coefficient)) (tensorPushRep q) x y c d).trans ?_
  rw [tensorPushRep_coeff]
  rfl

include hD hT in
theorem exteriorPushMap_right (x : (hilb e).V) (c d : Coefficient) :
    exteriorPushMap e f q T hT hD x (c*d) = (hilb f).right d (exteriorPushMap e f q T hT hD x c) := by
  have h := HilbertModule.equivalenceOfSpanningFamily_right (pushInterior e q) (hilb f)
    (generatorsIn e q) (generatorsOut f T) (push_dense_in e q) (push_dense_out f T hD)
    (push_pair e f q T hT) (moduleTmul (hilb e) (standard (Coefficient)) (tensorPushRep q) x c) d
  change exteriorPushEquiv e f q T hT hD
    (moduleTmul (hilb e) (standard (Coefficient)) (tensorPushRep q) x (c*d)) = _
  refine (congrArg (exteriorPushEquiv e f q T hT hD) ?_).trans h
  let P := tensorPreHilbert (hilb e) (standard (Coefficient)) (tensorPushRep q)
  exact (P.right_embed d (TensorProduct.tmul ℂ x c)).symm

include hD hT in
theorem exteriorPushMap_dense : Dense (Submodule.span ℂ (Set.range fun p : (hilb e).V × Coefficient =>
    exteriorPushMap e f q T hT hD p.1 p.2) : Set (hilb f).V) := by
  apply (push_dense_out f T hD).mono (Submodule.span_mono _)
  rintro _ ⟨⟨⟨x,n⟩,⟨c,m⟩⟩,rfl⟩
  exact ⟨(tmul e x n,minimalElementary c m),exteriorPushMap_pure e f q T hT hD x n c m⟩

end Bost.KK.External.TensorModel
