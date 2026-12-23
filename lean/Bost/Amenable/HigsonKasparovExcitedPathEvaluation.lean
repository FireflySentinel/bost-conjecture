module

public import Bost.Amenable.HigsonKasparovExcitedPathObject
public import Bost.Amenable.Asymptotic.FiberRestriction
public import Bost.Amenable.Asymptotic.EtaModule

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Bost.Criterion.Universal
open Deformation (Time zeroFilter)

universe u v

local instance linearEvaluationCompacts {G : Type v} [Group G] [TopologicalSpace G] {C : Obj.{u} ℂ G}
    (E : HilbertObj C) : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem continuous_fiberOperator_of_continuous_map {G : Type v} [Group G] [TopologicalSpace G]
    {C : Obj.{u} ℂ G} {P : HilbertObj.{u,v} C.path} {E : HilbertObj.{u,v} C}
    (fib : ∀ l : I, ModuleFiber.{u,v} P l E)
    (hmap : ∀ x : P.module.hilbert.V, Continuous fun l => (fib l).map x)
    (T : P.module.hilbert.adjointable) (hT : T.val ∈ P.module.hilbert.compactOperators) :
    Continuous fun l : I => ((fib l).operatorHom T).val := by
  let M := P.module.hilbert
  let N := E.module.hilbert
  let A : Submodule ℂ M.adjointable :=
    { carrier := {R | Continuous fun l : I => ((fib l).operatorHom R).val}
      add_mem' := fun {a b} ha hb => (ha.add hb).congr fun l =>
        (congrArg Subtype.val (map_add (fib l).operatorHom a b)).symm
      zero_mem' := continuous_const.congr fun l =>
        (congrArg Subtype.val (map_zero (fib l).operatorHom)).symm
      smul_mem' := fun c a ha => (ha.const_smul c).congr fun l =>
        (congrArg Subtype.val (map_smul (fib l).operatorHom c a)).symm }
  have hA : IsClosed (A : Set M.adjointable) := by
    refine isClosed_of_closure_subset fun R hR => ?_
    refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨Q, hQ, hd⟩ := Metric.mem_closure_iff.mp hR ε hε
    refine ⟨fun l => ((fib l).operatorHom Q).val, hQ, fun l => hεU ?_⟩
    refine lt_of_le_of_lt ?_ hd
    rw [dist_eq_norm, dist_eq_norm]
    have h := (fib l).isFiberMap.norm_operator_le (R - Q)
    have e : (fib l).operatorHom (R - Q) = (fib l).operatorHom R - (fib l).operatorHom Q :=
      map_sub (fib l).operatorHom R Q
    change ‖(fib l).operatorHom (R - Q)‖ ≤ ‖R - Q‖ at h
    rw [e] at h
    exact h
  have hgen (x y : M.V) : M.adjointableRankOne x y ∈ A := by
    let xx (l : I) : N.V := (fib l).map x
    let yy (l : I) : N.V := (fib l).map y
    have hxx : Continuous xx := hmap x
    have hyy : Continuous yy := hmap y
    have hθ (l : I) : (fib l).operatorHom (M.adjointableRankOne x y) =
        N.adjointableRankOne (xx l) (yy l) := by
      refine (fib l).operatorHom_eq fun z => ?_
      change N.right (N.inner (yy l) ((fib l).map z)) (xx l) =
        (fib l).map (M.right (M.inner y z) x)
      rw [(fib l).right]
      exact congrArg (fun b => N.right b (xx l)) ((fib l).inner y z)
    have hcont : Continuous fun l : I => N.rankOne (xx l) (yy l) := by
      refine continuous_iff_continuousAt.mpr fun m => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h₁ := ((tendsto_iff_norm_sub_tendsto_zero.mp (hxx.tendsto m)).mul
        (hyy.norm.tendsto m))
      have h₂ := (tendsto_iff_norm_sub_tendsto_zero.mp (hyy.tendsto m)).const_mul ‖xx m‖
      have h₃ := h₁.add h₂
      rw [zero_mul, mul_zero, add_zero] at h₃
      refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) h₃
      have hb (a b : N.V) : ‖N.rankOne a b‖ ≤ ‖a‖ * ‖b‖ :=
        LinearMap.mkContinuous_norm_le _ (by positivity) _
      have e : N.rankOne (xx l) (yy l) - N.rankOne (xx m) (yy m) =
          N.rankOne (xx l - xx m) (yy l) + N.rankOne (xx m) (yy l - yy m) := by
        refine ContinuousLinearMap.ext fun w => ?_
        change N.right (N.inner (yy l) w) (xx l) - N.right (N.inner (yy m) w) (xx m) =
          N.right (N.inner (yy l) w) (xx l - xx m) + N.right (N.inner (yy l - yy m) w) (xx m)
        have hsub : N.inner (yy l - yy m) w = N.inner (yy l) w - N.inner (yy m) w := by
          rw [← N.inner_star w (yy l - yy m), ← N.inner_star w (yy l), ← N.inner_star w (yy m), ← star_sub]
          exact congrArg star (map_sub (N.innerLinear w) (yy l) (yy m))
        rw [hsub, map_sub, map_sub, _root_.sub_apply]
        abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))
    exact hcont.congr fun l => (congrArg Subtype.val (hθ l)).symm
  refine closure_minimal (s := (Submodule.span ℂ
    (range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2) : Set M.adjointable))
    (Submodule.span_le.mpr ?_) hA ((M.mem_closure_adjointableRankOne T).mpr hT)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact hgen x y

def fiberEvaluationHom {G : Type v} [Group G] [TopologicalSpace G]
    {C : Obj.{u} ℂ G} {P : HilbertObj.{u,v} C.path} {E : HilbertObj.{u,v} C}
    (fib : ∀ l : I, ModuleFiber.{u,v} P l E)
    (hc : ∀ k : P.compacts.alg.carrier, Continuous fun l : I => (fib l).compactsHom k) :
    P.compacts.alg.carrier →⋆ₙₐ[ℂ] C(I, E.compacts.alg.carrier) where
  toFun k := ⟨fun l => (fib l).compactsHom k, hc k⟩
  map_smul' c k := ContinuousMap.ext fun l => map_smul (fib l).compactsHom c k
  map_zero' := ContinuousMap.ext fun l => map_zero (fib l).compactsHom
  map_add' a b := ContinuousMap.ext fun l => map_add (fib l).compactsHom a b
  map_mul' a b := ContinuousMap.ext fun l => map_mul (fib l).compactsHom a b
  map_star' a := ContinuousMap.ext fun l => map_star (fib l).compactsHom a

theorem continuous_linearPath_compactsHom {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle)
    (k : (linearPathObj.{u,v} A hlinear hcocycle).compacts.alg.carrier) :
    Continuous fun l : I => (linearPathFiber.{u,v} A hlinear hcocycle l).compactsHom k :=
  ((continuous_fiberOperator_of_continuous_map
    (fun l => linearPathFiber.{u,v} A hlinear hcocycle l)
    (fun x => (show C(I, C₀(DiracBase.{u}, Fock H)) from x).continuous)
    (show compact (linearPathObj.{u,v} A hlinear hcocycle).module from k).val
    (show compact (linearPathObj.{u,v} A hlinear hcocycle).module from k).property).subtype_mk
    _).subtype_mk _

def linearPathEvaluation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) :
    (linearPathObj.{u,v} A hlinear hcocycle).compacts.alg.carrier →⋆ₙₐ[ℂ]
      C(I, (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.carrier) :=
  fiberEvaluationHom (fun l => linearPathFiber.{u,v} A hlinear hcocycle l)
    (continuous_linearPath_compactsHom A hlinear hcocycle)

end Bost.Amenable.HigsonKasparov
