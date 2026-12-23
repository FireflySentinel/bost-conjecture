module

public import Bost.Amenable.Asymptotic.Composition
public import Bost.Amenable.Asymptotic.FiberRestriction
public import Bost.Amenable.Asymptotic.DenseExtension
public import Bost.Amenable.Asymptotic.ConstantPath

@[expose] public section

noncomputable section
open Filter Topology
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

local notation "T" => Set.Ici (1 : ℝ)

variable {G : Type v} [Group G] [TopologicalSpace G] {A A' B : Obj.{u} ℂ G}

theorem exists_composite_fiber
    (sβ : AsymptoticMorphism A'.alg.action A.alg.action) (d : ℕ → A'.alg.carrier) (r : T → T)
    (P : HilbertObj B.path) (Ψ : AsymptoticMorphism A.alg.action P.compacts.alg.action)
    (X : AsymptoticMorphism A'.alg.action P.compacts.alg.action)
    (hX : ∀ z : StarExpr, Tendsto (fun t =>
      X.map t (z.eval d) - Ψ.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0))
    (E : HilbertObj B) (s : I) (F : ModuleFiber P s E)
    (φ : AsymptoticMorphism A.alg.action E.compacts.alg.action)
    (hF : ∀ (t : T) (a : A.alg.carrier) (x : P.module.hilbert.V),
      (show compact E.module from φ.map t a).val.val (F.map x) =
        F.map ((show compact P.module from Ψ.map t a).val.val x)) :
    ∃ X₀ : AsymptoticMorphism A'.alg.action E.compacts.alg.action,
      (∀ z : StarExpr, Tendsto (fun t =>
        X₀.map t (z.eval d) - φ.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) ∧
      ∀ (t : T) (a : A'.alg.carrier) (x : P.module.hilbert.V),
        (show compact E.module from X₀.map t a).val.val (F.map x) =
          F.map ((show compact P.module from X.map t a).val.val x) := by
  have hmor (t : T) (a : A.alg.carrier) : F.compactsHom (Ψ.map t a) = φ.map t a :=
    Subtype.ext (F.operatorHom_eq fun x => hF t a x)
  refine ⟨compGAlgebra P.compacts.alg E.compacts.alg X F.compactsHom F.compactsHom_equivariant,
    fun z => ?_, fun t a x => ?_⟩
  · have hc : Continuous F.compactsHom := AddMonoidHomClass.continuous_of_bound
      F.compactsHom 1 fun y => (F.norm_compactsHom_le y).trans_eq (one_mul _).symm
    have h := (hc.tendsto 0).comp (hX z)
    rw [map_zero] at h
    refine h.congr fun t => ?_
    rw [Function.comp_apply, map_sub, hmor]
    rfl
  · exact F.operatorHom_apply (show compact P.module from X.map t a).val x

end Bost.Asymptotic
