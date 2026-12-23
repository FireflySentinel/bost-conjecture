module

public import Bost.LieQuotient.Defs
public import Bost.LieQuotient.Radical
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Filter Topology LieAlgebra

namespace Bost.LieQuotient

universe u

variable {L : Type u} [Group L] [TopologicalSpace L] (D : LieData L)

abbrev semisimplePart : Type := D.𝔩 ⧸ radical ℝ D.𝔩

abbrev radicalProj : D.𝔩 →ₗ⁅ℝ⁆ semisimplePart D := radicalQuotientMap ℝ D.𝔩

theorem Ad_mem_radical (g : L) {x : D.𝔩} (hx : x ∈ radical ℝ D.𝔩) :
    D.Ad g x ∈ radical ℝ D.𝔩 :=
  map_mem_radical ℝ D.𝔩 (D.Ad g) (D.Ad_lie g) hx

def inducedEnd (g : L) : Module.End ℝ (semisimplePart D) :=
  Submodule.mapQ (radical ℝ D.𝔩).toSubmodule (radical ℝ D.𝔩).toSubmodule
    (D.Ad g : D.𝔩 →ₗ[ℝ] D.𝔩) (fun _ hx => Ad_mem_radical D g hx)

theorem inducedEnd_proj (g : L) (x : D.𝔩) :
    inducedEnd D g (radicalProj D x) = radicalProj D (D.Ad g x) := rfl

theorem proj_surjective : Function.Surjective (radicalProj D) :=
  radicalQuotientMap_surjective ℝ D.𝔩

theorem inducedEnd_ext {f₁ f₂ : Module.End ℝ (semisimplePart D)}
    (h : ∀ x, f₁ (radicalProj D x) = f₂ (radicalProj D x)) : f₁ = f₂ := by
  ext y
  obtain ⟨x, rfl⟩ := proj_surjective D y
  exact h x

def inducedHom : L →* Module.End ℝ (semisimplePart D) where
  toFun := inducedEnd D
  map_one' := inducedEnd_ext D fun x => by
    rw [inducedEnd_proj, map_one]
    rfl
  map_mul' g h := inducedEnd_ext D fun x => by
    rw [inducedEnd_proj, map_mul, Module.End.mul_apply, inducedEnd_proj, inducedEnd_proj]
    rfl

theorem inducedEnd_lie (g : L) (x y : semisimplePart D) :
    inducedEnd D g ⁅x, y⁆ = ⁅inducedEnd D g x, inducedEnd D g y⁆ := by
  obtain ⟨x, rfl⟩ := proj_surjective D x
  obtain ⟨y, rfl⟩ := proj_surjective D y
  rw [← LieHom.map_lie, inducedEnd_proj, inducedEnd_proj, inducedEnd_proj, D.Ad_lie,
    LieHom.map_lie]

variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (semisimplePart D))

def rhoL : L →* GL (Fin n) ℝ :=
  (Units.map ((LinearMap.toMatrixAlgEquiv b : Module.End ℝ (semisimplePart D) ≃ₐ[ℝ]
    Matrix (Fin n) (Fin n) ℝ) : Module.End ℝ (semisimplePart D) →* Matrix (Fin n) (Fin n) ℝ)).comp
    (inducedHom D).toHomUnits

theorem rhoL_val (g : L) :
    ((rhoL D b g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      LinearMap.toMatrix b b (inducedEnd D g) := by
  ext i j
  simp [rhoL, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, inducedHom]

theorem toLin_rhoL (g : L) :
    Matrix.toLin b b ((rhoL D b g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = inducedEnd D g := by
  rw [rhoL_val, Matrix.toLin_toMatrix]

theorem rhoL_mem_autGL (g : L) : rhoL D b g ∈ autGL b := by
  intro x y
  rw [toLin_rhoL]
  exact inducedEnd_lie D g x y

noncomputable def basisLift (j : Fin n) : D.𝔩 := (proj_surjective D (b j)).choose

theorem proj_basisLift (j : Fin n) : radicalProj D (basisLift D b j) = b j :=
  (proj_surjective D (b j)).choose_spec

def coordProj (i : Fin n) : D.𝔩 →ₗ[ℝ] ℝ :=
  (b.coord i).comp (radicalProj D : D.𝔩 →ₗ[ℝ] semisimplePart D)

theorem continuous_coordProj (i : Fin n) : Continuous (coordProj D b i) :=
  LinearMap.continuous_of_finiteDimensional _

theorem rhoL_apply (g : L) (i j : Fin n) :
    ((rhoL D b g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      coordProj D b i (D.Ad g (basisLift D b j)) := by
  rw [rhoL_val, LinearMap.toMatrix_apply, ← proj_basisLift D b j, inducedEnd_proj]
  rfl

theorem continuous_rhoL_val : Continuous fun g : L =>
    ((rhoL D b g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp_rw [rhoL_apply]
  exact (continuous_coordProj D b i).comp (D.continuous_Ad _)

theorem continuous_rhoL [IsTopologicalGroup L] : Continuous (rhoL D b) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_rhoL_val D b, ?_⟩
  have h : (fun g : L => (((rhoL D b g)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) =
      (fun g : L => ((rhoL D b g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) ∘ fun g => g⁻¹ := by
    funext g
    simp [map_inv]
  rw [h]
  exact (continuous_rhoL_val D b).comp continuous_inv

theorem proj_ad_pow (X y : D.𝔩) (k : ℕ) :
    radicalProj D (((ad ℝ D.𝔩 X) ^ k) y) =
      ((ad ℝ (semisimplePart D) (radicalProj D X)) ^ k) (radicalProj D y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ad_apply, LieHom.map_lie, ih, pow_succ',
      Module.End.mul_apply, ad_apply]

theorem rhoL_exp (X : D.𝔩) :
    ((rhoL D b (D.exp X) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (LinearMap.toMatrix b b (ad ℝ (semisimplePart D) (radicalProj D X))) := by
  have hM : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) •
      (LinearMap.toMatrix b b (ad ℝ (semisimplePart D) (radicalProj D X))) ^ k)
      (NormedSpace.exp (LinearMap.toMatrix b b (ad ℝ (semisimplePart D) (radicalProj D X)))) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _
  ext i j
  have h1 := (hM.map (Matrix.entryLinearMap ℝ ℝ i j : Matrix (Fin n) (Fin n) ℝ →+ ℝ)
    (Continuous.matrix_elem continuous_id i j))
  have h2 := (D.hasSum_Ad_exp X (basisLift D b j)).map (coordProj D b i : D.𝔩 →+ ℝ)
    (continuous_coordProj D b i)
  rw [rhoL_apply]
  refine h2.unique ?_
  convert h1 using 1
  · funext k
    show coordProj D b i (((k.factorial : ℝ)⁻¹) • (((ad ℝ D.𝔩 X) ^ k) (basisLift D b j))) =
      (((k.factorial : ℝ)⁻¹) •
        (LinearMap.toMatrix b b (ad ℝ (semisimplePart D) (radicalProj D X))) ^ k) i j
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [coordProj, LinearMap.comp_apply]
    change b.coord i (radicalProj D (((ad ℝ D.𝔩 X) ^ k) (basisLift D b j))) = _
    rw [proj_ad_pow, proj_basisLift, LinearMap.toMatrix_pow, LinearMap.toMatrix_apply]
    rfl
  · rfl

end Bost.LieQuotient
