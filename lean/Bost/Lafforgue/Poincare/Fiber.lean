module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

@[expose] public section

open scoped InnerProductSpace

namespace Bost.Lafforgue

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev Alt (k : ℕ) : Type := V [⋀^Fin k]→L[ℝ] ℂ

noncomputable def altCoords (k : ℕ) :
    Alt V k →ₗ[ℂ] EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V)) where
  toFun ω := WithLp.toLp 2 fun s =>
    ((Real.sqrt (k.factorial : ℝ) : ℂ))⁻¹ * ω (fun i => stdOrthonormalBasis ℝ V (s i))
  map_add' ω η := by
    ext s
    simp [mul_add]
  map_smul' c ω := by
    ext s
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      PiLp.smul_apply]
    ring

theorem altCoords_injective (k : ℕ) : Function.Injective (altCoords V k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  have hc : ((Real.sqrt (k.factorial : ℝ) : ℂ))⁻¹ ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (k.factorial : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos k)
    exact inv_ne_zero (by exact_mod_cast this.ne')
  have h0 : ∀ s : Fin k → Fin (Module.finrank ℝ V),
      ω (fun i => stdOrthonormalBasis ℝ V (s i)) = 0 := by
    intro s
    have h := congrArg
      (fun f : EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V)) => WithLp.ofLp f s) hω
    simp only [altCoords, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_zero, Pi.zero_apply] at h
    exact (mul_eq_zero.1 h).resolve_left hc
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine (stdOrthonormalBasis ℝ V).toBasis.ext_alternating fun v _ => ?_
  simpa using h0 v

noncomputable def Fib (k : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V))) :=
  LinearMap.range (altCoords V k)

noncomputable def toFib (k : ℕ) : Alt V k ≃ₗ[ℂ] Fib V k :=
  LinearEquiv.ofInjective _ (altCoords_injective V k)

abbrev Lam : Type := PiLp 2 fun k : Fin (Module.finrank ℝ V + 1) => Fib V k

noncomputable def Lam.bil (a b : Lam V) : ℂ :=
  ∑ k : Fin (Module.finrank ℝ V + 1), ∑ s : Fin (k : ℕ) → Fin (Module.finrank ℝ V),
    WithLp.ofLp ((WithLp.ofLp a k : Fib V k) :
        EuclideanSpace ℂ (Fin (k : ℕ) → Fin (Module.finrank ℝ V))) s *
      WithLp.ofLp ((WithLp.ofLp b k : Fib V k) :
        EuclideanSpace ℂ (Fin (k : ℕ) → Fin (Module.finrank ℝ V))) s

variable {V}

noncomputable def extMul (v : V) {k : ℕ} (ω : Alt V k) : Alt V (k + 1) :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ v).smulRight ω)

noncomputable def intMul (v : V) {k : ℕ} (ω : Alt V (k + 1)) : Alt V k :=
  ω.curryLeft v

noncomputable def wedge1 (α : V →L[ℝ] ℝ) {k : ℕ} (ω : Alt V k) : Alt V (k + 1) :=
  ContinuousAlternatingMap.alternatizeUncurryFin (α.smulRight ω)

end Bost.Lafforgue
