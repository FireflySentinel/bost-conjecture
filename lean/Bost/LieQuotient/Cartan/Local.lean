module

public import Bost.LieQuotient.Cartan.Whitehead
public import Bost.LieQuotient.Cartan.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

set_option maxSynthPendingDepth 3

namespace Bost.LieQuotient.Cartan

variable {n : ℕ}

theorem rho_expGL_adMat (c : Br n) (hc : IsLieBr c) (y : Vec n) :
    rho (expGL (adMat c y)) c = c := by
  refine rho_expGL_of_infAct_eq_zero c _ (ContinuousLinearMap.ext fun x =>
    ContinuousLinearMap.ext fun z => ?_)
  rw [infAct_apply]
  simp only [adMat, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
  rw [hc.2 y x z]
  simp

theorem exists_nhds_aut (c : Br n) (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0) :
    ∃ U ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) ℝ), ∀ g : GL (Fin n) ℝ,
      (g : Matrix (Fin n) (Fin n) ℝ) ∈ U → rho g c = c →
        ∃ y : Vec n, (g : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (adMat c y) := by
  obtain ⟨D, hD⟩ : ∃ D : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
      D = LinearMap.ker (infActL c : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Br n) := ⟨_, rfl⟩
  have hmemD : ∀ X ∈ D, infAct X c = 0 := by
    intro X hX
    rw [hD] at hX
    exact LinearMap.mem_ker.mp hX
  obtain ⟨M, hM⟩ := Submodule.exists_isCompl D
  have hkM : HasFDerivAt (fun m : M => act (NormedSpace.exp (m : Matrix (Fin n) (Fin n) ℝ))
      (NormedSpace.exp (-(m : Matrix (Fin n) (Fin n) ℝ))) c) ((infActL c).comp M.subtypeL) 0 := by
    have h' : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ =>
        act (NormedSpace.exp X) (NormedSpace.exp (-X)) c) (infActL c) (M.subtypeL 0) := by
      rw [map_zero]; exact (hasStrictFDerivAt_act_exp c).hasFDerivAt
    exact HasFDerivAt.comp (0 : M) h' M.subtypeL.hasFDerivAt
  have hinj : LinearMap.ker
      (((infActL c).comp M.subtypeL : M →L[ℝ] Br n) : M →ₗ[ℝ] Br n) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    have h1 : (m : Matrix (Fin n) (Fin n) ℝ) ∈ D := by
      rw [hD]
      exact LinearMap.mem_ker.mpr hm
    exact Submodule.coe_eq_zero.mp (Submodule.disjoint_def.mp hM.disjoint _ h1 m.2)
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith _ hinj
  have hne : ∀ᶠ (z : M) in 𝓝[≠] (0 : M), act (NormedSpace.exp (z : Matrix (Fin n) (Fin n) ℝ))
      (NormedSpace.exp (-(z : Matrix (Fin n) (Fin n) ℝ))) c ≠ c :=
    HasFDerivAt.eventually_ne hkM ⟨C, hC⟩
  have hV : ∀ᶠ (p : M × D) in 𝓝 (0 : M × D), p.1 ≠ 0 →
      act (NormedSpace.exp (p.1 : Matrix (Fin n) (Fin n) ℝ))
        (NormedSpace.exp (-(p.1 : Matrix (Fin n) (Fin n) ℝ))) c ≠ c :=
    (continuous_fst.tendsto (0 : M × D)).eventually (eventually_nhdsWithin_iff.mp hne)
  have h0 : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → _)
      (1 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] _) 0 := hasStrictFDerivAt_exp_zero
  have ha : HasStrictFDerivAt (fun p : M × D => NormedSpace.exp (p.1 : Matrix (Fin n) (Fin n) ℝ))
      (M.subtypeL.comp (ContinuousLinearMap.fst ℝ M D)) 0 := by
    have h0' : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → _)
        (1 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] _)
        ((M.subtypeL.comp (ContinuousLinearMap.fst ℝ M D)) 0) := by
      rw [map_zero]; exact h0
    exact (h0'.comp (0 : M × D)
      (M.subtypeL.comp (ContinuousLinearMap.fst ℝ M D)).hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun p => rfl)
  have hb : HasStrictFDerivAt (fun p : M × D => NormedSpace.exp (p.2 : Matrix (Fin n) (Fin n) ℝ))
      (D.subtypeL.comp (ContinuousLinearMap.snd ℝ M D)) 0 := by
    have h0' : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → _)
        (1 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] _)
        ((D.subtypeL.comp (ContinuousLinearMap.snd ℝ M D)) 0) := by
      rw [map_zero]; exact h0
    exact (h0'.comp (0 : M × D)
      (D.subtypeL.comp (ContinuousLinearMap.snd ℝ M D)).hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun p => rfl)
  have hΘ : HasStrictFDerivAt (fun p : M × D => NormedSpace.exp (p.1 : Matrix (Fin n) (Fin n) ℝ) *
      NormedSpace.exp (p.2 : Matrix (Fin n) (Fin n) ℝ))
      ((Submodule.prodEquivOfIsCompl M D hM.symm).toContinuousLinearEquiv :
        M × D →L[ℝ] Matrix (Fin n) (Fin n) ℝ) 0 := by
    refine (HasStrictFDerivAt.mul' ha hb).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    show NormedSpace.exp ((0 : M) : Matrix (Fin n) (Fin n) ℝ) * (p.2 : Matrix (Fin n) (Fin n) ℝ) +
        (p.1 : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp ((0 : D) : Matrix (Fin n) (Fin n) ℝ) =
      (p.1 : Matrix (Fin n) (Fin n) ℝ) + (p.2 : Matrix (Fin n) (Fin n) ℝ)
    rw [Submodule.coe_zero, Submodule.coe_zero, NormedSpace.exp_zero, one_mul, mul_one, add_comm]
  have hmap := hΘ.map_nhds_eq_of_equiv
  refine ⟨(fun p : M × D => NormedSpace.exp (p.1 : Matrix (Fin n) (Fin n) ℝ) *
      NormedSpace.exp (p.2 : Matrix (Fin n) (Fin n) ℝ)) ''
      {p | p.1 ≠ 0 → act (NormedSpace.exp (p.1 : Matrix (Fin n) (Fin n) ℝ))
        (NormedSpace.exp (-(p.1 : Matrix (Fin n) (Fin n) ℝ))) c ≠ c}, ?_, ?_⟩
  · have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp (((0 : M × D).1 : M) : Matrix (Fin n) (Fin n) ℝ) *
          NormedSpace.exp (((0 : M × D).2 : D) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Prod.fst_zero, Prod.snd_zero, Submodule.coe_zero, Submodule.coe_zero,
        NormedSpace.exp_zero, mul_one]
    rw [h1]
    exact hmap.ge (image_mem_map hV)
  · rintro g ⟨p, hpV, hpg⟩ hg
    have hpg' : NormedSpace.exp (p.1 : Matrix (Fin n) (Fin n) ℝ) *
        NormedSpace.exp (p.2 : Matrix (Fin n) (Fin n) ℝ) = g := hpg
    have hd : rho (expGL (p.2 : Matrix (Fin n) (Fin n) ℝ)) c = c :=
      rho_expGL_of_infAct_eq_zero c _ (hmemD _ p.2.2)
    have hgeq : g = expGL (p.1 : Matrix (Fin n) (Fin n) ℝ) *
        expGL (p.2 : Matrix (Fin n) (Fin n) ℝ) :=
      Units.ext (by rw [Units.val_mul, coe_expGL, coe_expGL, hpg'])
    have hm : rho (expGL (p.1 : Matrix (Fin n) (Fin n) ℝ)) c = c := by
      have h2 := hg
      rw [hgeq, rho_mul, hd] at h2
      exact h2
    have hp1 : p.1 = 0 := by
      by_contra hne0
      exact hpV hne0 hm
    obtain ⟨y, hy⟩ := exists_adMat_eq c hc hK (p.2 : Matrix (Fin n) (Fin n) ℝ) (hmemD _ p.2.2)
    refine ⟨y, ?_⟩
    rw [← hpg', hp1, hy, Submodule.coe_zero, NormedSpace.exp_zero, one_mul]

end Bost.LieQuotient.Cartan
