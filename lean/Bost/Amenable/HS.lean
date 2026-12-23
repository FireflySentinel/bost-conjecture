module

public import Bost.Amenable.HermiteLadder
public import Bost.Amenable.Spinor
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Bost.Amenable

variable {d m : ℕ}

abbrev L2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Eu d))

abbrev HS (d m : ℕ) := PiLp 2 (fun _ : Finset (Fin m) => L2 d)

def tens (f : L2 d) (v : Fock m) : HS d m := WithLp.toLp 2 (fun K => v K • f)

@[simp] theorem tens_apply (f : L2 d) (v : Fock m) (K : Finset (Fin m)) : tens f v K = v K • f := rfl

theorem inner_tens (f g : L2 d) (v u : Fock m) : ⟪tens f v, tens g u⟫_ℂ = ⟪f, g⟫_ℂ * ⟪v, u⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [tens_apply, tens_apply, inner_smul_left, inner_smul_right]
  simp only [RCLike.inner_apply]
  ring

theorem tens_add_left (f g : L2 d) (v : Fock m) : tens (f + g) v = tens f v + tens g v := by
  ext K : 1; simp [smul_add]

theorem tens_add_right (f : L2 d) (v u : Fock m) : tens f (v + u) = tens f v + tens f u := by
  ext K : 1; simp [add_smul]

theorem tens_smul_left (c : ℂ) (f : L2 d) (v : Fock m) : tens (c • f) v = c • tens f v := by
  ext K : 1; simp [smul_comm c]

theorem tens_smul_right (c : ℂ) (f : L2 d) (v : Fock m) : tens f (c • v) = c • tens f v := by
  ext K : 1; simp [smul_smul]

theorem tens_zero_left (v : Fock m) : tens (0 : L2 d) v = 0 := by
  ext K : 1; simp

theorem tens_zero_right (f : L2 d) : tens f (0 : Fock m) = 0 := by
  ext K : 1; simp

theorem tens_sum_right {ι : Type*} (s : Finset ι) (f : L2 d) (v : ι → Fock m) :
    tens f (∑ i ∈ s, v i) = ∑ i ∈ s, tens f (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tens_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tens_add_right, ih]

def hsv (α : Fin d → ℕ) (K : Finset (Fin m)) : HS d m := tens (hermDLp α) (eK K)

theorem inner_hsv (α β : Fin d → ℕ) (K L : Finset (Fin m)) :
    ⟪(hsv α K : HS d m), hsv β L⟫_ℂ = if α = β ∧ K = L then 1 else 0 := by
  rw [hsv, hsv, inner_tens, inner_eK]
  have h := orthonormal_iff_ite.1 (hermBasis d).orthonormal α β
  rw [coe_hermBasis] at h
  rw [h]
  by_cases h1 : α = β <;> by_cases h2 : K = L <;> simp [h1, h2]

theorem orthonormal_hsv :
    Orthonormal ℂ (fun p : (Fin d → ℕ) × Finset (Fin m) => (hsv p.1 p.2 : HS d m)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨α, K⟩ ⟨β, L⟩
  rw [inner_hsv]
  simp [Prod.ext_iff]

theorem inner_hsv_left (α : Fin d → ℕ) (K : Finset (Fin m)) (ξ : HS d m) :
    ⟪hsv α K, ξ⟫_ℂ = ⟪hermDLp α, ξ K⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single K]
  · simp [hsv, eK]
  · intro L _ hL
    simp [hsv, eK, hL]
  · simp

def hsBasis (d m : ℕ) : HilbertBasis ((Fin d → ℕ) × Finset (Fin m)) ℂ (HS d m) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hsv (by
    rw [Submodule.eq_bot_iff]
    intro ξ hξ
    rw [Submodule.mem_orthogonal'] at hξ
    have h0 : ∀ α K, ⟪(hsv α K : HS d m), ξ⟫_ℂ = 0 := fun α K =>
      inner_eq_zero_symm.1 (hξ _ (Submodule.subset_span ⟨(α, K), rfl⟩))
    ext K : 1
    have hK : ∀ α, (hermBasis d).repr (ξ K) α = 0 := fun α => by
      rw [HilbertBasis.repr_apply_apply, coe_hermBasis, ← inner_hsv_left, h0]
    have h1 : (hermBasis d).repr (ξ K) = 0 := by
      ext α
      simpa using hK α
    rw [LinearIsometryEquiv.map_eq_zero_iff] at h1
    simp [h1])

@[simp] theorem hsBasis_apply (p : (Fin d → ℕ) × Finset (Fin m)) : hsBasis d m p = hsv p.1 p.2 := by
  simp [hsBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

def liftSL (T : L2 d →L[ℂ] L2 d) : HS d m →ₗ[ℂ] HS d m where
  toFun ξ := WithLp.toLp 2 (fun K => T (ξ K))
  map_add' ξ η := by ext K : 1; simp
  map_smul' c ξ := by ext K : 1; simp

def liftS (T : L2 d →L[ℂ] L2 d) : HS d m →L[ℂ] HS d m :=
  (liftSL T).mkContinuous ‖T‖ fun ξ => by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, mul_pow,
      PiLp.norm_sq_eq_of_L2 _ ξ, Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ => ?_
    change ‖T (ξ K)‖ ^ 2 ≤ _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

@[simp] theorem liftS_apply (T : L2 d →L[ℂ] L2 d) (ξ : HS d m) (K : Finset (Fin m)) :
    liftS T ξ K = T (ξ K) := rfl

theorem liftS_tens (T : L2 d →L[ℂ] L2 d) (f : L2 d) (v : Fock m) :
    liftS T (tens f v) = tens (T f) v := by
  ext K : 1; simp

theorem liftS_comp (S T : L2 d →L[ℂ] L2 d) : (liftS (S.comp T) : HS d m →L[ℂ] HS d m) =
    (liftS S).comp (liftS T) := by
  ext ξ K : 2; simp

theorem liftS_add (S T : L2 d →L[ℂ] L2 d) : (liftS (S + T) : HS d m →L[ℂ] HS d m) =
    liftS S + liftS T := by
  ext ξ K : 2; simp

theorem liftS_smul (c : ℂ) (T : L2 d →L[ℂ] L2 d) : (liftS (c • T) : HS d m →L[ℂ] HS d m) =
    c • liftS T := by
  ext ξ K : 2; simp

theorem liftS_id : (liftS (ContinuousLinearMap.id ℂ (L2 d)) : HS d m →L[ℂ] HS d m) = 1 := by
  ext ξ K : 2; simp

theorem norm_liftS_le (T : L2 d →L[ℂ] L2 d) : ‖(liftS T : HS d m →L[ℂ] HS d m)‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

def ematL (K L : Finset (Fin m)) : HS d m →ₗ[ℂ] HS d m where
  toFun ξ := PiLp.single (β := fun _ : Finset (Fin m) => L2 d) 2 K (ξ L)
  map_add' ξ η := by ext J : 1; by_cases h : J = K <;> simp [h]
  map_smul' c ξ := by ext J : 1; by_cases h : J = K <;> simp [h]

def emat (K L : Finset (Fin m)) : HS d m →L[ℂ] HS d m :=
  (ematL K L).mkContinuous 1 fun ξ => by
    rw [one_mul]
    change ‖PiLp.single (β := fun _ : Finset (Fin m) => L2 d) 2 K (ξ L)‖ ≤ ‖ξ‖
    rw [PiLp.norm_single]
    exact PiLp.norm_apply_le ξ L

@[simp] theorem emat_apply (K L : Finset (Fin m)) (ξ : HS d m) :
    emat K L ξ = PiLp.single (β := fun _ : Finset (Fin m) => L2 d) 2 K (ξ L) := rfl

def liftF (A : Module.End ℂ (Fock m)) : HS d m →L[ℂ] HS d m :=
  ∑ K, ∑ L, ⟪eK K, A (eK L)⟫_ℂ • emat K L

theorem liftF_apply (A : Module.End ℂ (Fock m)) (ξ : HS d m) (K : Finset (Fin m)) :
    liftF A ξ K = ∑ L, ⟪eK K, A (eK L)⟫_ℂ • ξ L := by
  simp only [liftF, sum_apply, smul_apply, emat_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single K]
  · simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp
  · intro J _ hJ
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
    refine Finset.sum_eq_zero fun L _ => ?_
    simp [Ne.symm hJ]
  · simp

theorem fock_coord (v : Fock m) (K : Finset (Fin m)) : v K = ⟪eK K, v⟫_ℂ := by
  simp [eK, EuclideanSpace.inner_single_left]

theorem fock_eq_sum (v : Fock m) : v = ∑ L, v L • eK L := by
  ext K
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, eK]
  rw [Finset.sum_eq_single K]
  · simp
  · intro L _ hL; simp [Ne.symm hL]
  · simp

theorem liftF_tens (A : Module.End ℂ (Fock m)) (f : L2 d) (v : Fock m) :
    liftF A (tens f v) = tens f (A v) := by
  ext K : 1
  rw [liftF_apply, tens_apply, fock_coord (A v) K]
  conv_rhs => rw [fock_eq_sum v]
  rw [map_sum, inner_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [tens_apply, map_smul, inner_smul_right, smul_smul, mul_comm]

theorem hs_ext_tens {S T : HS d m →L[ℂ] HS d m}
    (h : ∀ α K, S (hsv α K) = T (hsv α K)) : S = T := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (hsBasis d m).dense_span) ?_
  rintro _ ⟨⟨α, K⟩, rfl⟩
  rw [hsBasis_apply]
  exact h α K

theorem liftF_comm_liftS (A : Module.End ℂ (Fock m)) (T : L2 d →L[ℂ] L2 d) :
    (liftF A).comp (liftS T) = (liftS T).comp (liftF A) := by
  ext ξ K : 2
  simp [liftF_apply]

theorem liftF_mul (A B : Module.End ℂ (Fock m)) :
    (liftF (A * B) : HS d m →L[ℂ] HS d m) = (liftF A).comp (liftF B) := by
  refine hs_ext_tens fun α K => ?_
  simp only [hsv, ContinuousLinearMap.comp_apply, liftF_tens, Module.End.mul_apply]

theorem liftF_add (A B : Module.End ℂ (Fock m)) :
    (liftF (A + B) : HS d m →L[ℂ] HS d m) = liftF A + liftF B := by
  refine hs_ext_tens fun α K => ?_
  simp only [hsv, add_apply, liftF_tens, LinearMap.add_apply, tens_add_right]

theorem liftF_smul (c : ℂ) (A : Module.End ℂ (Fock m)) :
    (liftF (c • A) : HS d m →L[ℂ] HS d m) = c • liftF A := by
  refine hs_ext_tens fun α K => ?_
  simp only [hsv, smul_apply, liftF_tens, LinearMap.smul_apply, tens_smul_right]

theorem liftF_one : (liftF (1 : Module.End ℂ (Fock m)) : HS d m →L[ℂ] HS d m) = 1 := by
  refine hs_ext_tens fun α K => ?_
  simp [hsv, liftF_tens]

end Bost.Amenable
