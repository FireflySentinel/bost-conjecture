module

public import Bost.An.Channel.Prediction

@[expose] public section

open scoped ContDiff
noncomputable section
namespace Bost.An.Ch
variable {H : Type} [Group H] {r m : ℕ} {L : WordLen H} {r' N B : ℝ}

structure Rel (J : H →₀ ℝ) (B : ℝ) (F : (H →₀ ℝ) → ℝ) : Prop where
  sm : Sm F
  pos : ∀ P, 0 < F P
  bound : ∀ P, |Dd J F P| ≤ B * F P

namespace Rel
variable {J : H →₀ ℝ} {F G : (H →₀ ℝ) → ℝ}

omit [Group H] in
theorem sum {I : Type} [Fintype I] {f : I → (H →₀ ℝ) → ℝ} (i₀ : I)
    (h : ∀ i, Rel J B (f i)) : Rel J B (fun P => ∑ i, f i P) := by
  have hs := fun i (_ : i ∈ Finset.univ) => (h i).sm
  refine ⟨Sm.sum hs,fun P => Finset.sum_pos (fun i _ => (h i).pos P)
    ⟨i₀,Finset.mem_univ _⟩,fun P => ?_⟩
  rw [Dd_sum hs,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (h i).bound P)

omit [Group H] in
theorem inv (h : Rel J B F) : Rel J B (fun P => (F P)⁻¹) := by
  have he := fun P => (h.pos P).ne'
  refine ⟨h.sm.inv he,fun P => inv_pos.mpr (h.pos P),fun P => ?_⟩
  have hp := h.pos P
  rw [Dd_inv h.sm he,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < (F P)⁻¹ * (F P)⁻¹)]
  refine (mul_le_mul_of_nonneg_right (h.bound P) (by positivity)).trans (le_of_eq ?_)
  field_simp

omit [Group H] in
theorem mul (h : Rel J B F) (g : Rel J B G) : Rel J (2*B) (fun P => F P * G P) := by
  refine ⟨h.sm.mul g.sm,fun P => mul_pos (h.pos P) (g.pos P),fun P => ?_⟩
  rw [Dd_mul h.sm g.sm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (g.pos _),abs_of_pos (h.pos _)]
  exact (add_le_add (mul_le_mul_of_nonneg_right (h.bound P) (g.pos P).le)
    (mul_le_mul_of_nonneg_left (g.bound P) (h.pos P).le)).trans (le_of_eq (by ring))
end Rel

namespace Tests
variable (T : Tests L r r')

theorem exp_rel (hr : 1 ≤ r) (hN : 0 ≤ N) (w : Word L r m) (j : Bool × T.I) (g h : H) :
    Rel (jump g h) (N * ((L.len (g⁻¹*h):ℝ)/r)) (T.expTerm N w j) := by
  let a := Sample.sign j.1*N
  let ψ := fun x => Real.exp (a * (x - T.obs w j.2))
  have hψ : ContDiff ℝ ∞ ψ := by unfold ψ; fun_prop
  have he : deriv ψ = fun x => a * ψ x := by
    simpa [ψ,iteratedDeriv_one] using iteratedDeriv_expW a (T.obs w j.2) 1
  have hs := Sm_score (L := L) (r := r) (T.y j.2)
  refine ⟨Sm.comp (φ := ψ) hψ hs,fun _ => Real.exp_pos _,fun P => ?_⟩
  change |Dd _ (fun x => ψ (score L r x (T.y j.2))) P| ≤ _ * ψ (score L r P (T.y j.2))
  rw [Dd_comp hψ hs,he,Dd_score,abs_mul,abs_mul,abs_of_pos (by exact Real.exp_pos _ : 0 < ψ _),
    show |a| = N by rw [show a = Sample.sign j.1*N from rfl,abs_mul,Sample.sign_abs,one_mul,
      abs_of_nonneg hN],mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_dscore_le (by exact_mod_cast hr : (0:ℝ) < r) _ _ _) hN)
    (Real.exp_pos _).le

theorem prob_rel (hr : 1 ≤ r) (hN : 0 ≤ N) (w : Word L r m) (g h : H) :
    Rel (jump g h) (2*(N * ((L.len (g⁻¹*h):ℝ)/r))) (T.prob N w) := by
  have ha (q : Word L r m) := (Rel.sum (true,T.idx 1) (fun j => T.exp_rel hr hN q j g h)).inv
  exact (ha w).mul (Rel.sum w ha).inv

theorem prob_sm (hr : 1 ≤ r) (hN : 0 ≤ N) (w : Word L r m) : Sm (T.prob N w) :=
  (T.prob_rel hr hN w 1 1).sm

end Tests
end Bost.An.Ch
