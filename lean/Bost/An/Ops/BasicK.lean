import Bost.An.Ops.Basic

/-! # The horizontal forms in the recursion -/
noncomputable section
open Filter
namespace Bost.An
open Gr
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H} (hb : Tame b)

namespace Conn
include hb

theorem translate_theta (v : ℤ → ℝ) (s t : ℝ) :
    C.theta (translate v t) b (s+t) = C.theta v b s := by
  unfold theta
  exact congrArg Neg.neg (congrArg (fun f : ℤ → ℝ => ∑ᶠ i, f i) (funext fun i => C.time v b s i t hb))

theorem translate_z (v : ℤ → ℝ) (l r : ℤ) (t : ℝ) :
    C.z b l r (translate v t) = C.z b l r v := by
  unfold z logZ
  change Real.exp (∫ s in (v l+t)..(v r+t), C.theta (translate v t) b s) = _
  rw [← intervalIntegral.integral_comp_add_right]
  simp only [C.translate_theta hb]

theorem basic_form (l : ℤ) : Basic (C.form b l) := by
  constructor
  · intro v t
    unfold form
    congr 1
    funext i
    rw [endpoint,show translate v t l = v l+t from rfl,C.translate_theta hb,endpoint,
      show C.a (translate v t) b (v l+t) i = C.a v b (v l) i from C.time v b (v l) i t hb]
  filter_upwards [eventually_ge_atTop (insert l hb.toFinset)] with S hs
  exact C.interior_form hb (Finset.insert_subset_iff.mp hs).2 (Finset.insert_subset_iff.mp hs).1

theorem basic_omega (l : ℤ) : Basic (C.omega b l) := by
  apply (C.basic_form hb l).d ((C.gcd_form hb l).of_le (by simp))
  filter_upwards [eventually_ge_atTop (insert l hb.toFinset)] with S hs
  exact C.slide_form hb (Finset.insert_subset_iff.mp hs).2 (Finset.insert_subset_iff.mp hs).1

theorem basic_y (l r : ℤ) : Basic (C.y b l r) := by
  have ha : Basic (fun w => scalar (C.logZ b l r w)) :=
    ⟨fun v t => congrArg scalar (Real.exp_injective (C.translate_z hb v l r t)),
      Eventually.of_forall fun _ _ => interior_scalar _ _⟩
  rw [show C.y b l r = _ from funext (C.y_eq hb l r)]
  refine ((C.basic_form hb r).sub (C.basic_form hb l)).sub
    (ha.d (GCD.scalar ((C.cd_logZ hb l r).of_le (by simp))) ?_)
  filter_upwards [eventually_ge_atTop (insert l (insert r hb.toFinset))] with S hs v t
  obtain ⟨hl,h⟩ := Finset.insert_subset_iff.mp hs
  obtain ⟨hr,hb'⟩ := Finset.insert_subset_iff.mp h
  exact congrArg scalar (C.slide_logZ hb hb' hl hr v t)

end Conn

namespace Kernel
include hb
theorem basic_K (n : ℕ) (l : ℤ) : Basic (fun v => K C b v n l) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => simp only [K]; exact (C.basic_omega hb l).sub Basic.one
    | 1 =>
      simp only [K]
      exact (C.basic_y hb l (l+1)).mul ((C.basic_omega hb (l+1)).sub Basic.one)
    | n+2 =>
      simp only [K]
      exact ((C.basic_y hb l (l+1)).mul (ih (n+1) (by omega) _)).sub
        (Basic.sum fun i _ => (ih (min i n) (by omega) _).mul (ih (n-i) (by omega) _))

theorem basic_W (n : ℕ) (l : ℤ) : Basic (fun v => W C b v n l) := by
  cases n with
  | zero => simp only [W]; exact ⟨fun _ _ => rfl,Eventually.of_forall fun _ _ => map_zero _⟩
  | succ n =>
    simp only [W]
    have h := basic_K C hb n (l+1)
    refine ⟨fun v t => by rw [h.time],?_⟩
    filter_upwards [h.horizontal] with S hs v
    rw [map_zsmul,hs,smul_zero]
end Kernel
end Bost.An
