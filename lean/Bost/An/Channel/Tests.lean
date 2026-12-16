import Bost.An.Channel.Sampling

/-! # The two families of tests and their common finite alphabet -/
open Set
noncomputable section
namespace Bost.An.Ch
variable {H : Type} [Group H] {L : WordLen H} {r : ℕ} {r' : ℝ}

structure Tests (L : WordLen H) (r : ℕ) (r' : ℝ) where
  I : Type
  [fin : Fintype I]
  y : I → H
  idx : H → I
  size : ∀ i, L.len (y i) ≤ 4*r
  upper : ∀ P, IsProb P → ∀ x z, L.len (z⁻¹*x) ≤ 4*r →
    score L r P (z*y (idx (z⁻¹*x))) ≤ score L r' P x
  lower : ∀ P, IsProb P → ∀ x z, L.len (z⁻¹*x) ≤ 4*r →
    min (score L r P z) (score L r P x) ≤ score L r P (z*y (idx (z⁻¹*x)))

attribute [instance] Tests.fin
namespace Tests

def early (L : WordLen H) (hr : 1 ≤ r) : Tests L r (6*r) where
  I := Unit
  y := fun _ => 1
  idx := fun _ => ()
  size := by simp [L.len_one]
  lower := by intro P _ x z _; rw [mul_one]; exact min_le_left _ _
  upper := by
    intro P hp x z hx
    rw [mul_one,score_eq,score_eq]
    apply lin_mono hp
    intro g _
    have h : (0:ℝ) < r := by exact_mod_cast hr
    by_cases he : tent r (L.len (g⁻¹*z)) = 0
    · rw [he]; exact tent_nonneg _ _
    have ht : (L.len (g⁻¹*x):ℝ) ≤ 6*r := by
      have ha : L.len (g⁻¹*x) ≤ L.len (g⁻¹*z) + L.len (z⁻¹*x) := by
        simpa [mul_assoc] using L.len_mul (g⁻¹*z) (z⁻¹*x)
      have hb : L.len (g⁻¹*z) < 2*r := by exact_mod_cast lt_of_tent h he
      exact_mod_cast (show L.len (g⁻¹*x) ≤ 6*r by omega)
    rw [tent_eq_one (by positivity) ht]
    exact tent_le_one _ _

open Classical in
def late (L : WordLen H) (r : ℕ) : Tests L r r where
  I := ↥(ballF L (4*r))
  y := Subtype.val
  idx := fun g => if h : g ∈ ballF L (4*r) then ⟨g,h⟩ else ⟨1,one_mem_ballF L _⟩
  size := fun i => (mem_ballF L).mp i.property
  upper := by
    intro P _ x z hx
    simp [dite_eq_left ((mem_ballF L).mpr hx)]
  lower := by
    intro P _ x z hx
    simp [dite_eq_left ((mem_ballF L).mpr hx)]

abbrev Letter (L : WordLen H) (r : ℕ) := Option ↥(ballF L (6*r))
abbrev Word (L : WordLen H) (r m : ℕ) := Fin m → Letter L r

open Classical in
def enc (L : WordLen H) (r : ℕ) (g : H) : Letter L r :=
  if h : g ∈ ballF L (6*r) then some ⟨g,h⟩ else none

variable (T : Tests L r r')

def test (i : T.I) : Letter L r → ℝ
  | none => 0
  | some g => tent r (L.len (g.val⁻¹*T.y i))

theorem test_range (i : T.I) (g : Letter L r) : T.test i g ∈ Icc (0:ℝ) 1 := by
  cases g
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨tent_nonneg _ _,tent_le_one _ _⟩

theorem test_enc (hr : 1 ≤ r) (i : T.I) (g : H) :
    T.test i (enc L r g) = tent r (L.len (g⁻¹*T.y i)) := by
  unfold enc; split
  · rfl
  · rename_i h
    symm
    by_contra he
    have hh : L.len (g⁻¹*T.y i) < 2*r := by
      exact_mod_cast lt_of_tent (by exact_mod_cast hr : (0:ℝ) < r) he
    have ha := L.len_mul (g⁻¹*T.y i) (T.y i)⁻¹
    rw [mul_assoc,mul_inv_cancel,mul_one,L.len_inv,L.len_inv] at ha
    exact h ((mem_ballF L).mpr (by have := T.size i; omega))

variable {m : ℕ}
def obs (w : Word L r m) (i : T.I) := (∑ k, T.test i (w k))/(m:ℝ)

theorem obs_range (w : Word L r m) (i : T.I) : T.obs w i ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => (T.test_range i _).1) (Nat.cast_nonneg _),?_⟩
  by_cases hm : m = 0
  · simp [obs,hm]
  apply (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => (T.test_range i (w k)).2)

theorem witness (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hm : (0:ℝ) < m)
    (hc : 2*(Fintype.card T.I:ℝ) ≤ Real.exp (m * ε^2/4)) {P : H →₀ ℝ} (hp : IsProb P) :
    ∃ w : Word L r m, ∀ i, |T.obs w i - score L r P (T.y i)| ≤ ε := by
  have hs : ∑ x ∈ P.support, P x = 1 := hp.2
  obtain ⟨w,hw⟩ := Sample.approx hp.1 hs (fun i x => T.test i (enc L r x))
    (fun i => score L r P (T.y i)) (fun i _ => T.test_range i _)
    (fun i => ⟨score_nonneg hp _,score_le_one hp _⟩)
    (fun i => by simp_rw [T.test_enc hr]; rfl) hε hε' m hm hc
  exact ⟨fun k => enc L r (w k),hw⟩

end Tests
end Bost.An.Ch
