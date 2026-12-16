import Bost.TopK.Shift

/-! # Bott periodicity for the K-groups of a normed algebra

The coordinates of a cube in degree j at stage a are ordered, the Bott coordinates of
later stages being the last ones. If k - j is a multiple of the period, loops in the
degrees j and k at suitable stages are parametrized by cubes of the same dimension.
The identification of the cubes which preserves the order of the coordinates gives the
isomorphism of K-groups. On representatives it is the product with the Bott class.
-/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope GenLoop Cubes
open Period (changeAxes extend)
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {j k l : ℤ} {r s r' s' a b : ℕ}

/-- The number of coordinates of a cube in degree j at stage a. -/
def axisSize (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) : ℕ → ℕ
  | 0 => (j + (bdim 𝕜 : ℤ) * |j|).toNat
  | a+1 => axisSize 𝕜 j a + bdim 𝕜

theorem axisSize_add (a n : ℕ) : axisSize 𝕜 j (a+n) = axisSize 𝕜 j a + bdim 𝕜 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change axisSize 𝕜 j (a+n) + bdim 𝕜 = _
    rw [ih,Nat.mul_succ,Nat.add_assoc]

theorem axisSize_cast (a : ℕ) :
    (axisSize 𝕜 j a : ℤ) = j + (bdim 𝕜 : ℤ) * |j| + (bdim 𝕜 : ℤ) * a := by
  have h : (0 : ℤ) ≤ j + (bdim 𝕜 : ℤ) * |j| := by
    have h₁ : |j| ≤ (bdim 𝕜 : ℤ) * |j| :=
      le_mul_of_one_le_left (abs_nonneg j) (by unfold bdim; push_cast; omega)
    have h₂ := neg_abs_le j
    omega
  have hs := axisSize_add (𝕜:=𝕜) (j:=j) 0 a
  rw [Nat.zero_add] at hs
  rw [hs]
  change (((j + (bdim 𝕜 : ℤ) * |j|).toNat + bdim 𝕜 * a : ℕ) : ℤ) = _
  rw [Nat.cast_add,Int.toNat_of_nonneg h,Nat.cast_mul]

/-- The coordinates of one Bott factor, in order. -/
def bottEnum (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] : B 𝕜 ≃ Fin (bdim 𝕜) :=
  (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv

/-- The coordinates in degree j at stage a, in order. -/
def axisEnum (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    ∀ a : ℕ, axis 𝕜 j a ≃ Fin (axisSize 𝕜 j a)
  | 0 => Equiv.refl _
  | a+1 => (Equiv.sumCongr (axisEnum 𝕜 j a) (bottEnum 𝕜)).trans finSumFinEquiv

theorem axisEnum_inl (x : axis 𝕜 j a) :
    (axisEnum 𝕜 j (a+1) (Sum.inl x)).val = (axisEnum 𝕜 j a x).val := rfl

theorem axisEnum_inr (x : B 𝕜) :
    (axisEnum 𝕜 j (a+1) (Sum.inr x)).val = axisSize 𝕜 j a + (bottEnum 𝕜 x).val := rfl

/-- The bijection of coordinates which preserves their order. -/
def ordered (h : axisSize 𝕜 j a = axisSize 𝕜 k b) : axis 𝕜 j a ≃ axis 𝕜 k b :=
  (axisEnum 𝕜 j a).trans ((finCongr h).trans (axisEnum 𝕜 k b).symm)

theorem ordered_val (h : axisSize 𝕜 j a = axisSize 𝕜 k b) (x : axis 𝕜 j a) :
    (axisEnum 𝕜 k b (ordered h x)).val = (axisEnum 𝕜 j a x).val := by
  unfold ordered
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem ordered_unique (h : axisSize 𝕜 j a = axisSize 𝕜 k b) (e : axis 𝕜 j a ≃ axis 𝕜 k b)
    (he : ∀ x, (axisEnum 𝕜 k b (e x)).val = (axisEnum 𝕜 j a x).val) : e = ordered h :=
  Equiv.ext fun x => (axisEnum 𝕜 k b).injective (Fin.ext ((he x).trans (ordered_val h x).symm))

theorem ordered_trans (h : axisSize 𝕜 j a = axisSize 𝕜 k b) {c : ℕ}
    (h' : axisSize 𝕜 k b = axisSize 𝕜 l c) : (ordered h).trans (ordered h') = ordered (h.trans h') :=
  ordered_unique _ _ fun x => (ordered_val h' _).trans (ordered_val h x)

theorem ordered_next (h : axisSize 𝕜 j a = axisSize 𝕜 k b)
    (h' : axisSize 𝕜 j (a+1) = axisSize 𝕜 k (b+1)) :
    Equiv.sumCongr (ordered h) (Equiv.refl (B 𝕜)) = ordered (a:=a+1) (b:=b+1) h' := by
  refine ordered_unique (a:=a+1) (b:=b+1) h' _ ?_
  rintro (x|x)
  · exact ordered_val h x
  · exact congrArg (· + (bottEnum 𝕜 x).val) h.symm

theorem extend_ordered (h : axisSize 𝕜 j r = axisSize 𝕜 k s) (n : ℕ)
    (h' : axisSize 𝕜 j (r+n) = axisSize 𝕜 k (s+n)) : extend (ordered h) n = ordered h' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : axisSize 𝕜 j (r+n) = axisSize 𝕜 k (s+n) := by rw [axisSize_add,axisSize_add,h]
    rw [extend,ih hn]
    exact ordered_next hn h'

theorem size_extend (h : axisSize 𝕜 j r = axisSize 𝕜 k s) (n : ℕ) :
    axisSize 𝕜 j (r+n) = axisSize 𝕜 k (s+n) := by rw [axisSize_add,axisSize_add,h]

theorem size_difference (h : axisSize 𝕜 j r = axisSize 𝕜 k s) {n : ℕ}
    (h' : axisSize 𝕜 j (r+n) = axisSize 𝕜 k b) : b = s+n := by
  have h₁ := size_extend h n
  rw [h'] at h₁
  have h₂ := axisSize_cast (𝕜:=𝕜) (j:=k) b
  have h₃ := axisSize_cast (𝕜:=𝕜) (j:=k) (s+n)
  rw [h₁,h₃] at h₂
  have hp : (bdim 𝕜 : ℤ) ≠ 0 := by unfold bdim; push_cast; omega
  exact_mod_cast (mul_left_cancel₀ hp (add_left_cancel h₂)).symm

section
variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

/-- The shift along ordered coordinates, on representatives at any later stage. -/
theorem shift_ordered (h : axisSize 𝕜 j r = axisSize 𝕜 k s)
    (h' : axisSize 𝕜 j (a+1) = axisSize 𝕜 k (b+1)) (hr : r ≤ a+1)
    (p : Cubes A ι (axis 𝕜 j (a+1))) :
    shift (ordered h) (classAt a p) = classAt b (changeAxes (ordered h') p) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hr
  have hs : b+1 = s+n := size_difference h (by rw [← hn]; exact h')
  cases n with
  | zero =>
    obtain rfl : r = a+1 := by omega
    obtain rfl : s = b+1 := by omega
    exact shift_loop (ordered h) p
  | succ n =>
    obtain rfl : a = r+n := by omega
    obtain rfl : b = s+n := by omega
    refine (shift_late (ordered h) n p).trans ?_
    unfold renamed
    rw [extend_ordered h (n+1) h']

/-- The shift along ordered coordinates does not depend on the stage. -/
theorem shift_independent (h : axisSize 𝕜 j r = axisSize 𝕜 k s)
    (h' : axisSize 𝕜 j r' = axisSize 𝕜 k s') :
    shift (A:=A) (ordered h) = shift (ordered h') := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,p,rfl⟩ := exists_late (r+r') x
  have hs : axisSize 𝕜 j (r+r'+a+1) = axisSize 𝕜 k (s+r'+a+1) := by
    have := size_extend h (r'+a+1)
    rwa [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc] at this
  rw [← classAt_family,shift_ordered h hs (by omega) p,shift_ordered h' hs (by omega) p]

end

theorem size_match {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m) :
    axisSize 𝕜 j (k.natAbs + m.toNat) = axisSize 𝕜 k (j.natAbs + (-m).toNat) := by
  have hm : (m.toNat : ℤ) = m + ((-m).toNat : ℤ) := by omega
  refine Int.natCast_inj.mp ?_
  have h₁ : ((k.natAbs + m.toNat : ℕ) : ℤ) = |k| + (m.toNat : ℤ) := by
    rw [Nat.cast_add,Int.natCast_natAbs]
  have h₂ : ((j.natAbs + (-m).toNat : ℕ) : ℤ) = |j| + ((-m).toNat : ℤ) := by
    rw [Nat.cast_add,Int.natCast_natAbs]
  rw [axisSize_cast,axisSize_cast,h₁,h₂,hm]
  linear_combination (-1 : ℤ) * h

section
variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

/-- Bott periodicity: the isomorphism between the K-groups in two degrees which differ
by a multiple of the period. -/
def periodicity (m : ℤ) (h : k = j + (bdim 𝕜 : ℤ) * m) : K 𝕜 A j ≃+ K 𝕜 A k :=
  shiftEquiv (ordered (size_match h))

/-- The periodicity isomorphism leaves the idempotent matrices of a loop unchanged and
identifies the two cubes by the order of the coordinates. -/
theorem periodicity_loop {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m)
    (h' : axisSize 𝕜 j (a+1) = axisSize 𝕜 k (b+1)) (p : Cubes A ι (axis 𝕜 j (a+1))) :
    periodicity m h (classAt a p) = classAt b (changeAxes (ordered h') p) := by
  change shift (ordered (size_match h)) (classAt a p) = _
  rw [shift_independent (size_match h) h']
  exact shift_loop (ordered h') p

/-- On representatives in consecutive stages the periodicity isomorphism is the exterior
product with the Bott class. -/
theorem periodicity_bott {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m)
    (h' : axisSize 𝕜 j (a+2) = axisSize 𝕜 k (b+1)) (p : Cubes A ι (axis 𝕜 j (a+1))) :
    periodicity m h (classAt a p) = classAt b (changeAxes (ordered h') (susp p)) := by
  rw [← classAt_susp a p]
  exact periodicity_loop h h' (susp p)

theorem periodicity_trans {m n q : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m)
    (h' : l = k + (bdim 𝕜 : ℤ) * n) (hq : l = j + (bdim 𝕜 : ℤ) * q) (x : K 𝕜 A j) :
    periodicity n h' (periodicity m h x) = periodicity q hq x := by
  let c := l.natAbs + n.toNat
  let d := j.natAbs + (-m).toNat
  have h₁ : axisSize 𝕜 j (k.natAbs + m.toNat + c) = axisSize 𝕜 k (d+c) := size_extend (size_match h) c
  have h₂ : axisSize 𝕜 k (d+c) = axisSize 𝕜 l (k.natAbs + (-n).toNat + d) := by
    rw [Nat.add_comm d c]
    exact size_extend (size_match h') d
  change shift (ordered (size_match h')) (shift (ordered (size_match h)) x) =
    shift (ordered (size_match hq)) x
  rw [shift_independent (size_match h) h₁,shift_independent (size_match h') h₂,
    shift_independent (size_match hq) (h₁.trans h₂),← ordered_trans h₁ h₂,← shift_comp]
  rfl

theorem periodicity_zero (h : j = j + (bdim 𝕜 : ℤ) * 0) (x : K 𝕜 A j) : periodicity 0 h x = x := by
  change shift (ordered (size_match h)) x = x
  rw [shift_independent (size_match h) (rfl : axisSize 𝕜 j 0 = axisSize 𝕜 j 0),
    ← ordered_unique rfl (Equiv.refl (axis 𝕜 j 0)) (fun _ => rfl),shift_refl]
  rfl

end

/-! ## The complex and the real case -/

/-- Complex K-theory is periodic of period 2. -/
def complexPeriodicity (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] (j : ℤ) :
    K ℂ A j ≃+ K ℂ A (j+2) :=
  periodicity 1 (by rw [show bdim ℂ = 2 from rfl]; norm_num)

/-- Real K-theory is periodic of period 8. -/
def realPeriodicity (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (j : ℤ) :
    K ℝ A j ≃+ K ℝ A (j+8) :=
  periodicity 1 (by rw [show bdim ℝ = 8 from rfl]; norm_num)

end Bost.TopK
