import Bost.An.Ops.Relative

/-! # Product identities by length, without summing the short-time operator -/

noncomputable section
open PowerSeries Filter Topology
namespace Bost.An.Ops.Calculus
variable {A B : Type*} [Ring A] [Ring B] (c : Calculus A B)

def qs : B⟦X⟧ := C c.D + PowerSeries.mk c.w
def ks : B⟦X⟧ := PowerSeries.mk c.κ
def rs : B⟦X⟧ := PowerSeries.mk c.r
def ss : B⟦X⟧ := c.qs * c.rs

theorem coeff_ss (n : ℕ) : coeff n c.ss = c.D * c.r n +
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, c.w ij.1 * c.r ij.2 := by
  rw [ss,qs,rs,add_mul,map_add,coeff_C_mul,coeff_mul]
  simp only [coeff_mk]

theorem formal : c.rs = 1 - c.qs*c.qs + (1-X)*c.ks := by
  rw [qs,rs,ks,add_mul,mul_add,mul_add,← map_mul,sub_mul,one_mul]
  ext n
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_C,coeff_mk]
  rw [coeff_mul, c.r_eq]
  simp only [sq,coeff_mk]
  cases n with
  | zero => simp only [coeff_zero_X_mul,map_zero,coeff_C,coeff_one,ite_true]; abel
  | succ n =>
    simp only [coeff_succ_X_mul,coeff_mk,coeff_C,coeff_one,Nat.succ_ne_zero,ite_false,κ,Univ.coeff_K]
    abel

theorem commutator : c.rs*c.qs - c.qs*c.rs = (1-X)*(c.ks*c.qs - c.qs*c.ks) := by
  have hc : (1-X)*c.qs = c.qs*(1-X) := by rw [sub_mul,mul_sub,one_mul,mul_one,X_mul]
  rw [c.formal,mul_sub,← mul_assoc,← mul_assoc (1-X) c.qs,hc]
  noncomm_ring

def commError := (c.ks*c.qs - c.qs*c.ks)*c.rs
def sqError := c.qs*c.commError + c.ks*(c.rs*c.rs)

theorem comm_series : c.rs*c.ss - c.ss*c.rs = (1-X)*c.commError := by
  rw [ss,commError,← mul_assoc (1-X),← c.commutator,sub_mul]
  simp only [mul_assoc]

theorem square_series : c.ss^2 - c.rs^2 + c.rs^3 = (1-X)*c.sqError := by
  have hc : (1-X)*c.qs = c.qs*(1-X) := by rw [sub_mul,mul_sub,one_mul,mul_one,X_mul]
  have he : (1-X)*c.ks = c.rs - 1 + c.qs*c.qs := by rw [c.formal]; abel
  rw [sqError,mul_add,← mul_assoc,hc,mul_assoc c.qs (1-X),← c.comm_series,
    ← mul_assoc (1-X) c.ks,he,ss]
  noncomm_ring

theorem telescope (f : B⟦X⟧) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), coeff i ((1-X)*f) = coeff n f := by
  rw [sub_mul,one_mul]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,map_sub,coeff_succ_X_mul]; abel

theorem finite_comm (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), coeff i (c.rs*c.ss - c.ss*c.rs) = coeff n c.commError := by
  rw [c.comm_series,telescope]

theorem finite_square (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), coeff i (c.ss^2 - c.rs^2 + c.rs^3) = coeff n c.sqError := by
  rw [c.square_series,telescope]

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [T2Space V]

omit [T2Space V] in
theorem cancel (φ : B →+ V) (f : B⟦X⟧) (hf : Summable fun n => φ (coeff n f)) :
    HasSum (fun n => φ (coeff n ((1-X)*f))) 0 := by
  have h : HasSum (fun n => φ (coeff n (X*f))) (∑' n, φ (coeff n f)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using! hf.hasSum
  simpa only [sub_mul,one_mul,map_sub,sub_self] using hf.hasSum.sub h

omit [T2Space V] in
theorem product_rows (φ : B →+ V)
    (h₁ : Summable fun n => φ (coeff n c.commError))
    (h₂ : Summable fun n => φ (coeff n c.sqError)) :
    HasSum (fun n => φ (coeff n (c.rs*c.ss - c.ss*c.rs))) 0 ∧
    HasSum (fun n => φ (coeff n (c.ss^2 - c.rs^2 + c.rs^3))) 0 := by
  rw [c.comm_series,c.square_series]
  exact ⟨cancel φ _ h₁,cancel φ _ h₂⟩

theorem product_identities {ι : Type*} (φ : ι → B →+ V)
    (sep : ∀ x y, (∀ i, φ i x = φ i y) → x = y) (r s : B)
    (h₁ : ∀ i, Summable fun n => φ i (coeff n c.commError))
    (h₂ : ∀ i, Summable fun n => φ i (coeff n c.sqError))
    (hrs : ∀ i, HasSum (fun n => φ i (coeff n (c.rs*c.ss))) (φ i (r*s)))
    (hsr : ∀ i, HasSum (fun n => φ i (coeff n (c.ss*c.rs))) (φ i (s*r)))
    (hss : ∀ i, HasSum (fun n => φ i (coeff n (c.ss^2))) (φ i (s^2)))
    (hrr : ∀ i, HasSum (fun n => φ i (coeff n (c.rs^2))) (φ i (r^2)))
    (hrrr : ∀ i, HasSum (fun n => φ i (coeff n (c.rs^3))) (φ i (r^3))) :
    r*s = s*r ∧ s^2 = r^2-r^3 := by
  constructor
  · apply sep
    intro i
    have h := (c.product_rows _ (h₁ i) (h₂ i)).1
    simp only [map_sub] at h
    exact sub_eq_zero.mp (((hrs i).sub (hsr i)).unique h)
  · apply sep
    intro i
    have h := (c.product_rows _ (h₁ i) (h₂ i)).2
    simp only [map_sub,map_add] at h
    have hz := (((hss i).sub (hrr i)).add (hrrr i)).unique h
    rw [map_sub,← sub_eq_zero,← hz]
    abel

end Bost.An.Ops.Calculus
