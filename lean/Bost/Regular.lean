import Bost.WordCont
import Bost.Loc.Simplex

/-!
# The algebra of regular families of word kernels

Bounds on absolute row sums are separate from bounds on idempotents.
Propagation is measured only at the end of the path.
-/

noncomputable section
open Filter Topology
open scoped ENNReal unitInterval Matrix.Norms.Operator
namespace Bost

variable {H S : Type*} [Group H] [Fintype S] {L : WordLen H} {a M ε : ℝ}
  {A : H → ℝ≥0∞}

def Moment (L : WordLen H) (a M : ℝ) (A : H → ℝ≥0∞) :=
  ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M

namespace WordKer

omit [Group H] in
theorem mul_sub_mul (x y v w : WordKer H S) :
    x.mul y - v.mul w = (x-v).mul y + v.mul (y-w) := by
  funext l
  simp only [mul,Pi.sub_apply,Pi.add_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]
  abel

structure Regular (L : WordLen H) (a M : ℝ) (k : I → WordKer H S) : Prop where
  bound : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A, Moment L a M A → ∀ s i, (k s).rowSum A i ≤ C
  cont : ∀ A, Moment L a M A → ∀ t i,
    Tendsto (fun s => (k s - k t).rowSum A i) (𝓝 t) (𝓝 0)

variable {k r : I → WordKer H S}
namespace Regular

theorem finite (h : Regular L a M k) (hA : Moment L a M A) (s : I) :
    ∀ i, (k s).rowSum A i ≠ ⊤ := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact fun i => ne_top_of_le_ne_top hC (hb A hA s i)

theorem bound_real (h : Regular L a M k) :
    ∃ C : ℝ, ∀ s i A, Moment L a M A → (k s).rowSum A i ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨C.toReal,fun s i A hA => (hb A hA s i).trans_eq (ENNReal.ofReal_toReal hC).symm⟩

theorem frozen (h : Regular L a M k) (t : I) : Regular L a M (fun _ => k t) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨⟨C,hC,fun A hA _ => hb A hA t⟩,by intros; simp [rowSum_zero]⟩

theorem add (h : Regular L a M k) (h' : Regular L a M r) :
    Regular L a M (fun s => k s + r s) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := h'.bound
  refine ⟨⟨C+D,ENNReal.add_ne_top.mpr ⟨hC,hD⟩,fun A hA s i =>
    (rowSum_add_le _ _ _ _).trans (add_le_add (hb A hA s i) (hd A hA s i))⟩,?_⟩
  intro A hA t i
  have ht := (h.cont A hA t i).add (h'.cont A hA t i)
  rw [zero_add] at ht
  refine tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun s => ?_
  rw [show k s + r s - (k t + r t) = (k s - k t) + (r s - r t) by abel]
  exact rowSum_add_le _ _ _ _

theorem sub (h : Regular L a M k) (h' : Regular L a M r) :
    Regular L a M (fun s => k s - r s) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := h'.bound
  refine ⟨⟨C+D,ENNReal.add_ne_top.mpr ⟨hC,hD⟩,fun A hA s i =>
    (rowSum_sub_le _ _ _ _).trans (add_le_add (hb A hA s i) (hd A hA s i))⟩,?_⟩
  intro A hA t i
  have ht := (h.cont A hA t i).add (h'.cont A hA t i)
  rw [zero_add] at ht
  refine tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun s => ?_
  rw [show k s - r s - (k t - r t) = (k s - k t) - (r s - r t) by abel]
  exact rowSum_sub_le _ _ _ _

theorem mul (h : Regular L a M k) (h' : Regular L a M r) :
    Regular L a M (fun s => (k s).mul (r s)) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := h'.bound
  refine ⟨⟨C*D,ENNReal.mul_ne_top hC hD,fun A hA s i =>
    (rowSum_mul_le _ _ _ _ (hd A hA s)).trans (mul_le_mul_left (hb A hA s i) _)⟩,?_⟩
  intro A hA t i
  have hsum : Tendsto (fun s => ∑ j, (r s - r t).rowSum A j) (𝓝 t) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => h'.cont A hA t j)
  have ht := (ENNReal.Tendsto.mul_const (h.cont A hA t i) (Or.inr hD)).add
    (ENNReal.Tendsto.const_mul hsum (Or.inr hC))
  rw [zero_mul,mul_zero,zero_add] at ht
  refine tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun s => ?_
  rw [mul_sub_mul]
  exact (rowSum_add_le _ _ _ _).trans (add_le_add (rowSum_mul_le _ _ _ _ (hd A hA s))
    ((rowSum_mul_le _ _ _ _ (fun j => Finset.single_le_sum
      (f := (r s - r t).rowSum A) (fun _ _ => zero_le) (Finset.mem_univ j))).trans
        (mul_le_mul_left (hb A hA t i) _)))

theorem smul (h : Regular L a M k) {f : I → ℝ} (hf : Continuous f) :
    Regular L a M (fun s => f s • k s) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let D := ENNReal.ofReal B
  have hD : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hd (s : I) : ‖f s‖ₑ ≤ D := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB s (Set.mem_univ _))
  refine ⟨⟨D*C,ENNReal.mul_ne_top hD hC,fun A hA s i => ?_⟩,?_⟩
  · rw [rowSum_smul]
    exact mul_le_mul' (hd s) (hb A hA s i)
  intro A hA t i
  have he : Tendsto (fun s => ‖f s - f t‖ₑ) (𝓝 t) (𝓝 0) := by
    rw [← tendsto_zero_iff_enorm_tendsto_zero]
    simpa using (hf.tendsto t).sub (tendsto_const_nhds (x := f t))
  have ht := (ENNReal.Tendsto.mul_const he (Or.inr hC)).add
    (ENNReal.Tendsto.const_mul (h.cont A hA t i) (Or.inr hD))
  rw [zero_mul,mul_zero,zero_add] at ht
  refine tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun s => ?_
  rw [show f s • k s - f t • k t = (f s - f t) • k s + f t • (k s - k t) by
    rw [sub_smul,smul_sub]; abel]
  refine (rowSum_add_le _ _ _ _).trans ?_
  rw [rowSum_smul,rowSum_smul]
  exact add_le_add (mul_le_mul_right (hb A hA s i) _) (mul_le_mul_left (hd t) _)

theorem const_smul (h : Regular L a M k) (c : ℝ) :
    Regular L a M (fun s => c • k s) := h.smul continuous_const

end Regular

/-- Propagation in the group simplex, before evaluation. -/
def Propagates (z : S → EFin H) (ε : ℝ) (x : WordKer H S) :=
  ∀ l i j, x l i j ≠ 0 → dist1 (z i) (l.prod • z j) ≤ ε

namespace Propagates
variable {z : S → EFin H} {x y : WordKer H S} {δ : ℝ}

omit [Fintype S] in
theorem mono (h : Propagates z ε x) (he : ε ≤ δ) : Propagates z δ x :=
  fun l i j hh => (h l i j hh).trans he

omit [Fintype S] in
theorem smul (h : Propagates z ε x) (c : ℝ) : Propagates z ε (c • x) := by
  intro l i j ht
  exact h l i j (fun hx => ht (by simp [hx]))

omit [Fintype S] in
theorem add (hx : Propagates z ε x) (hy : Propagates z ε y) : Propagates z ε (x+y) := by
  intro l i j h
  by_cases hh : x l i j = 0
  · exact hy l i j fun he => h (by simp [he,hh])
  · exact hx l i j hh

omit [Fintype S] in
theorem sub (hx : Propagates z ε x) (hy : Propagates z ε y) : Propagates z ε (x-y) := by
  intro l i j h
  by_cases hh : x l i j = 0
  · exact hy l i j fun he => h (by simp [he,hh])
  · exact hx l i j hh

theorem mul (hx : Propagates z ε x) (hy : Propagates z δ y) :
    Propagates z (ε+δ) (x.mul y) := by
  intro l i j h
  rw [mul_apply] at h
  obtain ⟨n,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h1 := hx _ _ _ (left_ne_zero_of_mul hk)
  have h2 := hy _ _ _ (right_ne_zero_of_mul hk)
  have hprod : l.prod = (l.take n).prod * (l.drop n).prod := by
    rw [← List.prod_append,List.take_append_drop]
  rw [hprod,mul_smul]
  refine (dist1_triangle _ ((l.take n).prod • z k) _).trans (add_le_add h1 ?_)
  rwa [dist1_smul]

end Propagates

end WordKer
namespace TransferData
variable {N K : ℕ} (T : TransferData L a M N K ε)
theorem regular : WordKer.Regular L a M T.κ :=
  ⟨⟨ENNReal.ofReal T.Λ₁,ENNReal.ofReal_ne_top,fun A hA s i => T.bound s i A hA⟩,
    fun A hA s i => T.cont s i A hA⟩

theorem propagates : WordKer.Propagates T.z ε (T.κ 1) := T.prop

end TransferData
end Bost
