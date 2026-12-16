import Bost.An.Rows.Formula

/-! # Joint dependence on deformation and cut coordinates -/
noncomputable section
open scoped ContDiff
namespace Bost.An.Rows
open Gr Kernel

inductive Family : (ℝ → (ℤ → ℝ) → ℝ) → Prop
  | simple {a : ℝ → ℝ} {f : (ℤ → ℝ) → ℝ} (ha : Continuous a) (hf : CD ∞ f) :
    Family (fun τ v => a τ * f v)
  | add {f g} (hf : Family f) (hg : Family g) : Family (fun τ v => f τ v + g τ v)

namespace Family
variable {f g : ℝ → (ℤ → ℝ) → ℝ}

theorem fixed {u : (ℤ → ℝ) → ℝ} (h : CD ∞ u) : Family fun _ v => u v := by
  simpa using simple (continuous_const (y:=(1:ℝ))) h

theorem const (a : ℝ) : Family fun _ _ => a := fixed (CD.const a)

theorem cd (h : Family f) (τ : ℝ) : CD ∞ (f τ) := by
  induction h with
  | simple ha hf => exact (CD.const _).mul hf
  | add _ _ i j => exact i.add j

theorem mul (hf : Family f) (hg : Family g) : Family (fun τ v => f τ v * g τ v) := by
  induction hf with
  | @simple a u ha hu =>
    induction hg with
    | @simple b w hb hw =>
      convert simple (ha.mul hb) (hu.mul hw) using 1
      funext τ v
      dsimp only [Pi.mul_apply]
      ring
    | add _ _ i j => simp_rw [mul_add]; exact i.add j
  | add _ _ i j => simp_rw [add_mul]; exact i.add j

theorem neg (hf : Family f) : Family (fun τ v => - f τ v) := by
  simpa using (const (-1)).mul hf

theorem sub (hf : Family f) (hg : Family g) : Family (fun τ v => f τ v - g τ v) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem zsmul (k : ℤ) (hf : Family f) : Family (fun τ v => k • f τ v) := by
  simpa only [zsmul_eq_mul] using (const (k:ℝ)).mul hf

theorem sum {ι : Type*} {F : ι → ℝ → (ℤ → ℝ) → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Family (F i)) : Family fun τ v => ∑ i ∈ s, F i τ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem partialD (hf : Family f) (k : ℤ) :
    Family (fun τ v => pd k (f τ) v) := by
  induction hf with
  | @simple a u ha hu =>
    have he (τ : ℝ) (v : ℤ → ℝ) :
        pd k (fun x => a τ * u x) v = a τ * pd k u v :=
      Conn.pd_const_mul _ _ _ _
    simp only [he]
    exact simple ha (hu.pd (by simp) k)
  | @add p q hp hq i j =>
    have he (τ : ℝ) (v : ℤ → ℝ) := pd_add ((hp.cd τ).of_le (by simp))
      ((hq.cd τ).of_le (by simp)) k v
    simp only [he]
    exact i.add j

theorem joint (hf : Family f) (s : Finset ℤ) (v : ℤ → ℝ) :
    Continuous fun p : ℝ × (s → ℝ) => f p.1 (Function.updateFinset v s p.2) := by
  induction hf with
  | simple ha hu => exact (ha.comp continuous_fst).mul ((hu s v).continuous.comp continuous_snd)
  | add _ _ i j => exact i.add j

end Family

def FormFamily (F : ℝ → (ℤ → ℝ) → Gr ℝ) := ∀ J, Family fun τ v => F τ v J

namespace FormFamily
variable {f g : ℝ → (ℤ → ℝ) → Gr ℝ}

theorem fixed {u : (ℤ → ℝ) → Gr ℝ} (h : GCD ∞ u) : FormFamily fun _ v => u v :=
  fun J => Family.fixed (h J)

theorem scaled {u : (ℤ → ℝ) → Gr ℝ} (h : GCD ∞ u) : FormFamily fun τ v => τ • u v :=
  fun J => Family.simple continuous_id (h J)

theorem const (a : Gr ℝ) : FormFamily fun _ _ => a := fixed (GCD.const a)

theorem add (hf : FormFamily f) (hg : FormFamily g) :
    FormFamily (fun τ v => f τ v + g τ v) := fun J => (hf J).add (hg J)

theorem sub (hf : FormFamily f) (hg : FormFamily g) :
    FormFamily (fun τ v => f τ v - g τ v) := fun J => (hf J).sub (hg J)

theorem neg (hf : FormFamily f) : FormFamily (fun τ v => -(f τ v)) :=
  fun J => (hf J).neg

theorem mul (hf : FormFamily f) (hg : FormFamily g) :
    FormFamily (fun τ v => f τ v * g τ v) := by
  intro J
  simp only [Gr.mul_apply]
  exact Family.sum fun i _ => ((hf i).mul (hg _)).zsmul _

theorem zsmul (k : ℤ) (hf : FormFamily f) : FormFamily (fun τ v => k • f τ v) :=
  fun J => (hf J).zsmul _

theorem smul {c : (ℤ → ℝ) → ℝ} (hc : CD ∞ c) (hf : FormFamily f) :
    FormFamily (fun τ v => c v • f τ v) := fun J => (Family.fixed hc).mul (hf J)

theorem sum {ι : Type*} {F : ι → ℝ → (ℤ → ℝ) → Gr ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, FormFamily (F i)) : FormFamily fun τ v => ∑ i ∈ s, F i τ v := by
  intro J
  simp only [Gr.sum_apply]
  exact Family.sum fun i hi => h i hi J

theorem diff (hf : FormFamily f) (l : ℤ) : FormFamily fun τ v => oldD l (f τ) v :=
  fun _ => Family.sum fun i _ => ((hf _).partialD i).zsmul _

theorem matrix (hf : FormFamily f) (m : ℕ) (I J : Finset ℤ) :
    Family fun τ v => entry (f τ v) m I J :=
  (Family.const _).mul ((hf.mul (const (terminal m J))) _)

end FormFamily
end Bost.An.Rows
