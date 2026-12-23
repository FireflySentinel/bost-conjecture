module

public import Bost.An.Conn.Columns
public import Bost.An.Pf.Prod
public import Bost.An.Pf.Sums

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Bost.LocallyCompact

theorem stripKernel_sq (K : ℝ × ℝ → ℝ) (hK : Integrable (fun z => K z ^ 2))
    {a b d C : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hb : ∀ z, |K z| ≤ C) (hbox : ∀ z, z.2 ∉ Icc a b → K z = 0)
    (hstrip : ∀ z, z.1 ∉ Icc (z.2-d) (z.2+d) → K z = 0) :
    (∫ z, K z ^ 2) ≤ C^2*(2*d)*(b-a) := by
  rw [Measure.volume_eq_prod] at hK ⊢
  rw [integral_prod_symm _ hK]
  refine (le_abs_self _).trans (Bost.An.Cn.supp_integral_bound hab ?_ ?_)
  · intro v hv
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => by
      change K (u,v)^2 = 0
      rw [hbox (u,v) hv,zero_pow (by decide)])
  · intro v _
    refine (Bost.An.Cn.supp_integral_bound (C := C^2)
      (show v-d ≤ v+d by linarith) ?_ ?_).trans_eq ?_
    · intro u hu
      rw [hstrip (u,v) hu,zero_pow (by decide)]
    · intro u _
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hC] using hb (u,v))
    · ring

open Bost.An

section Curvature

variable {E σ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem curvature_wedge_bound (ss : List σ) (I : Finset ℤ) (hI : I.card = 2*ss.length)
    (X : ℤ → E) (B : σ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {κ c : ℝ}
    (hκ : 0 ≤ κ) (_ : 0 ≤ c)
    (hB : ∀ s ∈ ss, HSq (B s) (κ^2))
    (d : ℤ → ℝ) (_ : ∀ i ∈ I, 0 ≤ d i) (hX : ∀ i ∈ I, ‖X i‖ ≤ c*d i) :
    |(ss.map fun s => Gr.twoForm (fun i j => B s (X i) (X j)-B s (X j) (X i))).prod I| ≤
      ((I.card:ℝ)^(1/4:ℝ)*c)^I.card*κ^ss.length*∏ i ∈ I, d i := by
  have h := abs_prod_twoForm_le ss I hI X B (fun _ => κ^2) (fun _ _ => sq_nonneg _)
    hB _ (fun _ _ _ _ _ _ _ => rfl)
  rw [Real.sqrt_sq hκ, List.map_const', List.prod_replicate] at h
  have hcoef : (∏ i ∈ I, ‖X i‖) ≤ c^I.card * ∏ i ∈ I, d i := by
    calc
      _ ≤ ∏ i ∈ I, c*d i := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hX
      _ = _ := by simp [Finset.prod_mul_distrib]
  refine h.trans ((mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq ?_)
  have hroot : ((I.card : ℝ)^(1/4:ℝ))^2 = Real.sqrt (I.card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),Real.sqrt_eq_rpow]
    norm_num
  rw [mul_pow, mul_pow, ← hroot, ← pow_mul, ← hI]
  ring

end Curvature

section Layers

variable {L σ : Type*} [Fintype L] {Z : L → Type*} [∀ a, MeasurableSpace (Z a)]
  {ν : ∀ a, Measure (Z a)} [∀ a, SFinite (ν a)]

theorem curvature_wedge_bound_of_layers (ss : List σ) (I : Finset ℤ) (hI : I.card = 2*ss.length)
    (X : ℤ → ∀ a, Z a → ℝ) (hX : ∀ i a, MemLp (X i a) 2 (ν a))
    (K : σ → ∀ a, Z a × Z a → ℝ) (hK : ∀ s a, MemLp (K s a) 2 ((ν a).prod (ν a)))
    {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (d : ℤ → ℝ) (hd : ∀ i ∈ I, 0 ≤ d i)
    (hXnorm : ∀ i ∈ I, (∑ a, ∫ z, X i a z^2 ∂ν a) ≤ (c*d i)^2)
    (hKnorm : ∀ s ∈ ss, (∑ a, ∫ z, (K s a z)^2 ∂(ν a).prod (ν a)) ≤ κ^2) :
    let Ω := fun (s : σ) (i j : ℤ) => ∑ a,
      ∫ z, K s a z*(X i a z.1*X j a z.2) ∂(ν a).prod (ν a)
    |(ss.map fun s => Gr.twoForm (fun i j => Ω s i j-Ω s j i)).prod I| ≤
      ((I.card:ℝ)^(1/4:ℝ)*c)^I.card*κ^ss.length*∏ i ∈ I, d i := by
  let V := fun i => layerVec (X i) (hX i)
  let B := fun s => layerForm (K s) (hK s)
  have hnorm (i : ℤ) (hi : i ∈ I) : ‖V i‖ ≤ c*d i := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc (hd i hi))
    rw [norm_layerVec_sq]
    exact hXnorm i hi
  have hhs (s : σ) (hs : s ∈ ss) : HSq (B s) (κ^2) :=
    (hsq_layerForm (K s) (hK s)).mono (hKnorm s hs)
  simpa only [V,B,layerForm_layerVec] using curvature_wedge_bound ss I hI V B hκ hc hhs d hd hnorm

end Layers

def fisherColumn {T : Type*} (Y dY : T × ℝ → ℝ) (z : T × ℝ) : ℝ :=
  dY z/Real.sqrt (Y z)

theorem fisherColumn_sq {T : Type*} (Y dY : T × ℝ → ℝ) {z : T × ℝ} (hY : 0 ≤ Y z) :
    (fisherColumn Y dY z)^2 = (dY z)^2/Y z := by
  rw [fisherColumn,div_pow,Real.sq_sqrt hY]

theorem fisherColumn_memLp {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (Y dY : T × ℝ → ℝ) (hn : ∀ z, 0 ≤ Y z)
    (hY : ∀ i, Measurable fun u => Y (i,u)) (hdY : ∀ i, Measurable fun u => dY (i,u))
    {v d F : ℝ} (hd : 0 ≤ d) (hs : ∀ u ∉ Icc (v-2*d) (v+2*d), ∀ i, dY (i,u) = 0)
    (hF : ∀ u, ∑ i, (dY (i,u))^2/Y (i,u) ≤ F) :
    MemLp (fisherColumn Y dY) 2 (Cn.Sheet.vol T) ∧
      ∫ z, (fisherColumn Y dY z)^2 ∂Cn.Sheet.vol T ≤ 4*d*F := by
  obtain ⟨hmem,hbound⟩ := Cn.Sheet.interval (g := fisherColumn Y dY)
    (fun i => (hdY i).div (hY i).sqrt) (a := v-2*d) (c := v+2*d) (by linarith)
    (fun u hu i => by simp [fisherColumn,hs u hu i])
    (fun u => by simpa only [fisherColumn_sq Y dY (hn _)] using hF u)
  exact ⟨hmem,hbound.trans_eq (by ring)⟩

end Bost.LocallyCompact
