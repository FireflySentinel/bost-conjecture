module

public import Bost.LocallyCompact.CosetCurvatureRepresentation
public import Bost.LocallyCompact.WeightedPathConnection

@[expose] public section

noncomputable section
open Set MeasureTheory

universe uSheet
namespace Bost.An.Cn.Rep

def rescale {W : Set ℝ} {D : ℤ → ℝ} {B : ℝ} {M : ℝ → ℤ → ℤ → ℝ}
    (p : Rep.{uSheet} W D B M) {c : ℝ} (hc : c ≠ 0) (w : ℝ) :
    Rep.{uSheet} W (fun i => c^2*D i) ((w/c^2)^2*B) (fun s i j => w*M s i j) := by
  letI := p.meas
  letI := p.sf
  refine ⟨p.α,p.μ,(fun i z => c*p.X i z),(fun s z => (w/c^2)*p.K s z),?_,?_,?_⟩
  · intro i
    refine ⟨(p.col i).1.const_mul c,?_⟩
    simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (p.col i).2 (sq_nonneg _)
  · intro s hs
    refine ⟨(p.ker s hs).1.const_mul _,?_⟩
    simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (p.ker s hs).2 (sq_nonneg _)
  · intro s hs i j
    have he (i j : ℤ) (z : p.α × p.α) :
        w/c^2*p.K s z*(c*p.X i z.1*(c*p.X j z.2)) = w*(p.K s z*(p.X i z.1*p.X j z.2)) := by
      field_simp
    simp_rw [he,integral_const_mul,p.eq s hs i j,mul_sub]

def weaken {W : Set ℝ} {D D' : ℤ → ℝ} {B B' : ℝ} {M : ℝ → ℤ → ℤ → ℝ}
    (p : Rep.{uSheet} W D B M) (hD : ∀ i, D i ≤ D' i) (hB : B ≤ B') : Rep.{uSheet} W D' B' M where
  α := p.α
  meas := p.meas
  μ := p.μ
  sf := p.sf
  X := p.X
  K := p.K
  col i := ⟨(p.col i).1, (p.col i).2.trans (hD i)⟩
  ker s hs := ⟨(p.ker s hs).1, (p.ker s hs).2.trans hB⟩
  eq := p.eq

end Bost.An.Cn.Rep

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

theorem curvature_wedge_bound_of_reps {G : Type*} [Group G] {J : Type*} [Fintype J]
    (C : J → Conn G) (w : J → ℝ) {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ)
    (D : J → ℤ → ℝ) (B : J → ℝ)
    (hrep : ∀ j, Nonempty (Rep univ (D j) (B j) (fun s i k => w j*(C j).M v b s i k)))
    (ss : List ℝ) (I : Finset ℤ) (hI : I.card = 2*ss.length)
    {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (d : ℤ → ℝ)
    (hd : ∀ i ∈ I, 0 ≤ d i)
    (hD : ∀ i ∈ I, (∑ j, D j i) ≤ (c*d i)^2) (hB : (∑ j, B j) ≤ κ^2) :
    |(ss.map fun s => Gr.twoForm ((Conn.weighted C w).M v b s)).prod I| ≤
      ((I.card:ℝ)^(1/4:ℝ)*c)^I.card*κ^ss.length*∏ i ∈ I, d i := by
  let P := fun j => (hrep j).some
  let : ∀ j, MeasurableSpace (P j).α := fun j => (P j).meas
  let : ∀ j, SFinite (P j).μ := fun j => (P j).sf
  let X := fun i j => (P j).X i
  let K := fun s j => (P j).K s
  have h := curvature_wedge_bound_of_layers (Z := fun j => (P j).α) (ν := fun j => (P j).μ)
    ss I hI X (fun i j => ((P j).col i).1) K (fun s j => ((P j).ker s (mem_univ s)).1) hκ hc d hd
    (fun i hi => (Finset.sum_le_sum fun j _ => ((P j).col i).2).trans (hD i hi))
    (fun s _ => (Finset.sum_le_sum fun j _ => ((P j).ker s (mem_univ s)).2).trans hB)
  dsimp only at h
  let E := fun (s : ℝ) i k => ∑ j, ∫ z, K s j z*(X i j z.1*X k j z.2) ∂(P j).μ.prod (P j).μ
  have he (s : ℝ) (i k : ℤ) : (Conn.weighted C w).M v b s i k = E s i k - E s k i := by
    rw [Conn.curvature_weighted C w hb]
    unfold E
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (P j).eq s (mem_univ s) i k
  have hforms : (fun s => Gr.twoForm ((Conn.weighted C w).M v b s)) =
      fun s => Gr.twoForm (fun i k => E s i k-E s k i) :=
    funext fun s => congrArg Gr.twoForm (funext fun i => funext (he s i))
  rw [hforms]
  exact h

end Bost.LocallyCompact
