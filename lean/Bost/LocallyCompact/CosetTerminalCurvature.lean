module

public import Bost.LocallyCompact.CosetCurvatureRepresentation
public import Bost.LocallyCompact.CosetTerminalFisher
public import Bost.LocallyCompact.CosetParallelTransport

@[expose] public section

noncomputable section
open Set Metric MeasureTheory Function
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

universe uLab
variable {G : Type*} {X : Type uLab} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

theorem terminal_curvature_rep {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcut : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    {d : ℝ} (hd : 0 < d) (hd₀ : d ≤ 1/4) (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E)
    {a e : ℝ} (hE : Dist E a) (ha₀ : 0 ≤ a) (ha : a < 1/8) (he : ∀ t, |deriv E t| ≤ e)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) :
    let F := (CosetSpatialField.terminalField (G := G) hr h₂).pullback o
    let Cf := sampledLayerConnection F terminalPair terminalPair_smul hd [] (by simp) (by simpa using hd₀) E hs hE ha
    let ν := sampledTimeWeight d (timeCentreChain (-1/2) [])
    let A := (16+16*(1+2*C)^2)*(N:ℝ)*B^2
    Nonempty (Rep.{uLab} univ (fun i => 2*a*(e^2*A*(dist (b i • o) (b (i+1) • o)/r)^2))
      (∫ p, (ν p)^2) (fun s => Cf.M v b s)) := by
  dsimp only
  let S := CosetSpatialField.terminalField (G := G) hr h₂
  let F := S.pullback o
  let A := (16+16*(1+2*C)^2)*(N:ℝ)*B^2
  have hChart : ∃ T : Finset X, ∀ x ∉ T, ∀ u,
      F.Y (avg E v b u) x = 0 ∧ ∀ i, dY F E v b i u x = 0 := by
    obtain ⟨T,hT⟩ := Y_labels F hb
    exact ⟨T,fun x hx u => ⟨(hT x hx E v u 0).1,fun i => (hT x hx E v u i).2.2.1⟩⟩
  obtain ⟨T,hT⟩ := hChart
  have hn (P : G →₀ ℝ) (i : X) : 0 ≤ F.Y P i := centreSelect_nonneg ..
  have hm (u : ℝ) : (∑ x : T, F.Y (avg E v b u) x.1) ≤ 1 := by
    let Y := fun x : X => centreSelect r ((avg E v b u).mapDomain (· • o)) x
    change (∑ x : T, Y x.1) ≤ 1
    rw [Finset.sum_coe_sort (f := Y),← finsum_eq_sum_of_support_subset _
      (fun x hx => by by_contra hn; exact hx (hT x hn u).1)]
    exact centreSelect_sum_le ..
  have hPair (i j : X) : |terminalPair i j| ≤ 1 := by
    by_cases h : i = j <;> simp [terminalPair,h]
  have hf := sampledLayer_curvature_rep_of_fisher F terminalPair terminalPair_smul hPair hd [] (by simp)
    (by simpa using hd₀) E hs hE ha₀ ha v hb T (fun u x => hn _ x)
    (fun i u x => field_cut_derivative_zero F v b i u x (fun t => hn _ x))
    (fun i u x hx => (hT x hx u).2 i) (by norm_num : (0:ℝ) ≤ 1) hm
    (fun i => e^2*A*(dist (b i • o) (b (i+1) • o)/r)^2)
  simp only [one_pow,one_mul] at hf
  refine hf (fun i u => ?_)
  let P := (avg E v b u).mapDomain (· • o)
  let J := jump (b i • o) (b (i+1) • o)
  let D := dist (b i • o) (b (i+1) • o)/r
  let g := fun x : T => (Dd J (fun Q => centreSelect r Q x.1) P)^2/centreSelect r P x.1
  have h := centreSelect_fisher hr h₂ h₄ hN P (isProb_mapDomain (· • o) (avg_prob hb hE hv u)) (b i • o) (b (i+1) • o)
    hB hC hcut htr T
  have hsum : (∑ x, g x) ≤ A*D^2 := h.trans_eq (by dsimp only [A,D]; ring)
  have hz (x : T) : (dY F E v b i u x.1)^2 / F.Y (avg E v b u) x.1 = (deriv E (u-v i))^2*g x := by
    change (dY (S.pullback o) E v b i u x.1)^2 / F.Y (avg E v b u) x.1 = _
    have hP : avg E v (fun k => b k • o) u = P := (mapDomain_avg (· • o) hb E v u).symm
    rw [CosetSpatialField.pullback_dY S o hb E v i u x.1,hP,mul_pow,mul_div_assoc]
    rfl
  have hsum' : (∑ x : T, (dY F E v b i u x.1)^2 / F.Y (avg E v b u) x.1) = (deriv E (u-v i))^2*∑ x, g x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => hz x
  have hder : (deriv E (u-v i))^2 ≤ e^2 := sq_le_sq.mpr ((he _).trans (le_abs_self e))
  have hnn : 0 ≤ ∑ x, g x := Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (centreSelect_nonneg ..))
  exact hsum'.trans_le (by simpa only [mul_assoc] using mul_le_mul hder hsum hnn (sq_nonneg e))

end Bost.LocallyCompact
