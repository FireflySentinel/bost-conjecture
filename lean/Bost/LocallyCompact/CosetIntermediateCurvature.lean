module

public import Bost.LocallyCompact.CosetFieldNorms
public import Bost.LocallyCompact.CosetLayerTelescope

@[expose] public section

noncomputable section
open Set Metric MeasureTheory Function
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

universe uLab
variable {G : Type*} {X : Type uLab} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

theorem intermediate_curvature_rep {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) {a e : ℝ} (hE : Dist E a) (ha₀ : 0 ≤ a) (ha : a < 1/8)
    (he : ∀ t, |deriv E t| ≤ e) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) :
    let F := (CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).pullback o
    let C := sampledLayerConnection F (cosetSpatialPair r) (cosetSpatialPair_smul r) hd ds hds hsize E hs hE ha
    let ν := sampledTimeWeight d (timeCentreChain (-1/2) ds)
    let A := 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ))+(17/4)*Λ^2
    Nonempty (Rep.{uLab} univ (fun i => 2*a*(e^2*A)*(dist (b i • o) (b (i+1) • o)/r)^2)
      (4*(∫ p, (ν p)^2)) (fun s => C.M v b s)) := by
  dsimp only
  let S := CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆
  let F := S.pullback o
  let A := 16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ))+(17/4)*Λ^2
  obtain ⟨T,hT⟩ := Y_labels F hb
  have hn (P : G →₀ ℝ) (x : F.Lab) : 0 ≤ F.Y P x := by
    let Q := P.mapDomain (· • o)
    change 0 ≤ S.field Q x
    change X ⊕ (X × Option X) at x
    cases x with
    | inl x => exact cosetGibbs_nonneg r Λ 0.70 0.75 0.80 Q x
    | inr zx =>
      exact mul_nonneg (cosetGibbs_nonneg r Λ 0.55 0.60 0.65 Q zx.1)
        (cosetFitCoordinate_nonneg hr Λ h₄ h₆ Q zx.1 zx.2)
  have h := sampledLayer_curvature_rep_of_fisher F (cosetSpatialPair r) (cosetSpatialPair_smul r)
    (cosetSpatialPair_abs_le r) hd ds hds hsize E hs hE ha₀ ha v hb T (fun u x => hn _ x)
    (fun i u x => field_cut_derivative_zero F v b i u x (fun t => hn _ x))
    (fun i u x hx => (hT x hx E v u i).2.2.1) (by norm_num : (0:ℝ) ≤ 2)
    (fun u => intermediateField_mass (G := G) hr hΛ h₂ h₄ h₆ _ T)
    (fun i => e^2*A*(dist (b i • o) (b (i+1) • o)/r)^2)
  simp only [show (2:ℝ)^2 = 4 by norm_num] at h
  rw [show (fun i : ℤ => 2*a*(e^2*A)*(dist (b i • o) (b (i+1) • o)/r)^2) =
    (fun i : ℤ => 2*a*(e^2*A*(dist (b i • o) (b (i+1) • o)/r)^2)) from funext fun _ => by ring]
  refine h (fun i u => ?_)
  let Y := fun z : T × ℝ => F.Y (avg E v b z.2) z.1.1
  let Z := fun z : T × ℝ => dY F E v b i z.2 z.1.1
  let D := dist (b i • o) (b (i+1) • o)/r
  change (∑ x : T, (Z (x,u))^2/Y (x,u)) ≤ e^2*A*D^2
  let P := (avg E v b u).mapDomain (· • o)
  let J := jump (b i • o) (b (i+1) • o)
  let g := fun x : T => (Dd J (fun Q => S.field Q x.1) P)^2 / Y (x,u)
  have hf := intermediateField_fisher (G := G) hr hΛ h₂ h₄ h₆ P
    (isProb_mapDomain (· • o) (avg_prob hb hE hv u)) (b i • o) (b (i+1) • o) hN hB hcutU hcutD T
  change (∑ x, g x) ≤ A*D^2 at hf
  have hz (x : T) : (Z (x,u))^2/Y (x,u) = (deriv E (u-v i))^2*g x := by
    change (dY (S.pullback o) E v b i u x.1)^2/Y (x,u) = _
    have hP : avg E v (fun k => b k • o) u = P := (mapDomain_avg (· • o) hb E v u).symm
    rw [CosetSpatialField.pullback_dY S o hb E v i u x.1,hP,mul_pow,mul_div_assoc]
    rfl
  simp_rw [hz,← Finset.mul_sum]
  have hder : (deriv E (u-v i))^2 ≤ e^2 := by
    apply (sq_le_sq.mpr ?_)
    exact (he _).trans (le_abs_self e)
  have hnn : 0 ≤ ∑ x, g x := Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (hn _ _))
  simpa only [mul_assoc] using mul_le_mul hder hf hnn (sq_nonneg e)

end Bost.LocallyCompact
