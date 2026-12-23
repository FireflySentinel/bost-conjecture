module
public import Bost.KK.BottConnection
public import Bost.KK.BottConnectionLinear
public import Bost.KK.BottResolventWeak
public import Bost.KK.BottDirac.SpinorGraph
public import Bost.KK.BottDirac.SpinorCutoff
public import Bost.KK.BottOscillatorResolvent
public import Bost.KK.BottOscillatorResolventIdentities
public import Bost.KK.BottOscillatorCoreGraph
@[expose] public section
noncomputable section
open ContinuousLinearMap Filter Set
open scoped InnerProductSpace BoundedContinuousFunction Topology
namespace Bost.KK.BottConnection
open BottDirac BottOscillator BottResolvent
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false

local instance : NormedSpace ℝ (HS 𝕜) := NormedSpace.restrictScalars ℝ 𝕜 _
local instance : NormedSpace ℝ (SOp 𝕜) := NormedSpace.restrictScalars ℝ 𝕜 _

theorem signed_cutoff (s : 𝕜) (b : ℝ) :
    cutoff (fun t => s • spinRFamily 𝕜 t) b = s • cutoff (spinRFamily 𝕜) b := by
  let M : SOp 𝕜 →L[𝕜] SOp 𝕜 := s • ContinuousLinearMap.id 𝕜 _
  have h := M.intervalIntegral_comp_comm ((continuous_spinRFamily 𝕜).intervalIntegrable (μ := MeasureTheory.volume) 0 b)
  change (∫ t in 0..b, s • spinRFamily 𝕜 t) = s • ∫ t in 0..b, spinRFamily 𝕜 t at h
  rw [cutoff,cutoff]
  rw [h,smul_comm]

theorem signed_cutoff_strong (s : 𝕜) (x : HS 𝕜) :
    Tendsto (fun b : ℝ => cutoff (fun t => s • spinRFamily 𝕜 t) b x) atTop
      (𝓝 ((s • F 𝕜) x)) := by
  simpa only [signed_cutoff,smul_apply] using tendsto_const_nhds.smul (cutoff_strong_spin 𝕜 x)

theorem compact_of_weak (s : 𝕜) (hs : s*s=1) (hsn : ‖s‖=1)
    (T K : HS 𝕜 →L[𝕜] ActualSpace 𝕜)
    (hw : ∀ u ∈ signedSpinGraph 𝕜 s, ∀ v ∈ (coreGraph 𝕜 : Set (ActualSpace 𝕜 × ActualSpace 𝕜)), WeakGraph T K u v) :
    IsCompactOperator ((actualTransform 𝕜).comp T-T.comp (s • F 𝕜)) := by
  let R₁ (t : ℝ) := s • spinRFamily 𝕜 t
  let Q₁ (t : ℝ) := BottDirac.Q 𝕜 (BottDirac.lam t) (BottDirac.lam_pos t)
  let Q₂ := actualQFamily 𝕜
  let R₂ := actualRFamily 𝕜
  have hR₁ : Continuous R₁ := ((s • (1 : SOp 𝕜 →L[𝕜] SOp 𝕜))).continuous.comp (continuous_spinRFamily 𝕜)
  have hweak := weakGraph_closure T K (signedSpinGraph 𝕜 s) (coreGraph 𝕜) hw
  have he (t : ℝ) : difference R₁ R₂ T t =
      ((scale t : ℝ):𝕜) • (Q₂ t).comp (K.comp (Q₁ t)) - (R₂ t).comp (K.comp (R₁ t)) := by
    apply identity_of_weak
    · exact isSelfAdjoint_iff_isSymmetric.mpr (actualQ_selfAdjoint 𝕜 _ _)
    · exact isSelfAdjoint_iff_isSymmetric.mpr (actualR_selfAdjoint 𝕜 _ _)
    · intro x y
      apply hweak
      · exact QR_mem_signedSpinGraph_closure 𝕜 _ _ s x
      · exact actualQR_mem_coreGraph_closure 𝕜 _ _ y
    · intro x y
      apply hweak
      · rw [scale,← BottDirac.lam_sq t]
        exact RB_mem_signedSpinGraph_closure 𝕜 _ _ s hs x
      · rw [scale,← BottOscillator.lam_sq t,← RCLike.real_smul_eq_coe_smul (K:=𝕜)]
        exact actualRB_mem_coreGraph_closure 𝕜 _ _ y
  apply connection_compact R₁ R₂ (s • F 𝕜) (actualTransform 𝕜) T
    hR₁ (continuous_actualRFamily 𝕜) (signed_cutoff_strong 𝕜 s) (cutoff_strong_actual 𝕜) (2*‖K‖)
  · intro t
    apply difference_norm Q₁ R₁ Q₂ R₂ T K t
    · simpa [Q₁,scale,BottDirac.lam_sq,one_div] using BottDirac.Q_norm 𝕜 (BottDirac.lam t) (BottDirac.lam_pos t)
    · simpa [Q₂,actualQFamily,scale,BottOscillator.lam_sq] using actualQ_norm 𝕜 (BottOscillator.lam t) (BottOscillator.lam_pos t)
    · rw [show ‖R₁ t‖ = ‖spinRFamily 𝕜 t‖ by rw [show R₁ t=s • spinRFamily 𝕜 t from rfl,norm_smul,hsn,one_mul]]
      simpa [spinRFamily,scale,BottDirac.lam,one_div] using BottDirac.R_norm 𝕜 (BottDirac.lam t) (BottDirac.lam_pos t)
    · exact actualR_norm 𝕜 (BottOscillator.lam t) (BottOscillator.lam_pos t)
    · exact he t
  · intro t
    rw [he]
    exact (((actualQ_compact 𝕜 _ _).comp_clm (K.comp (Q₁ t))).smul ((scale t:ℝ):𝕜)).sub
      ((actualR_compact 𝕜 _ _).comp_clm (K.comp (R₁ t)))

theorem compact_even_of_weak (v : EuclideanSpace 𝕜 BottClifford.Spin) (f : Euc →ᵇ 𝕜)
    (hv : betaGamma 𝕜 v=v) (K : HS 𝕜 →L[𝕜] ActualSpace 𝕜)
    (hw : ∀ u∈signedSpinGraph 𝕜 (-1), ∀ p∈(coreGraph 𝕜 : Set (ActualSpace 𝕜 × ActualSpace 𝕜)),
      WeakGraph (inject 𝕜 v f) K u p) : IsCompactOperator (connectionDifference 𝕜 v f) := by
  have h := compact_of_weak 𝕜 (-1) (by norm_num) (by simp) (inject 𝕜 v f) K hw
  have he : connectionDifference 𝕜 v f = -((actualTransform 𝕜).comp (inject 𝕜 v f) - (inject 𝕜 v f).comp ((-1:𝕜) • F 𝕜)) := by
    have hF : ((-1:𝕜) • F 𝕜) = -F 𝕜 := by
      ext1 x
      change (-1:𝕜) • F 𝕜 x = -(F 𝕜 x)
      exact neg_one_smul 𝕜 _
    rw [connectionDifference,hv,hF,neg_sub]
  rw [he]
  exact h.neg

theorem compact_odd_of_weak (v : EuclideanSpace 𝕜 BottClifford.Spin) (f : Euc →ᵇ 𝕜)
    (hv : betaGamma 𝕜 v=-v) (K : HS 𝕜 →L[𝕜] ActualSpace 𝕜)
    (hw : ∀ u∈signedSpinGraph 𝕜 1, ∀ p∈(coreGraph 𝕜 : Set (ActualSpace 𝕜 × ActualSpace 𝕜)),
      WeakGraph (inject 𝕜 v f) K u p) : IsCompactOperator (connectionDifference 𝕜 v f) := by
  have h := compact_of_weak 𝕜 1 (by simp) (by simp) (inject 𝕜 v f) K hw
  have hn : inject 𝕜 (-v) f = -(inject 𝕜 v f) := by
    have h := inject_smul_v 𝕜 (-1) v f
    rw [neg_one_smul] at h
    ext1 x
    rw [DFunLike.congr_fun h x]
    change (-1:𝕜) • inject 𝕜 v f x = -(inject 𝕜 v f x)
    exact neg_one_smul 𝕜 _
  have he : connectionDifference 𝕜 v f = (actualTransform 𝕜).comp (inject 𝕜 v f) - (inject 𝕜 v f).comp ((1:𝕜) • F 𝕜) := by
    rw [connectionDifference,hv,hn,comp_neg,comp_neg,one_smul]
    abel
  rw [he]
  exact h

open scoped ContDiff

theorem compact_from_weak_pairing
    (h : ∀ (v : EuclideanSpace 𝕜 BottClifford.Spin) (f : Euc →ᵇ 𝕜),
      HasCompactSupport f → ContDiff ℝ ∞ f → ∀ ε : 𝕜, (ε=1 ∨ ε=-1) →
      betaGamma 𝕜 v=ε • v → ∃ K : HS 𝕜 →L[𝕜] ActualSpace 𝕜,
      ∀ u∈signedSpinGraph 𝕜 (-ε), ∀ p∈(coreGraph 𝕜 : Set (ActualSpace 𝕜 × ActualSpace 𝕜)),
        WeakGraph (inject 𝕜 v f) K u p)
    (v : EuclideanSpace 𝕜 BottClifford.Spin) (f : Euc →ᵇ 𝕜) (hf : Vanishes f) :
    IsCompactOperator (connectionDifference 𝕜 v f) := by
  apply compact_all_of_homogeneous 𝕜 _ v f hf
  intro w g hg hg' hw
  rcases hw with hw|hw
  · obtain ⟨K,hK⟩ := h w g hg hg' 1 (Or.inl rfl) (by simpa only [one_smul] using hw)
    exact compact_even_of_weak 𝕜 w g hw K hK
  · obtain ⟨K,hK⟩ := h w g hg hg' (-1) (Or.inr rfl) (by simpa only [neg_one_smul] using hw)
    exact compact_odd_of_weak 𝕜 w g hw K (by simpa only [neg_neg] using hK)

end Bost.KK.BottConnection
