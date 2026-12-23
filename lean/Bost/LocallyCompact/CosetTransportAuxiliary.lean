module

public import Bost.LocallyCompact.CosetFieldJetControl
public import Bost.LocallyCompact.CosetLayerJetBounds
public import Bost.LocallyCompact.CosetParallelTransport

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

theorem exists_cosetTransport_auxiliary_le :
    ∃ C : ℝ, ∃ e : ℕ, 1 ≤ C ∧
    ∀ {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
      {r : ℝ} (hr : 0 < r)
      (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
      (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
      {N : ℕ} (_ : ∀ z : X, (ball z (4*r)).ncard ≤ N)
      (Λ : ℕ → ℝ) (hΛ : ∀ j, 1 ≤ Λ j) {L : ℝ} (_ : 1 ≤ L)
      (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {D : ℝ} (_ : 1 ≤ D) (_ : ∀ j, (δ j)⁻¹ ≤ D)
      {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ} (ht : ρ+(∑ k ∈ Finset.range (l+1), δ k) < 1/8)
      (_ : ∀ j : Fin l, Λ j ≤ L)
      {U : ℝ} (_ : 0 ≤ U)
      (_ : ∀ j : Fin l, (∫ z, |sampledTimeWeight (δ (j+1))
        (timeCentreChain (-1/2) (futureScales δ ρ l (j+1))) z|) ≤ U)
      (_ : (∫ z, |sampledTimeWeight ρ (timeCentreChain (-1/2) []) z|) ≤ U),
    ∀ (τ n W : ℝ) {v : ℤ → ℝ} (_ : Monotone v) {b : ℤ → G} (_ : Tame b)
      (s : ℝ) (i j m : ℤ),
      let Cj := cosetIntermediateConnection (G := G) hr Λ (fun j => zero_lt_one.trans_le (hΛ j)) h₂ h₄ h₆ o δ hδ hρ ht
      let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ ht
      let T := cosetTransportConnection Cj Cf τ n W
      let M := C*(1+L)^e*(1+(N:ℝ))^6*D^3*U*(|τ| *((l:ℝ)*|n|+|W|))
      |T.a v b s i| ≤ M ∧ |Conn.pd (fun w => T.M w b s i j) m v| ≤ 4*M ∧
      |Conn.pd (fun w => T.beta w b s i) m v| ≤ 4*M := by
  obtain ⟨A,d,hA,hI⟩ := exists_intermediateField_control 3
  obtain ⟨B,hB,hF⟩ := exists_terminalField_control 3
  let K := max A B
  let C := (Var.jetC*K)^2
  have hK : 1 ≤ K := hA.trans (le_max_left _ _)
  refine ⟨C,2*(3+d),one_le_pow₀ (one_le_mul_of_one_le_of_one_le Var.jetC_one hK),?_⟩
  intro G X _ _ _ _ r hr h₂ h₄ h₆ o N hN Λ hΛ L hL δ hδ D hD hδD ρ hρ l ht hΛL U hU hUI hUF τ n W v hv b hb s i j m
  dsimp only
  let Cj := cosetIntermediateConnection (G := G) hr Λ (fun j => zero_lt_one.trans_le (hΛ j)) h₂ h₄ h₆ o δ hδ hρ ht
  let Cf := cosetTerminalConnection (G := G) hr h₂ o δ hδ hρ ht
  let B₀ := K*(1+L)^(3+d)*(1+(N:ℝ))^3
  let M₀ := (Var.jetC*B₀)^2*D^3*U
  have hL₁ : 1 ≤ 1+L := le_add_of_nonneg_right (zero_le_one.trans hL)
  have hN₁ : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hmon (a : ℕ) :
      (Var.jetC*B₀)^2*(max 1 (δ a)⁻¹)^3*U ≤ M₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hD (hδD a)) 3)
      (sq_nonneg _)) hU
  have hiB (a : Fin l) : A*((1+Λ a)*(1+(N:ℝ)))^3*(1+Λ a)^d ≤ B₀ := by
    have ha : 0 ≤ 1+Λ (a:ℕ) := by linarith [hΛ (a:ℕ)]
    have hp : (1+Λ (a:ℕ))^(3+d) ≤ (1+L)^(3+d) :=
      pow_le_pow_left₀ ha (add_le_add le_rfl (hΛL a)) _
    have hp' : A*(1+Λ (a:ℕ))^(3+d) ≤ K*(1+L)^(3+d) :=
      mul_le_mul (le_max_left _ _) hp (pow_nonneg ha _) (zero_le_one.trans hK)
    calc
      _ = A*(1+Λ a)^(3+d)*(1+(N:ℝ))^3 := by rw [mul_pow,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp' (by positivity)
  have hfB : B*(1+(N:ℝ))^3 ≤ B₀ := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ hL₁))
  have hi (a : Fin l) : |(Cj a).a v b s i| ≤ M₀ ∧
      |Conn.pd (fun w => (Cj a).M w b s i j) m v| ≤ 4*M₀ ∧
      |Conn.pd (fun w => (Cj a).beta w b s i) m v| ≤ 4*M₀ := by
    let F := (CosetSpatialField.intermediateField hr (zero_lt_one.trans_le (hΛ a)) h₂ h₄ h₆).pullback (G := G) o
    have hB' : Var.Control 3 B₀ F.Y := fun P hP js hjs =>
      (hI hr (hΛ a) h₂ h₄ h₆ o hN P hP js hjs).trans (hiB a)
    obtain ⟨ha,hM,hβ⟩ := cdfSampledLayerConnection_auxiliary_le F (cosetSpatialPair r)
      (cosetSpatialPair_smul r) (cosetSpatialPair_abs_le r) (hδ (a+1)) (futureScales δ ρ l (a+1))
      (futureScales_pos δ ρ l (a+1) hδ hρ) (futureScales_window a.isLt hδ ht) δ hδ a
      (cdf_window a.isLt.le hδ hρ ht) hB₀ hB' (hUI a) hv hb s i j m
    exact ⟨ha.trans (hmon a),hM.trans (by gcongr; exact hmon a),hβ.trans (by gcongr; exact hmon a)⟩
  have hf : |Cf.a v b s i| ≤ M₀ ∧
      |Conn.pd (fun w => Cf.M w b s i j) m v| ≤ 4*M₀ ∧
      |Conn.pd (fun w => Cf.beta w b s i) m v| ≤ 4*M₀ := by
    let F := (CosetSpatialField.terminalField (G := G) hr h₂).pullback o
    have hB' : Var.Control 3 B₀ F.Y := fun P hP js hjs =>
      (hF hr h₂ h₄ o hN P hP js hjs).trans hfB
    have hPair (i j : X) : |terminalPair i j| ≤ 1 := by unfold terminalPair; split <;> norm_num
    have hsize : ([] : List ℝ).sum+ρ ≤ 1/4 := by
      have h := Finset.sum_nonneg (s := Finset.range (l+1)) (fun i _ => (hδ i).le)
      simp only [List.sum_nil,zero_add]
      linarith
    obtain ⟨ha,hM,hβ⟩ := cdfSampledLayerConnection_auxiliary_le F terminalPair terminalPair_smul hPair hρ
      [] (by simp) hsize δ hδ l (cdf_window le_rfl hδ hρ ht) hB₀ hB' hUF hv hb s i j m
    exact ⟨ha.trans (hmon l),hM.trans (by gcongr; exact hmon l),hβ.trans (by gcongr; exact hmon l)⟩
  let w := fun a : Option (Fin l) => τ*(a.elim W (fun _ => n))
  let T := fun a : Option (Fin l) => a.elim Cf Cj
  have h := Conn.weighted_auxiliary_le T w (fun _ => M₀) hb v s i j m (fun a => by cases a; exact hf; exact hi _)
  have he : (∑ a : Option (Fin l), |w a| *M₀) =
      C*(1+L)^(2*(3+d))*(1+(N:ℝ))^6*D^3*U*(|τ| *((l:ℝ)*|n|+|W|)) := by
    rw [Fintype.sum_option]
    simp only [w,Option.elim,abs_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hp : (1+L)^(2*(3+d)) = ((1+L)^(3+d))^2 := by rw [Nat.mul_comm,pow_mul]
    rw [hp]
    dsimp only [M₀,B₀,C]
    ring
  rw [he] at h
  exact h

end Bost.LocallyCompact
