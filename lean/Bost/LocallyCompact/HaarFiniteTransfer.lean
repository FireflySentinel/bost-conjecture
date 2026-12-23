module

public import Bost.LocallyCompact.HaarTerminalCutoff

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A X ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]

local notation "D" => Matrix ι ι (BanachUnitization 𝕜 (HaarCrossedProduct α μ))
local notation "I" => Set.Icc (0:ℝ) 1

local instance : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _

theorem exists_finiteTerminalTransfer (score : ι → ℝ) (z : ι → ProbabilityPosition X)
    {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) (hz : ∀ i, (Function.support (z i)).ncard ≤ m)
    {e f : D} (he : Propagates z 0 e) (hf : Propagates z 0 f)
    (R S : C(I,D)) (b : ℕ) (P : D) (hP : P*P=P)
    (hE : ∀ t, let E := relativeIndex e f (R t) (S t); 4*‖E-E*E‖ < 1)
    (hdata :
      let E₁ := relativeIndex e f (R ⟨1,by norm_num⟩) (S ⟨1,by norm_num⟩)
      let E₀ := relativeIndex e f (R ⟨0,by norm_num⟩) (S ⟨0,by norm_num⟩)
      let Ecut := relativeIndex e f (terminalCut score z ε (R ⟨1,by norm_num⟩))
        (terminalCut score z ε (S ⟨1,by norm_num⟩))
      let v := finiteCorrection Ecut b
      4*‖Ecut-Ecut*Ecut‖ < 1 ∧
      4*(max ‖v-v*v‖ ‖Ecut-Ecut*Ecut‖ + ‖v-Ecut‖^2/4) < 1 ∧
      4*(max ‖Ecut-Ecut*Ecut‖ ‖E₁-E₁*E₁‖ + ‖Ecut-E₁‖^2/4) < 1 ∧
      4*(max ‖E₀-E₀*E₀‖ ‖P-P*P‖ + ‖E₀-P‖^2/4) < 1) :
    let Ecut := relativeIndex e f (terminalCut score z ε (R ⟨1,by norm_num⟩))
      (terminalCut score z ε (S ⟨1,by norm_num⟩))
    let v := finiteCorrection Ecut b
    Propagates z ((↑(2*b+1 : ℕ):ℝ)*(2*Real.sqrt (2*m : ℝ)*ε)) v ∧
      ‖idemFix Ecut-v‖ ≤ (2*‖Ecut‖+‖(1:D)‖) *
          ((4*‖Ecut-Ecut*Ecut‖)^(b+1)/(1-4*‖Ecut-Ecut*Ecut‖)) ∧
      ∃ H : C(I,D), (∀ t, H t*H t=H t) ∧
        H ⟨0,by norm_num⟩ = idemFix v ∧ H ⟨1,by norm_num⟩ = P := by
  dsimp only at hdata ⊢
  obtain ⟨hsmall,hterminal,hcut,hflat⟩ := hdata
  refine ⟨propagates_correctedTerminalIndex score z hε m hz he hf _ _ b,
    norm_idemFix_sub_finiteCorrection hsmall b, ?_⟩
  let E : C(I,D) := ⟨fun t => relativeIndex e f (R t) (S t), by
    unfold relativeIndex
    fun_prop⟩
  exact correctedFamily_path E hE hP hterminal hcut hflat

end Bost.LocallyCompact.HaarCrossedProduct
