module

public import Bost.KK.BottDirac.Spinor
public import Bost.KK.BottDirac.RealCore
public import Bost.KK.BottDirac.SpinorResolvent

@[expose] public section
noncomputable section
open scoped SchwartzMap InnerProductSpace
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottClifford

namespace Bost.KK.BottDirac

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type) [RCLike 𝕜]

abbrev SpinSC := Spin → SCR 𝕜

def spinEmbed (u : SpinSC 𝕜) : HS 𝕜 := WithLp.toLp 2 (fun i => (u i).toLp 2)

theorem spinEmbed_apply (u : SpinSC 𝕜) (i : Spin) : spinEmbed 𝕜 u i = (u i).toLp 2 := rfl

def spinLap (a : ℝ) (u : SpinSC 𝕜) : SpinSC 𝕜 := fun i => lapShiftR 𝕜 a (u i)

def spinDeriv (u : SpinSC 𝕜) : SpinSC 𝕜 := fun i => ∑ j, ∑ k, D 𝕜 j i k • derivR 𝕜 j (u k)

theorem spinEmbed_lap_dense (a : ℝ) (ha : 0 < a) : DenseRange (fun u : SpinSC 𝕜 => spinEmbed 𝕜 (spinLap 𝕜 a u)) := by
  have h := DenseRange.piMap (fun _ : Spin => dense_lapShiftR 𝕜 a ha)
  exact (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Spin => EucL2 𝕜)).symm.surjective.denseRange.comp h (PiLp.continuous_toLp _ _)

theorem Q_spinLap (a : ℝ) (ha : 0 < a) (u : SpinSC 𝕜) : Q 𝕜 a ha (spinEmbed 𝕜 (spinLap 𝕜 a u)) = spinEmbed 𝕜 u := by
  apply PiLp.ext
  intro i
  rw [Q,tensorMat_one_apply]
  exact qCoord_lapShift 𝕜 a ha (u i)

theorem R_spinLap (a : ℝ) (ha : 0 < a) (u : SpinSC 𝕜) : R 𝕜 a ha (spinEmbed 𝕜 (spinLap 𝕜 a u)) = spinEmbed 𝕜 (spinDeriv 𝕜 u) := by
  apply PiLp.ext
  intro i
  unfold R
  rw [sum_apply]
  change (PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Spin => EucL2 𝕜) i) (∑ j, tensorMat 𝕜 (D 𝕜 j) (rCoord 𝕜 a ha j) (spinEmbed 𝕜 (spinLap 𝕜 a u))) = _
  rw [map_sum]
  change ∑ j, tensorMat 𝕜 (D 𝕜 j) (rCoord 𝕜 a ha j) (spinEmbed 𝕜 (spinLap 𝕜 a u)) i = _
  simp_rw [tensorMat_apply]
  simp only [spinEmbed_apply,spinLap,spinDeriv,rCoord_lapShift]
  change _ = (SchwartzMap.toLpCLM 𝕜 𝕜 2 volume) (∑ j, ∑ k, D 𝕜 j i k • derivR 𝕜 j (u k))
  simp_rw [map_sum,map_smul]
  rfl

theorem R_spinDeriv (a : ℝ) (ha : 0 < a) (u : SpinSC 𝕜) : R 𝕜 a ha (spinEmbed 𝕜 (spinDeriv 𝕜 u)) = (1 - ((a^2:ℝ):𝕜) • Q 𝕜 a ha) (spinEmbed 𝕜 u) := by
  rw [← R_spinLap 𝕜 a ha u]
  change (R 𝕜 a ha * R 𝕜 a ha) (spinEmbed 𝕜 (spinLap 𝕜 a u)) = _
  rw [R_square_formula,sub_apply,smul_apply]
  change Q 𝕜 a ha (spinEmbed 𝕜 (spinLap 𝕜 a u)) - ((a^2:ℝ):𝕜) • Q 𝕜 a ha (Q 𝕜 a ha (spinEmbed 𝕜 (spinLap 𝕜 a u))) = _
  rw [Q_spinLap]
  rfl

end Bost.KK.BottDirac
