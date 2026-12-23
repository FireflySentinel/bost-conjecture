module
public import Bost.KK.BottOscillatorActual
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency true

theorem blockQ_symmetric (a : ℝ) (n : Level) (v w : Block 𝕜 n) :
    ⟪blockQ 𝕜 a n v,w⟫_𝕜 = ⟪v,blockQ 𝕜 a n w⟫_𝕜 := by
  change ⟪(a^2+energy n)⁻¹ • v,w⟫_𝕜 = ⟪v,(a^2+energy n)⁻¹ • w⟫_𝕜
  rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),RCLike.real_smul_eq_coe_smul (K:=𝕜)]
  let r : 𝕜 := ((a^2+energy n)⁻¹ : ℝ)
  have hL := inner_smul_left v w r
  have hR := inner_smul_right v w r
  change ⟪r • v,w⟫_𝕜 = ⟪v,r • w⟫_𝕜
  rw [hL,hR]
  change star r * _ = r * _
  have hr : star r = r := by simp [r,RCLike.star_def]
  rw [hr]

theorem blockR_symmetric (a : ℝ) (n : Level) (v w : Block 𝕜 n) :
    ⟪blockR 𝕜 a n v,w⟫_𝕜 = ⟪v,blockR 𝕜 a n w⟫_𝕜 := by
  change ⟪(a^2+energy n)⁻¹ • blockOperator 𝕜 n v,w⟫_𝕜 =
    ⟪v,(a^2+energy n)⁻¹ • blockOperator 𝕜 n w⟫_𝕜
  rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),RCLike.real_smul_eq_coe_smul (K:=𝕜)]
  let r : 𝕜 := ((a^2+energy n)⁻¹ : ℝ)
  have hL := inner_smul_left (blockOperator 𝕜 n v) w r
  have hR := inner_smul_right v (blockOperator 𝕜 n w) r
  change ⟪r • blockOperator 𝕜 n v,w⟫_𝕜 = ⟪v,r • blockOperator 𝕜 n w⟫_𝕜
  rw [hL,hR,blockOperator_selfAdjoint]
  change star r * _ = r * _
  have hr : star r = r := by simp [r,RCLike.star_def]
  rw [hr]

theorem Q_selfAdjoint (a : ℝ) (ha : 0<a) (x y : OscillatorSpace 𝕜) :
    ⟪Q 𝕜 a ha x,y⟫_𝕜 = ⟪x,Q 𝕜 a ha y⟫_𝕜 :=
  blockLift_selfAdjoint 𝕜 (blockQ 𝕜 a) (a^2)⁻¹ (by positivity) (blockQ_norm 𝕜 a ha) (blockQ_symmetric 𝕜 a) x y

theorem R_selfAdjoint (a : ℝ) (ha : 0<a) (x y : OscillatorSpace 𝕜) :
    ⟪R 𝕜 a ha x,y⟫_𝕜 = ⟪x,R 𝕜 a ha y⟫_𝕜 :=
  blockLift_selfAdjoint 𝕜 (blockR 𝕜 a) a⁻¹ (by positivity) (blockR_norm 𝕜 a ha) (blockR_symmetric 𝕜 a) x y

theorem QR_square (a : ℝ) (ha : 0<a) :
    a^2 • (Q 𝕜 a ha * Q 𝕜 a ha) + R 𝕜 a ha * R 𝕜 a ha = Q 𝕜 a ha := by
  ext1 x
  apply lp.ext
  funext n
  change a^2 • Q 𝕜 a ha (Q 𝕜 a ha x) n + R 𝕜 a ha (R 𝕜 a ha x) n = Q 𝕜 a ha x n
  simp only [Q_apply,R_apply,RCLike.real_smul_eq_coe_smul (K:=𝕜),map_smul,
    blockOperator_square,smul_smul,← add_smul]
  congr 1
  have hd : 0 < a^2+energy n := by linarith [energy_nonneg n,sq_pos_of_pos ha]
  push_cast
  exact_mod_cast (show a^2*((a^2+energy n)⁻¹*(a^2+energy n)⁻¹) +
    (a^2+energy n)⁻¹*((a^2+energy n)⁻¹*energy n) = (a^2+energy n)⁻¹ by
      field_simp [hd.ne'])

theorem actualQ_selfAdjoint (a : ℝ) (ha : 0<a) (x y : ActualSpace 𝕜) :
    ⟪actualQ 𝕜 a ha x,y⟫_𝕜 = ⟪x,actualQ 𝕜 a ha y⟫_𝕜 := by
  calc
    _ = ⟪actualEquiv 𝕜 (actualQ 𝕜 a ha x),actualEquiv 𝕜 y⟫_𝕜 := (actualEquiv_inner 𝕜 _ _).symm
    _ = ⟪actualEquiv 𝕜 x,actualEquiv 𝕜 (actualQ 𝕜 a ha y)⟫_𝕜 := by
      simp only [actualQ,actualEquiv_transport,Q_selfAdjoint]
    _ = _ := actualEquiv_inner 𝕜 _ _

theorem actualR_selfAdjoint (a : ℝ) (ha : 0<a) (x y : ActualSpace 𝕜) :
    ⟪actualR 𝕜 a ha x,y⟫_𝕜 = ⟪x,actualR 𝕜 a ha y⟫_𝕜 := by
  calc
    _ = ⟪actualEquiv 𝕜 (actualR 𝕜 a ha x),actualEquiv 𝕜 y⟫_𝕜 := (actualEquiv_inner 𝕜 _ _).symm
    _ = ⟪actualEquiv 𝕜 x,actualEquiv 𝕜 (actualR 𝕜 a ha y)⟫_𝕜 := by
      simp only [actualR,actualEquiv_transport,R_selfAdjoint]
    _ = _ := actualEquiv_inner 𝕜 _ _

theorem actualQR_square (a : ℝ) (ha : 0<a) :
    a^2 • (actualQ 𝕜 a ha * actualQ 𝕜 a ha) + actualR 𝕜 a ha * actualR 𝕜 a ha = actualQ 𝕜 a ha := by
  ext1 x
  apply (actualEquiv 𝕜).injective
  change actualEquiv 𝕜 (a^2 • actualQ 𝕜 a ha (actualQ 𝕜 a ha x) +
    actualR 𝕜 a ha (actualR 𝕜 a ha x)) = actualEquiv 𝕜 (actualQ 𝕜 a ha x)
  simp only [RCLike.real_smul_eq_coe_smul (K:=𝕜),map_add,map_smul,actualQ,actualR,actualEquiv_transport]
  have h := congrArg (fun T : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 => T (actualEquiv 𝕜 x)) (QR_square 𝕜 a ha)
  simpa only [add_apply,smul_apply,mul_apply_eq_comp,comp_apply,RCLike.real_smul_eq_coe_smul (K:=𝕜)] using h

end Bost.KK.BottOscillator
