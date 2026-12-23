module
public import Bost.KK.BottDirac.SpinorCore
@[expose] public section
noncomputable section
open Set ContinuousLinearMap
open scoped InnerProductSpace
namespace Bost.KK.BottDirac
open BottClifford
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false

theorem qCoord_rCoord_commute (a : ℝ) (ha : 0<a) (j : Fin 8) :
    Commute (qCoord 𝕜 a ha) (rCoord 𝕜 a ha j) := by
  ext1 x
  apply front_injective 𝕜
  change front 𝕜 (qCoord 𝕜 a ha (rCoord 𝕜 a ha j x)) =
    front 𝕜 (rCoord 𝕜 a ha j (qCoord 𝕜 a ha x))
  rw [qCoord_front,rCoord_front,rCoord_front,qCoord_front]
  have h : qOp a ha * rOp a ha j = rOp a ha j*qOp a ha := by
    rw [qOp,rOp,← multiplier_mul,← multiplier_mul,mul_comm]
  exact DFunLike.congr_fun h (front 𝕜 x)

theorem Q_R_commute (a : ℝ) (ha : 0<a) : Commute (Q 𝕜 a ha) (R 𝕜 a ha) := by
  change Q 𝕜 a ha * R 𝕜 a ha = R 𝕜 a ha * Q 𝕜 a ha
  rw [R,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Q,tensorMat_mul,tensorMat_mul,one_mul,mul_one,(qCoord_rCoord_commute 𝕜 a ha j).eq]

def spinGraph : Set (HS 𝕜 × HS 𝕜) :=
  range fun u : SpinSC 𝕜 => (spinEmbed 𝕜 u,spinEmbed 𝕜 (spinDeriv 𝕜 u))

theorem Q_dense (a : ℝ) (ha : 0<a) : DenseRange (Q 𝕜 a ha) := by
  apply (spinEmbed_lap_dense 𝕜 a ha).mono
  rintro _ ⟨u,rfl⟩
  exact ⟨spinEmbed 𝕜 (spinLap 𝕜 a (spinLap 𝕜 a u)),Q_spinLap 𝕜 a ha (spinLap 𝕜 a u)⟩

theorem QR_mem_spinGraph_closure (a : ℝ) (ha : 0<a) (x : HS 𝕜) :
    (Q 𝕜 a ha x,R 𝕜 a ha x) ∈ closure (spinGraph 𝕜) := by
  let F := (Q 𝕜 a ha).prod (R 𝕜 a ha)
  apply closure_minimal (s:=range fun u : SpinSC 𝕜 => spinEmbed 𝕜 (spinLap 𝕜 a u))
    (t:=F ⁻¹' closure (spinGraph 𝕜)) _ (isClosed_closure.preimage F.continuous) (spinEmbed_lap_dense 𝕜 a ha x)
  rintro _ ⟨u,rfl⟩
  apply subset_closure
  change (Q 𝕜 a ha (spinEmbed 𝕜 (spinLap 𝕜 a u)),R 𝕜 a ha (spinEmbed 𝕜 (spinLap 𝕜 a u))) ∈ spinGraph 𝕜
  rw [Q_spinLap,R_spinLap]
  exact ⟨u,rfl⟩

theorem RB_mem_spinGraph_closure (a : ℝ) (ha : 0<a) (x : HS 𝕜) :
    (R 𝕜 a ha x,((1 : SOp 𝕜)-((a^2:ℝ):𝕜) • Q 𝕜 a ha) x) ∈ closure (spinGraph 𝕜) := by
  let F := (R 𝕜 a ha).prod (1-((a^2:ℝ):𝕜) • Q 𝕜 a ha)
  apply closure_minimal (s:=range (Q 𝕜 a ha)) (t:=F ⁻¹' closure (spinGraph 𝕜)) _
    (isClosed_closure.preimage F.continuous) (Q_dense 𝕜 a ha x)
  rintro _ ⟨y,rfl⟩
  have h := QR_mem_spinGraph_closure 𝕜 a ha (R 𝕜 a ha y)
  change (R 𝕜 a ha (Q 𝕜 a ha y),((1:SOp 𝕜)-((a^2:ℝ):𝕜) • Q 𝕜 a ha) (Q 𝕜 a ha y)) ∈ closure (spinGraph 𝕜)
  have hcomm := DFunLike.congr_fun (Q_R_commute 𝕜 a ha).eq y
  have hs := DFunLike.congr_fun (R_square_formula 𝕜 a ha) y
  change Q 𝕜 a ha (R 𝕜 a ha y) = R 𝕜 a ha (Q 𝕜 a ha y) at hcomm
  simp only [mul_apply_eq_comp,sub_apply,smul_apply] at hs
  simp only [sub_apply,one_apply_eq_self,smul_apply]
  rw [← hcomm,← hs]
  exact h

def signedSpinGraph (s : 𝕜) : Set (HS 𝕜 × HS 𝕜) :=
  range fun u : SpinSC 𝕜 => (spinEmbed 𝕜 u,s • spinEmbed 𝕜 (spinDeriv 𝕜 u))

theorem signedSpinGraph_closure (s : 𝕜) (p : HS 𝕜 × HS 𝕜)
    (hp : p ∈ closure (spinGraph 𝕜)) :
    (p.1,s • p.2) ∈ closure (signedSpinGraph 𝕜 s) := by
  let F : HS 𝕜 × HS 𝕜 → HS 𝕜 × HS 𝕜 := fun p => (p.1,s • p.2)
  have hF : Continuous F := continuous_fst.prodMk ((s • (ContinuousLinearMap.snd 𝕜 (HS 𝕜) (HS 𝕜))).continuous)
  change F p ∈ closure (signedSpinGraph 𝕜 s)
  apply map_mem_closure (f:=F) hF hp
  intro x hx
  obtain ⟨u,hu⟩ := hx
  rw [← hu]
  exact ⟨u,rfl⟩

theorem QR_mem_signedSpinGraph_closure (a : ℝ) (ha : 0<a) (s : 𝕜) (x : HS 𝕜) :
    (Q 𝕜 a ha x,s • R 𝕜 a ha x) ∈ closure (signedSpinGraph 𝕜 s) :=
  signedSpinGraph_closure 𝕜 s _ (QR_mem_spinGraph_closure 𝕜 a ha x)

theorem RB_mem_signedSpinGraph_closure (a : ℝ) (ha : 0<a) (s : 𝕜) (hs : s*s=1) (x : HS 𝕜) :
    (s • R 𝕜 a ha x,((1:SOp 𝕜)-((a^2:ℝ):𝕜) • Q 𝕜 a ha) x) ∈ closure (signedSpinGraph 𝕜 s) := by
  have h := signedSpinGraph_closure 𝕜 s _ (RB_mem_spinGraph_closure 𝕜 a ha (s • x))
  simpa only [Prod.fst,Prod.snd,map_smul,smul_smul,hs,one_smul] using h

end Bost.KK.BottDirac
