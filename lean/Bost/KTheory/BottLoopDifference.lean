module

public import Bost.KTheory.IntervalLoopMonomial

@[expose] public noncomputable section
open Matrix Bost.TopK Bost.Spec Bost.KTheory.Toeplitz
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]
local notation "Z" => (N→I)×I
local notation "M" => Matrix ι ι R

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

theorem relative_loop_concat {Y D : Type*} [TopologicalSpace Y] [TopologicalSpace D] {S : Set Y} {d : D}
    (H K : C(I×Y,D)) (he : ∀ z,H (1,z)=K (0,z))
    (hH : ∀ z∈S,∀ s,H (s,z)=d) (hK : ∀ z∈S,∀ s,K (s,z)=d) :
    ∃ J : C(I×Y,D), (∀ z,J (0,z)=H (0,z)) ∧ (∀ z,J (1,z)=K (1,z)) ∧ ∀ z∈S,∀ s,J (s,z)=d := by
  let f := H.comp ⟨fun z=>(0,z),continuous_const.prodMk continuous_id⟩
  let g := H.comp ⟨fun z=>(1,z),continuous_const.prodMk continuous_id⟩
  let h := K.comp ⟨fun z=>(1,z),continuous_const.prodMk continuous_id⟩
  let P : f.Homotopy g := ⟨H,fun _=>rfl,fun _=>rfl⟩
  let Q : g.Homotopy h := ⟨K,fun z=>(he z).symm,fun _=>rfl⟩
  let T := P.trans Q
  refine ⟨T.toContinuousMap,T.apply_zero,T.apply_one,?_⟩
  intro z hz s
  change (P.trans Q) (s,z)=d
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hH z hz _
  · exact hK z hz _

omit [Fintype N] in
theorem difference_loop_surjective {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : (N→I)→{p : Matrix κ κ R // p*p=p})
    (p₀ : {p : Matrix κ κ R // p*p=p}) (hp : Continuous p)
    (hpref : ∀ x∈Cube.boundary N,p x=p₀) :
    ∃ q : Cubes R κ N,
      ∃ J : C(I×Z,(Matrix ((κ⊕κ)⊕(κ⊕κ)) ((κ⊕κ)⊕(κ⊕κ)) R)ˣ),
      (∀ x t,J (0,x,t)=padLoopUnit (κ⊕κ) (padLoopUnit κ
        (matrixMonomial (p x) (exponentialCircleUnit t)*(matrixMonomial p₀ (exponentialCircleUnit t))⁻¹))) ∧
      (∀ x t,J (1,x,t)=clutchDiagUnit (projectionLoopUnit (q x) (cubeCircle t)*
        (projectionLoopUnit (reference R κ) (cubeCircle t))⁻¹) 1) ∧
      (∀ x t,x∈Cube.boundary N ∨ t=0 ∨ t=1 → ∀ s,J (s,x,t)=1) := by
  let D := (Matrix ((κ⊕κ)⊕(κ⊕κ)) ((κ⊕κ)⊕(κ⊕κ)) R)ˣ
  let Q (x : N→I) := differenceProj (p x) p₀
  have hQ : Continuous Q := by
    have h : Continuous (fun x : N→I => (p x).val) := hp.subtype_val
    have hp₀ : Continuous (fun _ : N→I=>p₀.val) := continuous_const
    exact (continuous_difference h hp₀).subtype_mk _
  let q : Cubes R κ N := ⟨⟨Q,hQ⟩,fun x hx=>by
      change differenceProj (p x) p₀=reference R κ
      rw [hpref x hx,differenceProj_self]⟩
  let S : Set Z := {z| z.1∈Cube.boundary N ∨ z.2=0 ∨ z.2=1}
  let T (s : I) := clutchTurnUnit (loopTimeScalar s • (1-p₀.val))
  have hT : Continuous T := (continuous_turnUnit (A:=R) (κ:=κ)).comp (continuous_loopTimeScalar.smul continuous_const)
  have hT0 : T 0=1 := by apply Units.ext; change turn (loopTimeScalar 0 • (1-p₀.val))=1; simp [loopTimeScalar]
  let L (z : Z) := matrixMonomial (p z.1) (exponentialCircleUnit z.2)*(matrixMonomial p₀ (exponentialCircleUnit z.2))⁻¹
  have hL : Continuous L := ((continuous_matrixMonomial (κ:=κ)).comp ((hp.comp continuous_fst).prodMk
    (exponentialCircleUnit_continuous.comp continuous_snd))).mul
    ((continuous_matrixMonomial (κ:=κ)).comp (continuous_const.prodMk (exponentialCircleUnit_continuous.comp continuous_snd))).inv
  let B : C(I×Z,D) := ⟨fun w=>padLoopUnit (κ⊕κ) (T w.1*padLoopUnit κ (L w.2)*(T w.1)⁻¹),by
    have h := hT.comp (continuous_fst : Continuous fun w : I×Z=>w.1)
    have hL' : Continuous (fun w : I×Z=>padLoopUnit κ (L w.2)) := (continuous_padLoopUnit (ι:=κ) (κ:=κ)).comp (hL.comp continuous_snd)
    exact (continuous_padLoopUnit (ι:=κ⊕κ) (κ:=κ⊕κ)).comp ((h.mul hL').mul h.inv)⟩
  have hB0 (z : Z) : B (0,z)=padLoopUnit (κ⊕κ) (padLoopUnit κ (L z)) := by
    change padLoopUnit (κ⊕κ) (T 0*padLoopUnit κ (L z)*(T 0)⁻¹)=_
    rw [hT0,inv_one,one_mul,mul_one]
  have hB1 (z : Z) : B (1,z)=clutchDiagUnit (projectionLoopUnit (q z.1) (exponentialCircleUnit z.2)*
      (projectionLoopUnit (reference R κ) (exponentialCircleUnit z.2))⁻¹) 1 := by
    change padLoopUnit (κ⊕κ) (T 1*padLoopUnit κ (L z)*(T 1)⁻¹)=_
    have ht : T 1=clutchTurnUnit (1-p₀.val) := by dsimp [T]; simp
    rw [ht]
    change clutchDiagUnit _ 1=clutchDiagUnit _ 1
    congr 1
    exact (matrixMonomial_difference_relative (p z.1) p₀ (exponentialCircleUnit z.2)).symm
  have hBS (z : Z) (hz : z∈S) (s : I) : B (s,z)=1 := by
    have hL1 : L z=1 := by
      rcases hz with hz|hz|hz
      · change matrixMonomial (p z.1) _ * (matrixMonomial p₀ _)⁻¹=1
        rw [hpref z.1 hz,mul_inv_cancel]
      · have he : exponentialCircleUnit z.2=1 := by rw [hz]; exact (show bottCircleHomotopy 1 0=exponentialCircleUnit 0 from Units.ext (bottCircleHomotopy_one 0)).symm.trans (bottCircleHomotopy_left 1)
        dsimp [L]; rw [he,matrixMonomial_one,matrixMonomial_one,inv_one,mul_one]
      · have he : exponentialCircleUnit z.2=1 := by rw [hz]; exact (show bottCircleHomotopy 1 1=exponentialCircleUnit 1 from Units.ext (bottCircleHomotopy_one 1)).symm.trans (bottCircleHomotopy_right 1)
        dsimp [L]; rw [he,matrixMonomial_one,matrixMonomial_one,inv_one,mul_one]
    change padLoopUnit (κ⊕κ) (T s*padLoopUnit κ (L z)*(T s)⁻¹)=1
    rw [hL1,padLoopUnit_one,mul_one,mul_inv_cancel,padLoopUnit_one]
  let C : C(I×Z,D) := ⟨fun w=>clutchDiagUnit
      (projectionLoopUnit (q w.2.1) (bottCircleHomotopy (unitInterval.symm w.1) w.2.2)*
      (projectionLoopUnit (reference R κ) (bottCircleHomotopy (unitInterval.symm w.1) w.2.2))⁻¹) 1,by
    have hc := continuous_bottCircleHomotopy.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk (continuous_snd.snd : Continuous (fun w : I×Z=>w.2.2)))
    have hq := continuous_projectionLoopUnit.comp ((q.val.continuous.comp continuous_snd.fst).prodMk hc)
    have hr := (continuous_projectionLoopUnit (A:=R) (W:=κ)).comp ((continuous_const : Continuous fun _ : I×Z=>reference R κ).prodMk hc)
    exact continuous_diagUnit.comp ((hq.mul hr.inv).prodMk continuous_const)⟩
  have hC0 (z : Z) : C (0,z)=B (1,z) := by
    rw [hB1]
    change clutchDiagUnit (projectionLoopUnit (q z.1) (bottCircleHomotopy (unitInterval.symm 0) z.2)*_) 1=_
    rw [unitInterval.symm_zero,show bottCircleHomotopy 1 z.2=exponentialCircleUnit z.2 from Units.ext (bottCircleHomotopy_one z.2)]
  have hC1 (x t) : C (1,x,t)=clutchDiagUnit (projectionLoopUnit (q x) (cubeCircle t)*(projectionLoopUnit (reference R κ) (cubeCircle t))⁻¹) 1 := by
    change clutchDiagUnit (projectionLoopUnit (q x) (bottCircleHomotopy (unitInterval.symm 1) t)*_) 1=_
    rw [unitInterval.symm_one,show bottCircleHomotopy 0 t=cubeCircle t from Units.ext (bottCircleHomotopy_zero t)]
  have hCS (z : Z) (hz : z∈S) (s : I) : C (s,z)=1 := by
    change padLoopUnit (κ⊕κ) (projectionLoopUnit (q z.1) (bottCircleHomotopy (unitInterval.symm s) z.2)*_) =1
    rcases hz with hz|hz|hz
    · have hq : q z.1=reference R κ := q.property _ hz
      rw [hq,mul_inv_cancel,padLoopUnit_one]
    · rw [hz,bottCircleHomotopy_left]
      have he (p : Proj R κ) : projectionLoopUnit p 1=1 := matrixMonomial_one ⟨p.val,p.property⟩
      rw [he,he,inv_one,mul_one,padLoopUnit_one]
    · rw [hz,bottCircleHomotopy_right]
      have he (p : Proj R κ) : projectionLoopUnit p 1=1 := matrixMonomial_one ⟨p.val,p.property⟩
      rw [he,he,inv_one,mul_one,padLoopUnit_one]
  obtain ⟨J,hJ0,hJ1,hJside⟩ := relative_loop_concat B C (fun z=>(hC0 z).symm) hBS hCS
  exact ⟨q,J,fun x t=>(hJ0 (x,t)).trans (hB0 (x,t)),fun x t=>(hJ1 (x,t)).trans (hC1 x t),fun x t h s=>hJside (x,t) h s⟩


end Bost.KTheory
