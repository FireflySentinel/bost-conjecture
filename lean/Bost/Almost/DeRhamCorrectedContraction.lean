module
public import Bost.Almost.DeRhamCorrectedCycleD
public import Bost.Almost.DeRhamRightJGraph
public import Bost.Almost.DeRhamCorrectedGraphDefect
@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue

theorem unitConj_square {R : Type*} [Ring R] (U : Rˣ) (A : R) (h : A*A=0) :
    (U⁻¹.val*A*U.val)*(U⁻¹.val*A*U.val)=0 := by
  calc
    _ = U⁻¹.val*A*(U.val*U⁻¹.val)*A*U.val := by noncomm_ring
    _ = _ := by rw [U.mul_inv,mul_one,mul_assoc U⁻¹.val A A,h,mul_zero,zero_mul]

theorem unitConj_chain {R : Type*} [Ring R] (U : Rˣ) (D J P : R) (h : D*J+J*D=1-P) :
    (U⁻¹.val*D*U.val)*(U⁻¹.val*J*U.val)+(U⁻¹.val*J*U.val)*(U⁻¹.val*D*U.val)=1-U⁻¹.val*P*U.val := by
  calc
    _ = U⁻¹.val*D*(U.val*U⁻¹.val)*J*U.val+U⁻¹.val*J*(U.val*U⁻¹.val)*D*U.val := by noncomm_ring
    _ = U⁻¹.val*(D*J+J*D)*U.val := by rw [U.mul_inv,mul_one,mul_one]; noncomm_ring
    _ = _ := by rw [h,mul_sub,mul_one,sub_mul,U.inv_mul]

def scalarRankMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℓ : E →L[ℂ] ℂ) (v : E) : E →L[ℂ] E := ℓ.smulRight v

theorem ne_zero_of_rankOne {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (Q : X →L[ℂ] X) (e : X) (ℓ : X →L[ℂ] ℂ) (he : ℓ e = 1) (h : ∀ x, Q x = ℓ x • e) : Q ≠ 0 := by
  intro hz
  have hev := h e
  rw [hz,zero_apply,he,one_smul] at hev
  exact one_ne_zero (he.symm.trans (by rw [← hev,map_zero]))

theorem conjugate_rankOne {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (U : X ≃L[ℂ] Z) (P : Z →L[ℂ] Z) (Q : X →L[ℂ] X)
    (hQ : ∀ x, Q x = U.symm (P (U x))) (f : Z →L[ℂ] ℂ) (v : Z) (hv : f v = 1) (hP : ∀ z, P z = f z • v) :
    ∃ (e : X) (ℓ : X →L[ℂ] ℂ), ℓ e = 1 ∧ ∀ x, Q x = ℓ x • e := by
  refine ⟨U.symm v,f.comp U.toContinuousLinearMap,?_,fun x => ?_⟩
  · change f (U (U.symm v)) = 1
    rw [U.apply_symm_apply,hv]
  · rw [hQ,hP,map_smul]
    rfl

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)
    (hz : C.regionA t a p)

local notation "X" => C.Edom t p
local notation "Y" => C.wLp t p
local notation "S" => C.deRhamCorrectionGraph (t := t) (p := p) hp a n hG
local notation "U" => C.deRhamCorrectionAmbient (t := t) (p := p) hp a n hA

def deRhamCorrectedJ : X →L[ℂ] X :=
  (S)⁻¹.val*C.deRhamThetaJ a hz*(S).val

def deRhamCorrectedP : X →L[ℂ] X :=
  (S)⁻¹.val*C.deRhamThetaP a hz*(S).val

theorem deRhamCorrectedJ_apply (x : X) : C.deRhamCorrectedJ hp a n hG hz x =
    (S)⁻¹.val (C.deRhamThetaJ a hz ((S).val x)) := rfl

def deRhamCorrectedJForm : Y →L[ℂ] Y :=
  (U)⁻¹.val*C.deRhamThetaJForm (t := t) (p := p) a*(U).val

def deRhamCorrectedPForm : Y →L[ℂ] Y :=
  (U)⁻¹.val*(scalarRankMap (C.deRhamThetaAugCoeff (t := t) (p := p) a) (C.deRhamThetaOne a hz))*(U).val

theorem deRhamCorrectedD_square :
    C.deRhamCorrectedD (t := t) (p := p) hp a n hG*C.deRhamCorrectedD hp a n hG=0 := by
  unfold deRhamCorrectedD
  exact unitConj_square _ _ (C.thetaGraphDifferential_square a)

theorem deRhamCorrectedJ_chain :
    C.deRhamCorrectedD (t := t) (p := p) hp a n hG*C.deRhamCorrectedJ hp a n hG hz+
      C.deRhamCorrectedJ hp a n hG hz*C.deRhamCorrectedD hp a n hG=1-C.deRhamCorrectedP hp a n hG hz := by
  unfold deRhamCorrectedD deRhamCorrectedJ deRhamCorrectedP
  exact unitConj_chain _ _ _ _ (C.deRhamThetaJ_identity a hz)

private theorem correctionGraphProjection_factor :
    ∃ (e : X) (ℓ : X →L[ℂ] ℂ), ℓ e = 1 ∧
      ∀ x, C.deRhamCorrectedP hp a n hG hz x = ℓ x • e :=
  conjugate_rankOne ((unitCLE S).trans (C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)))
    (C.deRhamRightCohomologyProjection (s := t+a) (p := p) hz.2.2) (C.deRhamCorrectedP hp a n hG hz)
    (fun x => by unfold deRhamCorrectedP deRhamThetaP; rfl)
    ((C.deRhamAugmentationCoefficient (s := t+a) (p := p)).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (C.Edom (t+a) p).subtypeL))
    ⟨(C.oneW hz.2.2,0),C.one_mem_Edom hz.2.2⟩ (C.deRhamCoefficient_one hz.2.2) (fun _ => rfl)

theorem deRhamCorrectedP_rankOne :
    ∃ (e : X) (ℓ : X →L[ℂ] ℂ), ∀ x, C.deRhamCorrectedP hp a n hG hz x = ℓ x • e := by
  obtain ⟨e,ℓ,_,h⟩ := C.correctionGraphProjection_factor hp a n hG hz
  exact ⟨e,ℓ,h⟩

theorem deRhamCorrectedP_ne_zero : C.deRhamCorrectedP hp a n hG hz ≠ 0 := by
  obtain ⟨e,ℓ,he,h⟩ := C.correctionGraphProjection_factor hp a n hG hz
  exact ne_zero_of_rankOne _ e ℓ he h

theorem deRhamCorrectedJ_first (x : X) :
    (C.deRhamCorrectedJ hp a n hG hz x).val.1 = C.deRhamCorrectedJForm (t := t) (p := p) hp a n hA x.val.1 :=
  (C.deRhamCorrection_inv_first hp a n hG hA (C.deRhamThetaJ a hz ((S).val x))).trans
    (congrArg ((U)⁻¹.val) ((C.deRhamThetaJ_first a hz ((S).val x)).trans
      (congrArg (C.deRhamThetaJForm a) (C.deRhamCorrection_first hp a n hG hA x))))

theorem deRhamCorrectedP_first (x : X) :
    (C.deRhamCorrectedP hp a n hG hz x).val.1 = C.deRhamCorrectedPForm hp a n hA hz x.val.1 :=
  (C.deRhamCorrection_inv_first hp a n hG hA (C.deRhamThetaP a hz ((S).val x))).trans
    (congrArg ((U)⁻¹.val) ((C.deRhamThetaP_first a hz ((S).val x)).trans
      (congrArg (fun u => C.deRhamThetaAugCoeff a u • C.deRhamThetaOne a hz)
        (C.deRhamCorrection_first hp a n hG hA x))))

theorem deRhamCorrectedD_val (hp₁ : 1 < p) (hn : n ≠ 0) (x : X) :
    (C.deRhamCorrectedD hp a n hG x).val =
      (x.val.2+C.deRhamCorrectedT hp a n hA x.val.1,
       -C.deRhamCorrectedT hp a n hA (x.val.2+C.deRhamCorrectedT hp a n hA x.val.1)) :=
  correctedDifferential_val (C.Edom t p) (C.deRhamCorrectedD hp a n hG) (C.deRhamCorrectedT hp a n hA)
    (C.deRhamCorrectedD_first hp₁ hp a n hG hA hn) (C.deRhamCorrectedD_square hp a n hG) x

theorem deRhamCorrectedJ_val (hn : n ≠ 0) (x : X) :
    (C.deRhamCorrectedJ hp a n hG hz x).val =
      (C.deRhamCorrectedJForm hp a n hA x.val.1,
       x.val.1-C.deRhamCorrectedJForm hp a n hA (x.val.2+C.deRhamCorrectedT hp a n hA x.val.1)-
         C.deRhamCorrectedPForm hp a n hA hz x.val.1-C.deRhamCorrectedT hp a n hA (C.deRhamCorrectedJForm hp a n hA x.val.1)) := by
  have h := thetaContraction_val_aux (C.Edom t p) (C.deRhamCorrectedD hp a n hG) (C.deRhamCorrectedJ hp a n hG hz)
    (C.deRhamCorrectedT hp a n hA) (C.deRhamCorrectedJForm hp a n hA) (C.deRhamCorrectedP hp a n hG hz)
    (C.deRhamCorrectedD_first hz.2.2.1 hp a n hG hA hn) (C.deRhamCorrectedJ_first hp a n hG hA hz)
    (C.deRhamCorrectedJ_chain hp a n hG hz) x
  exact Prod.ext (C.deRhamCorrectedJ_first hp a n hG hA hz x) (h.trans
    (congrArg (fun u : Y => x.val.1-C.deRhamCorrectedJForm hp a n hA (x.val.2+C.deRhamCorrectedT hp a n hA x.val.1)-
      u-C.deRhamCorrectedT hp a n hA (C.deRhamCorrectedJForm hp a n hA x.val.1))
      (C.deRhamCorrectedP_first hp a n hG hA hz x)))

end Chart
end Bost.Lafforgue
