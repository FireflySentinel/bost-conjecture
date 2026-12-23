module

public import Bost.Almost.DeRhamCorrectedContraction
public import Bost.Almost.DeRhamFieldCorrected
public import Bost.Almost.DeRhamGraphRegularization
public import Bost.Almost.GraphLengthChange
public import Bost.Almost.UnaugmentedUnit

@[expose] public noncomputable section

open ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped ENNReal

namespace Bost.Lafforgue

theorem add_ofReal_zero_smul {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : M) :
    a + ((0:ℝ):ℂ) • b = a := by
  rw [Complex.ofReal_zero,zero_smul,add_zero]

namespace Chart


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "X" => C.wLp s p
local notation "D" => C.Edom s p
local notation "d" => C.deRhamRightGraphDifferential (s := s) (p := p)
local notation "j" => C.deRhamHomotopyRight (s := s) (p := p)
local instance : CompleteSpace (C.Edom s p) :=
  (C.testGraph s p).isClosed_topologicalClosure.completeSpace_coe

variable (hp : p ≠ ∞) (n : ℕ)
    (hG : ‖((0/(n:ℝ):ℝ):ℂ) • C.rhoWedgeGraph (t := s) (p := p)*C.localKGraph (s := s) hp‖ < 1)

private theorem deRhamCorrectionGraph_zero (h1 : 1 < p) (x : D) :
    (C.deRhamCorrectionGraph (t := s) (p := p) hp 0 n hG).val x = x := by
  have h0 : ((0/(n:ℝ):ℝ):ℂ) = 0 := by rw [zero_div,Complex.ofReal_zero]
  have hA : ‖((0/(n:ℝ):ℝ):ℂ) • C.rhoWedgeOp s p*C.KOp (s := s) hp‖ < 1 := by
    rw [show ((0/(n:ℝ):ℝ):ℂ) • C.rhoWedgeOp s p = 0 from by rw [h0]; exact ContinuousLinearMap.ext fun w => zero_smul ℂ (C.rhoWedgeOp s p w),
      zero_mul,norm_zero]
    exact one_pos
  have hStep (z : X) : (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (0/(n:ℝ)) hA).val z = z := by
    unfold deRhamCorrectionAmbientStep
    rw [differentialStepUnit_val,
      show ((0/(n:ℝ):ℝ):ℂ) • C.rhoWedgeOp s p = 0 from by rw [h0]; exact ContinuousLinearMap.ext fun w => zero_smul ℂ (C.rhoWedgeOp s p w),
      zero_mul,add_zero]
    rfl
  have h (m : ℕ) : ∀ z : X, (orderedStepUnits
      (fun _ => C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (0/(n:ℝ)) hA) m).val z = z := by
    induction m with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      exact (congrArg (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (0/(n:ℝ)) hA).val
        (ih z)).trans (hStep z)
  apply C.Edom_first_injective_all h1 hp
  refine (C.deRhamCorrection_first hp 0 n hG hA x).trans ?_
  exact h n x.val.1

private theorem deRhamCorrectionGraph_zero_inv (h1 : 1 < p) (x : D) :
    (C.deRhamCorrectionGraph (t := s) (p := p) hp 0 n hG)⁻¹.val x = x := by
  conv_lhs => rw [← C.deRhamCorrectionGraph_zero hp n hG h1 x]
  exact (unitCLE (C.deRhamCorrectionGraph (t := s) (p := p) hp 0 n hG)).symm_apply_apply x

theorem deRhamCorrectedD_zero (hs : C.region s p) :
    C.deRhamCorrectedD (t := s) (p := p) hp 0 n hG=d := by
  apply ContinuousLinearMap.ext
  intro x
  have h : C.deRhamCorrectedD (t := s) (p := p) hp 0 n hG x =
      (C.deRhamCorrectionGraph (t := s) (p := p) hp 0 n hG)⁻¹.val
        (C.thetaGraphDifferential (t := s) (p := p) 0
          ((C.deRhamCorrectionGraph (t := s) (p := p) hp 0 n hG).val x)) := by
    unfold deRhamCorrectedD
    with_unfolding_all rfl
  refine h.trans ?_
  refine (congrArg (fun y => (C.deRhamCorrectionGraph (t := s) (p := p) hp 0 n hG)⁻¹.val
    (C.thetaGraphDifferential (t := s) (p := p) 0 y))
      (C.deRhamCorrectionGraph_zero hp n hG hs.1 x)).trans ?_
  refine (C.deRhamCorrectionGraph_zero_inv hp n hG hs.1 _).trans ?_
  have hf := DFunLike.congr_fun (C.thetaGraphDifferential_formula (t := s) (p := p) hs.1 hp 0) x
  refine hf.trans ?_
  exact add_ofReal_zero_smul _ _

theorem deRhamCorrectedJ_zero (hz : C.regionA s 0 p) :
    C.deRhamCorrectedJ (t := s) (p := p) hp 0 n hG hz=
      C.deRhamRightContraction (C.region_of_regionA_zero hz) := by
  let hs := C.region_of_regionA_zero hz
  apply ContinuousLinearMap.ext
  intro x
  refine (C.deRhamCorrectedJ_apply hp 0 n hG hz x).trans ?_
  refine (congrArg (fun y => (C.deRhamCorrectionGraph (t := s) (p := p) hp 0 n hG)⁻¹.val
    (C.deRhamThetaJ 0 hz y)) (C.deRhamCorrectionGraph_zero hp n hG hs.1 x)).trans ?_
  refine (C.deRhamCorrectionGraph_zero_inv hp n hG hs.1 _).trans ?_
  apply C.Edom_first_injective_all hs.1 hp
  change (C.deRhamThetaJ 0 hz x).val.1 =
    (C.deRhamRightContraction (C.region_of_regionA_zero hz) x).val.1
  rw [C.deRhamThetaJ_first 0 hz,C.deRhamRightContraction_val hs x]
  change (C.JAop s 0 p (0,x.val.1)).2=(C.Jop s p (0,x.val.1)).2
  rw [C.JAop_zero_eq_Jop hs]

variable {hp n hG} (hs : C.region s p)

theorem deRhamHomotopyRight_one : j (C.oneW hs)=0 := by
  have hJ : C.Jop s p (1,0)=0 := by
    have he : C.JAmb ((1:ℂ),(0 : C.Amb))=C.JAmb (0,0) := by
      simp only [JAmb,C.Jraw_eq]
    apply C.hatEmbed_injective s p
    calc
      _ = C.JAmb (1,0) := Prod.ext (C.Jop_apply hs (1,0)).1 (C.Jop_apply hs (1,0)).2
      _ = C.JAmb (0,0) := he
      _ = C.hatEmbed s p (C.Jop s p (0,0)) :=
        (Prod.ext (C.Jop_apply hs (0,0)).1 (C.Jop_apply hs (0,0)).2).symm
      _ = _ := congrArg (C.hatEmbed s p) (map_zero (C.Jop s p))
  have hx : ((1,0),(0,C.oneW hs)) ∈ C.Ehat s p :=
    (C.mem_Ehat_iff hs _).mpr ⟨rfl,by rw [one_smul,sub_self,Prod.mk_zero_zero]; exact (C.Edom s p).zero_mem⟩
  have h := ((C.mem_Ehat_iff hs _).mp (C.Jop_mem_Ehat hs _ hx)).2
  rw [hJ] at h
  change ((0 : X),0-j (C.oneW hs)-(0:ℂ) • C.oneW hs) ∈ C.Edom s p at h
  rw [zero_sub,zero_smul,sub_zero] at h
  exact neg_eq_zero.mp (C.Edom_vertical_zero hs _ h)

end Chart

end Bost.Lafforgue
