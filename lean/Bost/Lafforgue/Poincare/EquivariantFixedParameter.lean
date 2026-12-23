module

public import Bost.Lafforgue.Poincare.EquivariantApprox
public import Bost.Lafforgue.Poincare.EquivariantTestApprox
public import Bost.Lafforgue.Poincare.EquivariantThetaGraph

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def thetaTest (α : ℝ) (a : ℂ × (V → Lam V)) : ℂ × (V → Lam V) :=
  (a.1,thetaRaw α a.2)

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaTest_isTest (α : ℝ) {a : ℂ × (V → Lam V)} (ha : C.IsTestF a.2) :
    C.IsTestF (thetaTest α a).2 := by
  have h := (C.isTestF_iff_contDiff_hasCompactSupport _).1 ha
  apply (C.isTestF_iff_contDiff_hasCompactSupport _).2
  constructor
  · change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (thetaRaw α a.2)
    have hα : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : V => Real.exp (-(α*rhoP x))) :=
      ((contDiff_const.mul (contDiff_rhoP (V := V))).neg).exp
    exact (Complex.ofRealCLM.contDiff.comp hα).smul h.1
  · exact h.2.mono fun x hx hz => hx (by simp [thetaTest,thetaRaw,hz])

theorem thetaRaw_pairing (α : ℝ) (b : V → Lam V) (f : C.Amb) :
    C.pairing b (C.thetaAmb α f) = C.pairing (thetaRaw α b) f := by
  unfold pairing
  apply integral_congr_ae
  filter_upwards [C.th_coe_thetaAmb α f] with x hx
  rw [hx]
  simp only [thetaRaw,Lam.bil_smul_left,Lam.bil_smul_right]

theorem thetaOut_finRank {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i, C.IsTestF (a i).2)
    (F : (ℂ × C.wLp (t+α) p) →L[ℂ] (ℂ × C.wLp (t+α) p))
    (hF : ∀ x, C.hatEmbed (t+α) p (F x) = C.finRankOp a b (C.hatEmbed (t+α) p x))
    (x : ℂ × C.wLp t p) :
    C.hatEmbed t p ((C.thetaOutOp t α p).comp (F.comp (C.thetaInOp t α p)) x) =
      C.finRankOp (fun i => thetaTest α (a i)) (fun i => thetaTest (-α) (b i)) (C.hatEmbed t p x) := by
  let y := F (C.thetaInOp t α p x)
  have hy := hF (C.thetaInOp t α p x)
  have hCoeff (i : Fin N) :
      (b i).1*(C.thetaInOp t α p x).1+C.pairing (b i).2 ((C.thetaInOp t α p x).2 : C.Amb) =
        (b i).1*x.1+C.pairing (thetaRaw (-α) (b i).2) (x.2 : C.Amb) := by
    rw [C.thetaInOp_fst,C.thetaInOp_amb,C.thetaRaw_pairing]
  apply Prod.ext
  · change (C.thetaOutOp t α p y).1 = _
    rw [C.thetaOutOp_fst,show y.1 = (C.finRankOp a b (C.hatEmbed (t+α) p (C.thetaInOp t α p x))).1 from congrArg Prod.fst hy]
    simp only [finRankOp,hatEmbed_apply,thetaTest,hCoeff]
  · change ((C.thetaOutOp t α p y).2 : C.Amb) = _
    rw [C.thetaOutOp_amb,show (y.2 : C.Amb) = (C.finRankOp a b (C.hatEmbed (t+α) p (C.thetaInOp t α p x))).2 from congrArg Prod.snd hy]
    simp only [finRankOp,hatEmbed_apply,thetaTest,hCoeff]
    have hsum (s : Finset (Fin N)) : C.thetaAmb α (∑ i ∈ s, ((b i).1*x.1+C.pairing (thetaRaw (-α) (b i).2) x.2) • C.ambOf (a i).2) =
        ∑ i ∈ s, ((b i).1*x.1+C.pairing (thetaRaw (-α) (b i).2) x.2) • C.ambOf (thetaRaw α (a i).2) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [C.th_thetaAmb_zero]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi,C.th_thetaAmb_add,C.th_thetaAmb_smul,ih]
        have hai : AEStronglyMeasurable (a i).2 C.vol := ((C.isTestF_iff_contDiff_hasCompactSupport _).1 (ha i)).1.continuous.aestronglyMeasurable
        rw [C.thetaAmb_ambOf_raw α hai]
    exact hsum Finset.univ

theorem hatJAResidual_amb {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q)
    (x : ℂ × C.wLp t p) :
    C.hatEmbed t p (C.hatJAResidualOp hz g x) =
      C.conjOp (C.JAAmb α) g (C.hatEmbed t p x)-C.JAAmb α (C.hatEmbed t p x) := by
  have hJ (y : ℂ × C.wLp t p) : C.hatEmbed t p (C.JAop t α p y) = C.JAAmb α (C.hatEmbed t p y) :=
    Prod.ext (C.JAop_apply hz y).1 (C.JAop_apply hz y).2
  have hA (r : Q) (y : ℂ × C.wLp t p) :
      C.hatEmbed t p (C.hatActOp t p hz.1 r y) = (y.1,C.actAmb r y.2) :=
    Prod.ext (C.hatActOp_fst hz.1 r y) (C.hatActOp_amb hz.1 r y)
  unfold hatJAResidualOp
  rw [sub_apply,map_sub,hJ]
  simp only [comp_apply]
  rw [hA]
  have hi := hJ (C.hatActOp t p hz.1 g⁻¹ x)
  rw [hA] at hi
  exact congrArg (fun v : ℂ × C.Amb => (v.1,C.actAmb g v.2)-C.JAAmb α (C.hatEmbed t p x)) hi

theorem JA_equivariantApprox_fixedParameter {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p)
    (g : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (a b : Fin N → ℂ × (V → Lam V)), (∀ i, C.IsTestF (a i).2 ∧ C.IsTestF (b i).2) ∧
      C.EquivariantApproxAt t p (C.EhatA t α p) (C.JAAmb α) g ε a b := by
  let I := C.thetaInOp t α p
  let O := C.thetaOutOp t α p
  let S := C.weightedResidualOp hz.2.2 α g
  let B := C.weightedResidualDefect hz.2.2 α g
  let δ := ε/((‖O‖+1)*(‖I‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,a,b,F,E,hab,hF,hS,hE,hG⟩ := C.compactAnticommutator_testApprox hz.2.2 S B
    (C.weightedResidual_graph hz.2.2 α g) (C.weightedResidual_compact hz.2.2 α g)
    (C.weightedResidualDefect_compact hz.2.2 α g) δ hδ
  refine ⟨N,fun i => thetaTest α (a i),fun i => thetaTest (-α) (b i),
    fun i => ⟨C.thetaTest_isTest _ (hab i).1,C.thetaTest_isTest _ (hab i).2⟩,?_⟩
  have hn (T : (ℂ × C.wLp (t+α) p) →L[ℂ] (ℂ × C.wLp (t+α) p)) (hT : ‖T‖ ≤ δ) :
      ‖O.comp (T.comp I)‖ ≤ ε := by
    calc _ ≤ ‖O‖*‖T.comp I‖ := opNorm_comp_le _ _
      _ ≤ ‖O‖*(‖T‖*‖I‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (‖O‖+1)*(δ*(‖I‖+1)) := mul_le_mul (by linarith) (mul_le_mul hT (by linarith) (norm_nonneg I) hδ.le) (by positivity) (by positivity)
      _ = ε := by dsimp [δ]; field_simp
  apply C.equivariantApproxAt_of_operators (O.comp ((S-F).comp I)) (O.comp (E.comp I))
    (AnticommutatorOn.transport C.thetaInGraph C.thetaOutGraph hG) (hn _ hS) (hn _ hE)
  intro x
  have he : O.comp ((S-F).comp I) = C.hatJAResidualOp hz g - O.comp (F.comp I) := by
    rw [C.hatJAResidual_eq hz g]
    apply ContinuousLinearMap.ext
    intro y
    change O (S (I y)-F (I y)) = O (S (I y))-O (F (I y))
    rw [map_sub]
  rw [he,sub_apply,map_sub,C.hatJAResidual_amb hz g,C.thetaOut_finRank a b (fun i => (hab i).1) F hF]

end Chart

end Bost.Lafforgue
