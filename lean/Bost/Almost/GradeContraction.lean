module

public import Bost.Almost.GradeRaw
public import Bost.Almost.GraphOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem JAmb_grade (c : ℂ) (f : C.Amb)
    (h1 : AEStronglyMeasurable (C.Jraw (-c,(C.lamGradingAmb f : V → Lam V))).2 C.vol)
    (h2 : AEStronglyMeasurable (C.Jraw (c,(f : V → Lam V))).2 C.vol) :
    C.JAmb (-c,C.lamGradingAmb f) = ((C.JAmb (c,f)).1,-C.lamGradingAmb (C.JAmb (c,f)).2) := by
  have hr := C.Jraw_congr_ae (-c) (C.lamGradingAmb_ae f)
  have hg := C.Jraw_grade c (f : V → Lam V)
  apply Prod.ext
  · exact hr.1.trans hg.1
  · change C.ambOf (C.Jraw (-c,(C.lamGradingAmb f : V → Lam V))).2 =
      -C.lamGradingAmb (C.ambOf (C.Jraw (c,(f : V → Lam V))).2)
    apply AEEqFun.ext
    filter_upwards [C.pt_coe_ambOf h1,C.pt_coe_ambOf h2,hr.2,
      C.lamGradingAmb_ae (C.ambOf (C.Jraw (c,(f : V → Lam V))).2),
      AEEqFun.coeFn_neg (C.lamGradingAmb (C.ambOf (C.Jraw (c,(f : V → Lam V))).2))] with x h1x h2x hrx hgx hnx
    rw [h1x,hrx,hg.2,hnx,Pi.neg_apply,hgx,h2x]

theorem JAop_zero_embed {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA s 0 p)
    (x : ℂ × C.wLp s p) : C.hatEmbed s p (C.JAop s 0 p x) = C.JAmb (C.hatEmbed s p x) := by
  have h := C.JAop_apply hz x
  rw [C.JAAmb_zero] at h
  exact Prod.ext h.1 h.2

def hatGradingAmb (x : ℂ × C.Amb) : ℂ × C.Amb := (-x.1,C.lamGradingAmb x.2)

theorem hatGrading_embed {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.hatGrading s p x) = C.hatGradingAmb (C.hatEmbed s p x) := rfl

theorem injective_anticomm {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (e : X →ₗ[ℂ] Y) (he : Function.Injective e) (J G : X → X) (J' G' : Y → Y)
    (hJ : ∀ x, e (J x) = J' (e x)) (hG : ∀ x, e (G x) = G' (e x))
    (hh : ∀ x, J' (G' (e x)) = -G' (J' (e x))) (x : X) : J (G x) = -G (J x) := by
  apply he
  rw [map_neg,hJ,hG,hG,hJ,hh]

theorem JAmb_grade_weighted {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (x : ℂ × C.wLp s p) :
    C.JAmb (C.hatGradingAmb (C.hatEmbed s p x)) = -C.hatGradingAmb (C.JAmb (C.hatEmbed s p x)) := by
  have h := C.JAmb_grade x.1 x.2.val
    (C.p336_aesm_Jraw hz (-x.1) (C.memLp_wt (C.weightedFormGrading s p x.2)))
    (C.p336_aesm_Jraw hz x.1 (C.memLp_wt x.2))
  exact h.trans (Prod.ext (neg_neg _).symm rfl)

theorem JAop_zero_grade {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA s 0 p)
    (x : ℂ × C.wLp s p) : C.JAop s 0 p (C.hatGrading s p x) = -C.hatGrading s p (C.JAop s 0 p x) :=
  injective_anticomm (C.hatEmbed s p) (C.hatEmbed_injective s p) (C.JAop s 0 p) (C.hatGrading s p)
    C.JAmb C.hatGradingAmb (C.JAop_zero_embed hz) (C.hatGrading_embed (s := s) (p := p))
    (C.JAmb_grade_weighted (show C.region s p from by simpa only [add_zero] using hz.2.2)) x


end Bost.Lafforgue.Chart
