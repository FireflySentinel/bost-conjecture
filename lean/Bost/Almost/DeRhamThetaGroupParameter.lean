module

public import Bost.Almost.DeRhamContractionGroupDefect
public import Bost.Lafforgue.Poincare.EquivariantLocalApprox

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

theorem hatJAResidual_embed {t a : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hz : C.regionA t a p) (g : Q) (x : ℂ × C.wLp t p) :
    C.hatEmbed t p (C.hatJAResidualOp hz g x) =
      C.conjOp (C.JAAmb a) g (C.hatEmbed t p x)-C.JAAmb a (C.hatEmbed t p x) := by
  have hJ (v : ℂ × C.wLp t p) :
      C.hatEmbed t p (C.JAop t a p v)=C.JAAmb a (C.hatEmbed t p v) :=
    Prod.ext (C.JAop_apply hz v).1 (C.JAop_apply hz v).2
  change C.hatEmbed t p (C.hatAct t p g (C.JAop t a p (C.hatAct t p g⁻¹ x))-C.JAop t a p x)=_
  exact (map_sub _ _ _).trans (congrArg₂ (fun u v => u-v)
    (C.hatConjEmbed (C.JAop t a p).toLinearMap (C.JAAmb a) hJ g x) (hJ x))

variable {t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

theorem opNorm_sub_le_of_block {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (R A : (ℂ × Y) →L[ℂ] (ℂ × Y)) (D F : Y →L[ℂ] Y) (hD : ∀ x, D x = (R (0,x)).2)
    (hF : ∀ x, F x = (A (0,x)).2) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, ‖R (0,x)-A (0,x)‖ ≤ ε*‖x‖) :
    ‖D-F‖ ≤ ε := by
  apply opNorm_le_bound _ hε
  intro x
  rw [sub_apply,hD,hF]
  exact (norm_snd_le (R (0,x)-A (0,x))).trans (h x)

theorem continuousOn_prod_of_localApprox {X G E : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [SeminormedAddCommGroup E] (f : X × G → E) (S : Set (X × G))
    (h : ∀ a g, (a,g) ∈ S → ∀ ε : ℝ, 0 < ε → ∃ A : E, ∃ U ∈ 𝓝 a, ∃ W ∈ 𝓝 g,
      ∀ a' ∈ U, ∀ g' ∈ W, (a',g') ∈ S → ‖f (a',g')-A‖ ≤ ε) : ContinuousOn f S := by
  rintro ⟨a,g⟩ hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A,U,hU,W,hW,hA⟩ := h a g hg (ε/3) (by positivity)
  filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds hU hW),self_mem_nhdsWithin] with z hz hzS
  have h₁ := hA z.1 hz.1 z.2 hz.2 hzS
  have h₀ := hA a (mem_of_mem_nhds hU) g (mem_of_mem_nhds hW) hg
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ A _).trans_lt ?_
  rw [norm_sub_rev A]
  linarith

def formTestRank {N : ℕ} (u v : Fin N → testFormSubmodule (V := V)) : C.wLp t p →L[ℂ] C.wLp t p :=
  ∑ i, (C.formBilinear (s := t) (p := p) (q := q) (C.testFormWeighted (v i))).smulRight
    (C.testFormWeighted (u i))

theorem formTestRank_eq_hat {N : ℕ} (u v : Fin N → testFormSubmodule (V := V))
    (a b : Fin N → ℂ × (V → Lam V))
    (ha : ∀ i, (a i).2=C.frmT (u i).val) (hb : ∀ i, (b i).2=C.frmT (v i).val)
    (hA : ∀ i, C.IsTestF (a i).2) (hB : ∀ i, C.IsTestF (b i).2)
    (x : C.wLp t p) :
    C.formTestRank (q := q) u v x = (C.hatTestRankOp (q := q) a b hA hB (0,x)).2 := by
  rw [C.hatTestRankOp_apply,Prod.snd_sum,formTestRank,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smulRight_apply]
  have hu : (C.hatTest t p (a i) (hA i)).2=C.testFormWeighted (u i) :=
    Subtype.ext (congrArg C.ambOf (ha i))
  have hv : (C.hatTest (-t) q (b i) (hB i)).2=C.testFormWeighted (v i) :=
    Subtype.ext (congrArg C.ambOf (hb i))
  change (C.formBilinear (s := t) (p := p) (q := q) (C.testFormWeighted (v i)) x) •
    C.testFormWeighted (u i) =
    C.hatPair (C.hatTest (-t) q (b i) (hB i)) (0,x) • (C.hatTest t p (a i) (hA i)).2
  rw [hu,C.formBilinear_apply]
  unfold hatPair
  rw [hv,mul_zero,zero_add]

end Bost.Lafforgue.Chart

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

theorem deRhamThetaJForm_defect_localApprox {z₀ : ℝ × ℝ × ℝ≥0∞}
    (hz₀ : C.regionA z₀.1 z₀.2.1 z₀.2.2) (g₀ : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (u v : Fin N → testFormSubmodule (V := V)), ∃ U ∈ 𝓝 z₀, ∃ W ∈ 𝓝 g₀,
      ∀ z ∈ U, ∀ g ∈ W, ∀ (q : ℝ≥0∞) (_ : Fact (1 ≤ z.2.2)) (_ : Fact (1 ≤ q))
      (_ : z.2.2.HolderConjugate q), C.regionA z.1 z.2.1 z.2.2 →
        ‖C.chartConjugation (s := z.1) (p := z.2.2) g (C.deRhamThetaJForm z.2.1)-
          C.deRhamThetaJForm z.2.1-C.formTestRank (q := q) u v‖ ≤ ε := by
  obtain ⟨N,a,b,hAB,U,hU,W,hW,h⟩ := C.JA_almost_equivariant_local hz₀ g₀ ε hε
  choose u hu ha using fun i => (hAB i).1
  choose v hv hb using fun i => (hAB i).2
  let u' (i : Fin N) : testFormSubmodule (V := V) := ⟨u i,hu i⟩
  let v' (i : Fin N) : testFormSubmodule (V := V) := ⟨v i,hv i⟩
  refine ⟨N,u',v',U,hU,W,hW,?_⟩
  intro z hz g hg q hp hq hpq hreg
  let R := C.hatJAResidualOp hreg g
  let A := C.hatTestRankOp (s := z.1) (p := z.2.2) (q := q) a b (fun i => (hAB i).1) (fun i => (hAB i).2)
  refine opNorm_sub_le_of_block R A _ _ (fun x => ?_) (fun x => ?_) ε hε.le (fun x => ?_)
  · exact congrArg (fun T : C.wLp z.1 z.2.2 →L[ℂ] C.wLp z.1 z.2.2 => T x)
      (C.deRhamThetaJForm_group_difference z.2.1 hreg g)
  · exact C.formTestRank_eq_hat u' v' a b ha hb (fun i => (hAB i).1) (fun i => (hAB i).2) x
  · obtain ⟨y,hy,hyn⟩ := (h z hz g hg hp hreg).1 (0,x)
    have he : y=R (0,x)-A (0,x) := by
      apply C.hatEmbed_injective z.1 z.2.2
      rw [map_sub,C.hatJAResidual_embed hreg,C.hatTestRankOp_embed,hy]
    rw [← he]
    simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg x)] using hyn

end Bost.Lafforgue.Chart

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

include q in
theorem deRhamThetaJForm_defect_continuousOn :
    ContinuousOn (fun z : ℝ × Q => C.chartConjugation (s := t) (p := p) z.2 (C.deRhamThetaJForm z.1)-
      C.deRhamThetaJForm z.1) {z | C.regionA t z.1 p} := by
  refine continuousOn_prod_of_localApprox _ _ (fun a g hg ε hε => ?_)
  obtain ⟨N,u,v,U,hU,W,hW,hUV⟩ := C.deRhamThetaJForm_defect_localApprox
    (z₀ := (t,a,p)) hg g ε hε
  have hm : Continuous fun b : ℝ => (t,b,p) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  refine ⟨C.formTestRank (t := t) (p := p) (q := q) u v,_,hm.continuousAt.preimage_mem_nhds hU,
    W,hW,fun a' ha' g' hg' hS => ?_⟩
  have h := hUV (t,a',p) ha' g' hg' q inferInstance inferInstance inferInstance hS
  dsimp only at h ⊢
  exact h

end Bost.Lafforgue.Chart
