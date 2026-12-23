module

public import Bost.Lafforgue.Poincare.Prop336
public import Bost.Lafforgue.Poincare.ActionCont
public import Bost.Lafforgue.Poincare.SpacesDense

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem actAmb_mem {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : Q) (f : C.wLp s p) :
    C.actAmb g (f : C.Amb) ∈ C.wLp s p :=
  C.pt_actAmb_mem g (f : C.Amb) f.2

noncomputable def actLin (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Q) :
    C.wLp s p →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.actAmb g (f : C.Amb), C.actAmb_mem g f⟩
  map_add' x y := by
    apply Subtype.ext
    change C.actAmb g ((x + y : C.wLp s p) : C.Amb) = C.actAmb g (x : C.Amb) + C.actAmb g (y : C.Amb)
    rw [Submodule.coe_add]
    exact C.pt_actAmb_add g _ _
  map_smul' c x := by
    apply Subtype.ext
    change C.actAmb g ((c • x : C.wLp s p) : C.Amb) = c • C.actAmb g (x : C.Amb)
    rw [Submodule.coe_smul]
    exact C.pt_actAmb_smul g c _

theorem norm_actLin_le (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hs : 0 ≤ s) (g : Q) (f : C.wLp s p) :
    ‖C.actLin s p g f‖ ≤ Real.exp (s * ‖g • (0 : V)‖) * ‖f‖ := by
  have hu := (C.pt_mem_wLp_iff (f : C.Amb)).1 f.2
  have hle := C.pt_eLpNorm_actAmb_le (p := p) g (f : C.Amb) hu.aestronglyMeasurable
  rw [abs_of_nonneg hs] at hle
  rw [C.norm_wLp, C.norm_wLp]
  calc (eLpNorm (fun A => wt s A • (((C.actLin s p g f : C.wLp s p) : C.Amb) : V → Lam V) A)
        p C.vol).toReal
      ≤ (ENNReal.ofReal (Real.exp (s * ‖g • (0 : V)‖)) *
          eLpNorm (fun A => wt s A • ((f : C.Amb) : V → Lam V) A) p C.vol).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top) hle
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

noncomputable def actOp (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hs : 0 ≤ s) (g : Q) :
    C.wLp s p →L[ℂ] C.wLp s p :=
  (C.actLin s p g).mkContinuous _ (C.norm_actLin_le s p hs g)

theorem continuous_actOp (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hs : 0 ≤ s) (hp : p ≠ ∞)
    (f : C.wLp s p) : Continuous fun g : Q => C.actOp s p hs g f := by
  have hcont : Continuous fun g : Q => ‖g • (0 : V)‖ :=
    (C.continuous_smul.comp (continuous_id.prodMk continuous_const)).norm
  have hop : ∀ (g : Q) (x : C.wLp s p), ((C.actOp s p hs g x : C.wLp s p) : C.Amb) =
      C.actAmb g (x : C.Amb) := fun g x => rfl
  have hop2 : ∀ (g : Q) (x : C.wLp s p), C.actOp s p hs g x = C.actLin s p g x := fun g x => rfl
  refine pt_continuous_of_dense (fun g x => C.actOp s p hs g x) (fun g x y => map_sub _ x y) _
    (C.dense_test hp) ?_ ?_ f
  · rintro x ⟨ω, hω, hx⟩ g₀ ε hε
    filter_upwards [C.pt_tendsto_test (p := p) hs ω hω g₀ (half_pos hε)] with g hg
    rw [C.norm_wLp, Submodule.coe_sub, hop, hop, hx]
    exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hg).trans_lt (half_lt_self hε)
  · intro g₀
    refine ⟨Real.exp (s * (‖g₀ • (0 : V)‖ + 1)), Real.exp_pos _, ?_⟩
    filter_upwards [(hcont.tendsto g₀).eventually_lt_const (lt_add_one _)] with g hg x
    have h1 : ‖C.actOp s p hs g x‖ ≤ Real.exp (s * ‖g • (0 : V)‖) * ‖x‖ := by
      rw [hop2]
      exact C.norm_actLin_le s p hs g x
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hg.le hs)

end Chart

end Bost.Lafforgue
