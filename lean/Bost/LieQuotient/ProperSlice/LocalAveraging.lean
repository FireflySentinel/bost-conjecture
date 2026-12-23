module

public import Bost.LieQuotient.ProperSlice.BarycenterEquivariance
public import Bost.LocallyCompact.HaarCutoffExistence

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped NNReal Pointwise

namespace Bost.LieQuotient.Gleason.Chart.BarycenterChart

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] {d : ℕ}
    {Φ : Chart Q d} {K : Subgroup Q} {hK : IsClosed (K : Set Q)}
    {P : InvariantProjection Φ K hK} {B : BarycenterChart P} (S : B.Neighborhood)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => Φ.exponential
local notation "q" => (QuotientGroup.mk : Q → Q ⧸ K)
local notation "qe" => (q ∘ e)

theorem measurable_rel_comp {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    {f : T → Q ⧸ K} (hf : Continuous f) (a : E) :
    Measurable (fun t => B.rel a (f t)) := by
  classical
  let : IsClosed (K : Set Q) := hK
  let D : Set T := (fun t => e (-a) • f t) ⁻¹' B.C.domain
  have hc : Continuous (fun t => e (-a) • f t) := (continuous_const_smul (e (-a))).comp hf
  have hD : IsClosed D := B.C.isCompact_domain.isClosed.preimage hc
  let F : T → E := fun t => B.rel a (f t)
  have hF : ContinuousOn F D := B.C.coordinate_continuousOn.comp hc.continuousOn (fun _ h => h)
  have hm := hF.measurable_piecewise (g := fun _ => (0:E)) continuous_const.continuousOn hD.measurableSet
  have he : D.piecewise F (fun _ => (0:E)) = F := by
    funext t
    by_cases ht : t ∈ D
    · exact piecewise_eq_of_mem D _ _ ht
    · have ht' : e (-a) • f t ∉ B.C.domain := ht
      calc
        D.piecewise F (fun _ => 0) t = 0 := piecewise_eq_of_notMem D _ _ ht
        _ = B.C.coordinate (e (-a) • f t) := (B.C.coordinate_eq_zero_of_not_mem ht').symm
        _ = F t := rfl
  rwa [he] at hm

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [FirstCountableTopology X]
    [MulAction G X] [ProperSMul G X]
    (φ : G →* Q) (μ : Measure G) [IsHaarMeasure μ]

structure LocalAveraging (ν : Measure G) where
  W : Set X
  c : C(X, ℝ)
  c_compact : HasCompactSupport c
  c_nonneg : ∀ y, 0 ≤ c y
  c_le_one : ∀ y, c y ≤ 1
  c_pos : ∀ y ∈ W, 0 < c y
  transporter : ∀ (g : G) (y : X), y ∈ W → c (g⁻¹ • y) ≠ 0 → φ g ∈ S.U

namespace LocalAveraging

variable {S φ μ} (L : LocalAveraging (G := G) (X := X) S φ μ) (hφ : Continuous φ)

def mass (y : X) : ℝ := Bost.LocallyCompact.orbitMass μ L.c y

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem mass_pos (y : L.W) : 0 < L.mass y := by
  change 0 < ∫ g : G, L.c (g⁻¹ • (y:X)) ∂μ
  apply (L.c.continuous.comp (continuous_inv.smul continuous_const)).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1:G))
    (Bost.LocallyCompact.hasCompactSupport_orbit L.c_compact (y:X))
    (fun g => L.c_nonneg (g⁻¹ • (y:X)))
  show L.c ((1:G)⁻¹ • (y:X)) ≠ 0
  simpa only [inv_one,one_smul] using (L.c_pos y y.property).ne'

theorem mass_continuous : Continuous L.mass :=
  Bost.LocallyCompact.continuous_orbitMass μ L.c_compact

omit [T2Space G] [LocallyCompactSpace X] [FirstCountableTopology X] [ProperSMul G X] in
theorem mass_smul (g : G) (y : X) : L.mass (g • y)=L.mass y :=
  Bost.LocallyCompact.orbitMass_smul μ L.c g y

def weight (y : X) (g : G) : ℝ := L.c (g⁻¹ • y) / L.mass y

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem weight_integrable (y : X) : Integrable (L.weight y) μ :=
  (Bost.LocallyCompact.integrable_orbit μ L.c_compact y).div_const _

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem weight_nonneg (y : L.W) (g : G) : 0 ≤ L.weight y g :=
  div_nonneg (L.c_nonneg _) (L.mass_pos y).le

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem weight_integral (y : L.W) : ∫ g, L.weight y g ∂μ = 1 := by
  unfold weight
  rw [integral_div]
  exact div_self (L.mass_pos y).ne'

omit [T2Space G] [LocallyCompactSpace X] [FirstCountableTopology X] [ProperSMul G X] in
theorem weight_translate (g h : G) (y : X) : L.weight (h • y) (h*g)=L.weight y g := by
  unfold weight
  rw [L.mass_smul, mul_inv_rev, mul_smul,inv_smul_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
    [LocallyCompactSpace X] [FirstCountableTopology X] [ProperSMul G X] [μ.IsHaarMeasure] in
theorem weight_small (y : L.W) (g : G) (hg : L.weight y g ≠ 0) :
    ∃ b ∈ transversal P S.ε, q (φ g) = qe b := by
  have hs : L.c (g⁻¹ • (y:X)) ≠ 0 := fun h => hg (by simp [weight,h])
  exact S.small _ (L.transporter g y y.property hs)

def integralRel (y : X) (a : E) : E :=
  B.integralRel μ (L.weight y) (q ∘ φ) a

omit [IsTopologicalGroup G] [T2Space G] [μ.IsHaarMeasure] in
include hφ in
private theorem rel_measurable (a : E) :
    AEStronglyMeasurable (fun g : G => B.rel a (q (φ g))) μ :=
  (measurable_rel_comp (B := B) (QuotientGroup.continuous_mk.comp hφ) a).aestronglyMeasurable

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
include hφ in
theorem integralRel_integrable (y : X) (a : E) :
    Integrable (fun g : G => L.weight y g • B.rel a (q (φ g))) μ :=
  B.integralRel_integrable μ (L.weight y) (q ∘ φ) (L.weight_integrable y) (rel_measurable (B:=B) (μ:=μ) hφ) a

include hφ in
theorem continuous_integralRel (a : E) : ContinuousOn (fun y => L.integralRel y a) L.W := by
  let F (y : X) (g : G) : E := L.c (g⁻¹ • y) • B.rel a (q (φ g))
  have hF : Continuous (fun y => ∫ g, F y g ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨C,hC,hCy⟩ := exists_compact_mem_nhds y
    let D : Set G := {g | (g • tsupport L.c ∩ C).Nonempty}
    have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty L.c_compact hC
    apply continuousAt_of_dominated (bound := D.indicator fun _ => B.C.radius)
    · exact Eventually.of_forall fun z =>
        ((L.c.continuous.comp (continuous_inv.smul continuous_const)).aestronglyMeasurable.smul
          (rel_measurable (B:=B) (μ:=μ) hφ a))
    · filter_upwards [hCy] with z hz
      apply ae_of_all
      intro g
      by_cases hg : g ∈ D
      · rw [Set.indicator_of_mem hg]
        change ‖L.c (g⁻¹ • z) • B.rel a (q (φ g))‖≤_
        rw [norm_smul,Real.norm_of_nonneg (L.c_nonneg _)]
        exact (mul_le_mul (L.c_le_one _) (B.C.coordinate_norm _) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · rw [Set.indicator_of_notMem hg]
        have hc : L.c (g⁻¹ • z)=0 := image_eq_zero_of_notMem_tsupport (by
          intro hh
          exact hg ⟨z,⟨g⁻¹ • z,hh,smul_inv_smul g z⟩,hz⟩)
        simp [F,hc]
    · exact (integrableOn_const (C := B.C.radius) (hD.measure_lt_top (μ := μ)).ne).integrable_indicator
        hD.isClosed.measurableSet
    · exact ae_of_all _ fun g =>
        ((L.c.continuous.comp (continuous_const_smul g⁻¹)).smul continuous_const).continuousAt
  have eqn (y : X) : L.integralRel y a = (L.mass y)⁻¹ • ∫ g, F y g ∂μ := by
    change (∫ g, L.weight y g • B.rel a (q (φ g)) ∂μ) = _
    calc
      _ = ∫ g, (L.mass y)⁻¹ • F y g ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun g => by
          dsimp only [F,weight]
          rw [div_eq_mul_inv,mul_comm (L.c _),mul_smul]
      _ = _ := integral_smul (L.mass y)⁻¹ (F y)
  exact ((L.mass_continuous.continuousOn.inv₀ (fun y hy => (L.mass_pos ⟨y,hy⟩).ne')).smul
    hF.continuousOn).congr (fun y _ => eqn y)

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
include hφ in
theorem exists_equilibrium (y : L.W) :
    ∃ a ∈ transversal P B.r, ‖a‖ ≤ 2 * S.ε ∧ L.integralRel y a = 0 :=
  B.exists_equilibrium μ (L.weight y) (q ∘ φ) (L.weight_integrable y)
    (L.weight_nonneg y) (L.weight_integral y) (rel_measurable (B:=B) (μ:=μ) hφ) S.ε_small (L.weight_small y)

def center (y : L.W) : E := Classical.choose (L.exists_equilibrium hφ y)

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem center_mem (y : L.W) : L.center hφ y ∈ transversal P B.r :=
  (Classical.choose_spec (L.exists_equilibrium hφ y)).1

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem center_norm (y : L.W) : ‖L.center hφ y‖ ≤ 2 * S.ε :=
  (Classical.choose_spec (L.exists_equilibrium hφ y)).2.1

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem center_equilibrium (y : L.W) : L.integralRel y (L.center hφ y)=0 :=
  (Classical.choose_spec (L.exists_equilibrium hφ y)).2.2

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem center_unique (y : L.W) {a : E} (ha : a ∈ transversal P B.r)
    (he : L.integralRel y a=0) : a=L.center hφ y :=
  B.equilibrium_unique μ (L.weight y) (q ∘ φ) (L.weight_integrable y)
    (L.weight_nonneg y) (L.weight_integral y) (rel_measurable (B:=B) (μ:=μ) hφ) S.ε_small (L.weight_small y)
    (L.center_mem hφ y) ha (L.center_equilibrium hφ y) he

theorem center_continuous : Continuous (L.center hφ) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let a := L.center hφ y
  have hbound (z : L.W) :
      ‖L.center hφ z-a‖ ≤ 2*‖L.integralRel z a‖ := by
    let b := L.center hφ z
    have hL := B.update_lip μ (L.weight z) (q ∘ φ) (L.weight_integrable z)
      (L.weight_nonneg z) (L.weight_integral z) (rel_measurable (B:=B) (μ:=μ) hφ) S.ε_small (L.weight_small z)
      (L.center_mem hφ y) (L.center_mem hφ z)
    change ‖(b+L.integralRel z b)-(a+L.integralRel z a)‖ ≤ (1/2:ℝ)*‖b-a‖ at hL
    rw [L.center_equilibrium hφ z,add_zero] at hL
    have htriangle := norm_add_le (b-(a+L.integralRel z a)) (L.integralRel z a)
    rw [show b-(a+L.integralRel z a)+L.integralRel z a=b-a by abel] at htriangle
    change ‖b-a‖≤2*‖L.integralRel z a‖
    linarith
  change Tendsto (L.center hφ) (𝓝 y) (𝓝 a)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  have hc : Continuous (fun z : L.W => L.integralRel z a) :=
    continuousOn_iff_continuous_domRestrict.mp (L.continuous_integralRel hφ a)
  have ht : Tendsto (fun z : L.W => (2:ℝ)*‖L.integralRel z a‖) (𝓝 y)
      (𝓝 ((2:ℝ)*‖L.integralRel y a‖)) :=
    ((continuous_const : Continuous (fun _ : L.W => (2:ℝ))).mul hc.norm).continuousAt
  rw [show L.integralRel y a=0 from L.center_equilibrium hφ y,norm_zero,mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun z => norm_nonneg _) hbound

end LocalAveraging
end Bost.LieQuotient.Gleason.Chart.BarycenterChart
