module

public import Bost.LieQuotient.ProperSlice.LocalAveraging

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise

namespace Bost.LieQuotient.Gleason.Chart.BarycenterChart.LocalAveraging

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] {d : ℕ}
    {Φ : Chart Q d} {K : Subgroup Q} {hK : IsClosed (K : Set Q)}
    {P : InvariantProjection Φ K hK} {B : BarycenterChart P} {S : B.Neighborhood}
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [FirstCountableTopology X]
    [MulAction G X] [ProperSMul G X]
    {φ : G →* Q} {μ : Measure G} [IsHaarMeasure μ]
    (L : LocalAveraging (G := G) (X := X) S φ μ) (hφ : Continuous φ)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => Φ.exponential
local notation "q" => (QuotientGroup.mk : Q → Q ⧸ K)
local notation "qe" => (q ∘ e)

def coset (y : L.W) : Q ⧸ K := qe (L.center hφ y)

theorem coset_continuous : Continuous (L.coset hφ) :=
  (QuotientGroup.continuous_mk.comp Φ.continuous_exponential).comp (L.center_continuous hφ)

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem coset_equivariant (g : G) (y : L.W) (hg : g • (y:X) ∈ L.W) :
    L.coset hφ ⟨g • (y:X),hg⟩ = φ g • L.coset hφ y := by
  let z : L.W := ⟨g • (y:X),hg⟩
  let a := L.center hφ y
  have htt : L.c (g⁻¹ • (z:X)) ≠ 0 := by
    change L.c (g⁻¹ • (g • (y:X))) ≠ 0
    rw [inv_smul_smul]
    exact (L.c_pos y y.property).ne'
  have hgu := L.transporter g z z.property htt
  obtain ⟨a',ha',he⟩ := S.moved _ hgu a (L.center_norm hφ y)
  have hKmem : e (-a') * φ g * e a ∈ K := by
    have h := QuotientGroup.eq.mp he.symm
    change (e a')⁻¹ * (φ g * e a) ∈ K at h
    rwa [Φ.exponential_neg,mul_assoc]
  let k : K := ⟨e (-a') * φ g * e a,hKmem⟩
  have hbalance : L.integralRel z a'=0 := by
    have hsubst :
        L.integralRel z a'=∫ t, L.weight y t • B.rel a' (φ g • q (φ t)) ∂μ := by
      unfold integralRel BarycenterChart.integralRel
      rw [← integral_mul_left_eq_self (μ := μ)
        (fun t : G => L.weight (z:X) t • B.rel a' ((q ∘ φ) t)) g]
      apply integral_congr_ae
      apply ae_of_all
      intro t
      change L.weight (g • (y:X)) (g*t) • B.rel a' (q (φ (g*t)))=_
      rw [L.weight_translate, map_mul, show q (φ g * φ t) = φ g • q (φ t) from rfl]
    rw [hsubst]
    have heq (t : G) :
        L.weight y t • B.rel a' (φ g • q (φ t)) =
          Φ.Ad (k:Q) (L.weight y t • B.rel a (q (φ t))) := by
      by_cases ht : L.weight y t = 0
      · simp [ht]
      · obtain ⟨b,hb,heq⟩ := L.weight_small y t ht
        rw [heq,_root_.map_smul]
        rw [S.rel_translate (L.center_mem hφ y) (L.center_norm hφ y) hb k rfl]
    simp_rw [heq]
    rw [(Φ.Ad (k:Q)).integral_comp_comm (L.integralRel_integrable hφ y a)]
    change Φ.Ad (k:Q) (L.integralRel y a)=0
    rw [L.center_equilibrium hφ y,map_zero]
  have hcent := L.center_unique hφ z ha' hbalance
  change qe (L.center hφ z) = φ g • qe a
  calc
    _ = qe a' := congrArg qe hcent.symm
    _ = q (φ g * e a) := he.symm
    _ = _ := rfl

end Bost.LieQuotient.Gleason.Chart.BarycenterChart.LocalAveraging
