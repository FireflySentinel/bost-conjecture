module

public import Bost.LocallyCompact.HaarResidualDerivative
public import Bost.LocallyCompact.HaarResidualLocality
public import Bost.LocallyCompact.HaarNodeTimeline
public import Bost.LocallyCompact.HaarNodeSlope

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory
open scoped NNReal Topology

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Gr Bost.An.Kernel

variable {G X : Type} {V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {m : ℕ}

local notation "Z" => (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)

theorem ae_endpoint_kernelDuration (ν : Measure (HaarLabel G)) [SigmaFinite ν]
    (C : Conn G) (x : Node G) (hTail : x.Tail) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (L : ℝ) (hL : 0 ≤ L) :
    ∀ᵐ z ∂(wordMeasure ν (m+1)).prod (durationMeasure m L), ∀ i,
      C.endpoint (kernelLabels x.chart z.1) (kernelTimes x.v z.2) 0 i = C.endpoint x.b x.v 0 i := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_durationMeasure_positive m L),
    Measure.quasiMeasurePreserving_snd.ae (ae_durationMeasure_sum_le m hL)] with z hp hT i
  have ht := durationCumulative_strict z.2 hp
  have he := nodeWord_kernelEndpoint C x hTail hx hc hv z.1 (durationCumulative z.2) L
    ht.1 ht.2 (durationCumulative_mem_simplex z.2 hT) i
  simpa only [durationMap_durationCumulative] using he

theorem integral_residualDR (ν : Measure (HaarLabel G)) [SigmaFinite ν]
    {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
    (x : Node G) (hTail : x.Tail) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (L : ℝ) (hL : 0 ≤ L) (I J : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    (f : Z → V) (hf : Integrable f ((wordMeasure ν (m+1)).prod (durationMeasure m L)))
    (Q : (ℤ → ℝ) → Finset ℤ → V)
    (h₀ : ∀ i ∈ I, Integrable
      (fun z => residualWordCoefficient .even C x.chart x.v (I.erase i) J z.1 z.2 • f z)
      ((wordMeasure ν (m+1)).prod (durationMeasure m L)))
    (hQ : ∀ i ∈ I, ∀ᶠ s in 𝓝 (x.v i),
      (∫ z, residualWordCoefficient .even C x.chart (update x.v i s) (I.erase i) J z.1 z.2 • f z
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m L)) = Q (update x.v i s) (I.erase i)) :
    (∫ z, residualDRWordCoefficient C x.chart x.v I J z.1 z.2 • f z
      ∂(wordMeasure ν (m+1)).prod (durationMeasure m L)) =
      ∑ i ∈ I, (-1:ℤ)^(I.filter (· < i)).card •
        (pd i (fun v => Q v (I.erase i)) x.v+C.endpoint x.b x.v 0 i • Q x.v (I.erase i)) := by
  let μ := (wordMeasure ν (m+1)).prod (durationMeasure m L)
  let a (i : ℤ) (z : Z) := residualWordCoefficient .even C x.chart x.v (I.erase i) J z.1 z.2
  let D (i : ℤ) (z : Z) := C.z (kernelLabels x.chart z.1) 0 m (kernelTimes x.v z.2) *
    entry (part C (kernelLabels x.chart z.1) (kernelTimes x.v z.2) m i) m (I.erase i) J
  let b (i : ℤ) (z : Z) : V := (D i z+C.endpoint x.b x.v 0 i * a i z) • f z
  have hder (i : ℤ) (hi : i ∈ I) :
      Integrable (fun z => D i z • f z) μ ∧
      (∫ z, D i z • f z ∂μ) = pd i (fun v => Q v (I.erase i)) x.v := by
    obtain ⟨hi₁,hi₂⟩ := integral_evenResidual_derivative ν hC hfinite x.chart x.v i (hI i hi)
      (I.erase i) J L hL f hf (h₀ i hi)
    exact ⟨hi₁,(hi₂.congr_of_eventuallyEq ((hQ i hi).mono fun _ h => h.symm)).deriv.symm⟩
  have hBase (i : ℤ) (hi : i ∈ I) : (∫ z, a i z • f z ∂μ) = Q x.v (I.erase i) := by
    simpa only [a,update_eq_self] using (hQ i hi).self_of_nhds
  have hb (i : ℤ) (z : Z) : b i z = D i z • f z+C.endpoint x.b x.v 0 i • (a i z • f z) := by
    simp only [b,add_smul,smul_smul]
  have hbi (i : ℤ) (hi : i ∈ I) : Integrable (b i) μ := by
    simpa only [hb] using (hder i hi).1.add ((h₀ i hi).smul (C.endpoint x.b x.v 0 i))
  have hrow (i : ℤ) (hi : i ∈ I) : (∫ z, b i z ∂μ) =
      pd i (fun v => Q v (I.erase i)) x.v+C.endpoint x.b x.v 0 i • Q x.v (I.erase i) := by
    simp_rw [hb]
    rw [integral_add (hder i hi).1 ((h₀ i hi).smul _),integral_smul,(hder i hi).2,hBase i hi]
  calc
    _ = ∫ z, ∑ i ∈ I, (-1:ℤ)^(I.filter (· < i)).card • b i z ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_endpoint_kernelDuration (m := m) ν C x hTail hx hc hv L hL] with z hz
      rw [residualDRWordCoefficient_eq C x.chart x.v I J hI z.1 z.2,Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [smul_assoc,hz i]
      congr 1
      unfold b D a
      rw [show pd i (fun v' => residualWordCoefficient .even C x.chart v' (I.erase i) J z.1 z.2) x.v = _
        from (hasDerivAt_evenResidualWordCoefficient_old C x.chart x.v (I.erase i) J z.1 z.2 i (hI i hi)).deriv]
    _ = _ := by
      simp_rw [← Int.cast_smul_eq_zsmul ℝ]
      rw [integral_finsetSum _ (fun i hi => (hbi i hi).smul _)]
      exact Finset.sum_congr rfl (fun i hi => by rw [integral_smul,hrow i hi])

theorem integral_residualDR_columns (ν : Measure (HaarLabel G)) [SigmaFinite ν]
    {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
    (x : Node G) (hTail : x.Tail) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (L : ℝ) (hL : 0 ≤ L) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    {ι : Type*} (A : Finset ι) (marks : ι → Finset ℤ) (f : ι → Z → V)
    (hf : ∀ J ∈ A, Integrable (f J) ((wordMeasure ν (m+1)).prod (durationMeasure m L)))
    (Q : (ℤ → ℝ) → Finset ℤ → V)
    (h₀ : ∀ J ∈ A, ∀ i ∈ I, Integrable
      (fun z => residualWordCoefficient .even C x.chart x.v (I.erase i) (marks J) z.1 z.2 • f J z)
      ((wordMeasure ν (m+1)).prod (durationMeasure m L)))
    (hQ : ∀ i ∈ I, ∀ᶠ s in 𝓝 (x.v i),
      (∑ J ∈ A, ∫ z, residualWordCoefficient .even C x.chart (update x.v i s) (I.erase i) (marks J) z.1 z.2 • f J z
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m L)) = Q (update x.v i s) (I.erase i)) :
    (∑ J ∈ A, ∫ z, residualDRWordCoefficient C x.chart x.v I (marks J) z.1 z.2 • f J z
      ∂(wordMeasure ν (m+1)).prod (durationMeasure m L)) =
      ∑ i ∈ I, (-1:ℤ)^(I.filter (· < i)).card •
        (pd i (fun v => Q v (I.erase i)) x.v+C.endpoint x.b x.v 0 i • Q x.v (I.erase i)) := by
  let μ := (wordMeasure ν (m+1)).prod (durationMeasure m L)
  let Q' (J : ι) (v : ℤ → ℝ) (K : Finset ℤ) : V :=
    ∫ z, residualWordCoefficient .even C x.chart v K (marks J) z.1 z.2 • f J z ∂μ
  have hpd (i : ℤ) (hi : i ∈ I) :
      pd i (fun v => Q v (I.erase i)) x.v = ∑ J ∈ A, pd i (fun v => Q' J v (I.erase i)) x.v := by
    have hd (J : ι) (hJ : J ∈ A) : DifferentiableAt ℝ
        (fun s => Q' J (update x.v i s) (I.erase i)) (x.v i) :=
      (integral_evenResidual_derivative ν hC hfinite x.chart x.v i (hI i hi)
        (I.erase i) (marks J) L hL (f J) (hf J hJ) (h₀ J hJ i hi)).2.differentiableAt
    change deriv (fun s => Q (update x.v i s) (I.erase i)) (x.v i) = _
    exact (hQ i hi).symm.deriv_eq.trans (deriv_fun_sum (u := A) hd)
  have hbase (i : ℤ) (hi : i ∈ I) : Q x.v (I.erase i) = ∑ J ∈ A, Q' J x.v (I.erase i) := by
    simpa only [Q',update_eq_self] using (hQ i hi).self_of_nhds.symm
  calc
    _ = ∑ J ∈ A, ∑ i ∈ I, (-1:ℤ)^(I.filter (· < i)).card •
        (pd i (fun v => Q' J v (I.erase i)) x.v + C.endpoint x.b x.v 0 i • Q' J x.v (I.erase i)) :=
      Finset.sum_congr rfl fun J hJ => integral_residualDR ν hC hfinite x hTail hx hc hv L hL I (marks J) hI
        (f J) (hf J hJ) (Q' J) (h₀ J hJ) (fun _ _ => Eventually.of_forall fun _ => rfl)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hpd i hi,hbase i hi,Finset.smul_sum,← Finset.sum_add_distrib,Finset.smul_sum]

open haarPathSpace in
theorem integral_residualDR_node {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    {ν : Measure (HaarLabel G)} [SigmaFinite ν] {W : G → HaarLabel G → D →L[ℝ] D}
    {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
    (x : Node G) (hTail : x.Tail) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (L : ℝ) (hL : 0 ≤ L) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    {ι : Type*} (A : Finset ι) (marks : ι → Finset ℤ) (f : ι → Z → V) (B : D →L[ℝ] V) (u : relative C ν nextFrame W)
    (hf : ∀ J ∈ A, Integrable (f J) ((wordMeasure ν (m+1)).prod (durationMeasure m L)))
    (h₀ : ∀ J ∈ A, ∀ i ∈ I, Integrable
      (fun z => residualWordCoefficient .even C x.chart x.v (I.erase i) (marks J) z.1 z.2 • f J z)
      ((wordMeasure ν (m+1)).prod (durationMeasure m L)))
    (hQ : ∀ i ∈ I, ∀ᶠ s in 𝓝 (x.v i),
      (∑ J ∈ A, ∫ z, residualWordCoefficient .even C x.chart (update x.v i s) (I.erase i) (marks J) z.1 z.2 • f J z
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m L)) = B (nodeField x u.val (update x.v i s) (I.erase i))) :
    (∑ J ∈ A, ∫ z, residualDRWordCoefficient C x.chart x.v I (marks J) z.1 z.2 • f J z
      ∂(wordMeasure ν (m+1)).prod (durationMeasure m L)) =
      B (nodeCenter x ((ops C ν nextFrame W).D u) I) := by
  rw [integral_residualDR_columns ν hC hfinite x hTail hx hc hv L hL I hI A marks f hf
    (fun v K => B (nodeField x u.val v K)) h₀ hQ]
  symm
  simpa only [hx] using nodeCenter_D_coefficients_comp B hTail u I
    (show x.v x.l = 0 by rwa [hx]) (fun i hi => hx.symm ▸ hI i hi)

end Bost.LocallyCompact.HaarWords
