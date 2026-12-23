module

public import Bost.LocallyCompact.HaarPathKernel
public import Bost.An.Ops.LayerDiff
public import Bost.An.Ops.WordWR
public import Bost.An.Rows.PureR
public import Bost.LocallyCompact.HaarTimeSimplex
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section
open Function Set Filter MeasureTheory
open scoped NNReal ContDiff Topology

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.An.Gr

variable {G : Type} [Group G] {m : ℕ}

theorem kernelTimes_update_old (v : ℤ → ℝ) (t : Fin m → NNReal) (i : ℤ) (hi : i < 0) (s : ℝ) :
    kernelTimes (update v i s) t = update (kernelTimes v t) i (s-v 0) := by
  funext j
  have h₀ : (0:ℤ) ≠ i := by omega
  by_cases e : j = i
  · subst j
    simp only [kernelTimes,Bost.An.Rows.extendT,ite_eq_left hi.le,update_self,update_of_ne h₀]
  simp only [kernelTimes,Bost.An.Rows.extendT,update_of_ne e,update_of_ne h₀]

theorem hasDerivAt_evenResidualWordCoefficient_old (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (i : ℤ) (hi : i < 0) :
    HasDerivAt (fun s => residualWordCoefficient .even C x (update v i s) I J u t)
      (let b := kernelLabels (m := m) x u
       let v' := kernelTimes v t
       C.z b 0 m v' * entry (part C b v' m i) m I J) (v i) := by
  let b := kernelLabels (m := m) x u
  let v' := kernelTimes v t
  have hb : Tame b := tame_kernelLabels x u
  let f := fun s => C.z b 0 m (update v' i s)*entry (R C b (update v' i s) m 0) m I J
  have hd := Bost.An.Rows.Scale.entry_part_deriv C hb v' i m I J (v i-v 0)
  have htime : v' i = v i-v 0 := by simp only [v',kernelTimes,Bost.An.Rows.extendT,ite_eq_left hi.le]
  rw [← htime,update_eq_self] at hd
  have hf (s : ℝ) : residualWordCoefficient .even C x (update v i s) I J u t = f (s-v 0) := by
    simp only [f,b,v',residualWordCoefficient,residualWordForm,Conn.z,kernelTimes_update_old v t i hi s]
  have hs : HasDerivAt (fun s : ℝ => s-v 0) 1 (v i) := (hasDerivAt_id' (v i)).sub_const _
  have he := (show HasDerivAt f _ (v i-v 0) by rw [← htime]; exact hd).scomp (v i) hs
  simpa only [hf,Function.comp_def,mul_one,one_smul,b,v'] using he

def residualDRWordCoefficient (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) : ℝ :=
  let b := kernelLabels (m := m) x u
  let v' := kernelTimes v t
  C.z b 0 m v' * entry (dr C b v' m) m I J

def residualWRWordCoefficient (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) : ℝ :=
  let b := kernelLabels (m := m) x u
  let v' := kernelTimes v t
  C.z b 0 m v' * entry (wr C b v' m 0) m I J

theorem residualOdd_decomposition (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) :
    residualWordCoefficient .odd C x v I J u t =
      residualDRWordCoefficient C x v I J u t + residualWRWordCoefficient C x v I J u t := by
  simp only [residualWordCoefficient,residualWordForm,residualDRWordCoefficient,residualWRWordCoefficient,
    Conn.z,S,dr,wr,entry,add_mul,Gr.add_apply,mul_add]

theorem residualDRWordCoefficient_eq (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) :
    residualDRWordCoefficient C x v I J u t =
      ∑ i ∈ I, (-1:ℤ)^(I.filter (· < i)).card •
        (pd i (fun v' => residualWordCoefficient .even C x v' (I.erase i) J u t) v+
          C.endpoint (kernelLabels x u) (kernelTimes v t) 0 i *
            residualWordCoefficient .even C x v (I.erase i) J u t) := by
  simp only [residualDRWordCoefficient,entry_dr C _ _ hI J,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show pd i (fun v' => residualWordCoefficient .even C x v' (I.erase i) J u t) v =
      _ from (hasDerivAt_evenResidualWordCoefficient_old C x v (I.erase i) J u t i (hI i hi)).deriv]
  simp only [residualWordCoefficient,residualWordForm,Conn.z,zsmul_eq_mul]
  ring

theorem uniform_residualWordDerivative (C : Conn G) (hC : C.FinitePatterns) (x : History G)
    (v : ℤ → ℝ) (i : ℤ) (hi : i < 0) (I J : Finset ℤ) (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (s : ℝ),
      |s-v i| ≤ 1 → (∀ j, (t j:ℝ) ≤ L) →
      let b := kernelLabels (m := m) x u
      let w := kernelTimes (update v i s) t
      |C.z b 0 m w*entry (part C b w m i) m I J| ≤ M := by
  classical
  let Y := ℝ × (Fin m → ℝ)
  let w : Y → ℤ → ℝ := fun z => Bost.An.Rows.extendT (update v i z.1)
    (fun j => ∑ k ∈ Finset.Iic j, z.2 k)
  let b := kernelLabels (m := m) x
  let a := fun u : Fin (m+1) → HaarLabel G => Bost.An.Rows.pureR C m I J (b u)
  have hCuts (u : Fin (m+1) → HaarLabel G) (j : ℤ) (hj : b u j ≠ b u (j+1)) :
      j ∈ x.tame.toFinset ∪ Finset.Icc (0:ℤ) m := by
    by_cases hj₀ : j < 0
    · apply Finset.mem_union_left
      exact x.tame.mem_toFinset.mpr (by
        change x.b j ≠ x.b (j+1)
        simpa only [b,kernelLabels,Bost.An.Rows.extendB,ite_eq_left hj₀.le,
          ite_eq_left (show j+1 ≤ 0 from by omega)] using hj)
    · apply Finset.mem_union_right
      exact Finset.mem_Icc.mpr ⟨by omega,le_of_not_gt fun h => hj (Bost.An.Rows.extendB_tail h)⟩
  have hfin : Pattern a := Bost.An.Rows.pureR_pattern hC (fun u => tame_kernelLabels x u) hCuts m I J
  have hw (j : ℤ) : ContDiff ℝ ∞ (fun z : Y => w z j) := by
    unfold w Bost.An.Rows.extendT Bost.An.Rows.time
    split_ifs
    · have h (k : ℤ) : ContDiff ℝ ∞ (fun z : Y => update v i z.1 k) := by
        by_cases eq : k = i
        · subst k; simpa only [update_self] using (contDiff_fst : ContDiff ℝ ∞ fun z : Y => z.1)
        · simpa only [update_of_ne eq] using (contDiff_const (c := v k) : ContDiff ℝ ∞ fun _ : Y => v k)
      exact (h j).sub (h 0)
    all_goals first | exact contDiff_const | exact ContDiff.sum fun k _ => (contDiff_pi.mp contDiff_snd) k
  let U := Set.range a
  let : Fintype U := Set.Finite.fintype hfin
  let f := fun q : U => q.val ∘ w
  have hf (q : U) : ContDiff ℝ ∞ (f q) := by
    obtain ⟨q,⟨u,rfl⟩⟩ := q
    exact Bost.An.Rows.pureR_plot C m I J (tame_kernelLabels x u) w hw
  let D := fun q : U => fun z : Y => fderiv ℝ (f q) z ((1,0):Y)
  let S := Metric.closedBall (v i) 1 ×ˢ Icc (fun _ : Fin m => (0:ℝ)) (fun _ => L)
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hD (q : U) : Continuous (D q) := ((hf q).continuous_fderiv (by simp)).clm_apply continuous_const
  choose B hB using fun q : U => hS.exists_bound_of_continuousOn (hD q).continuousOn
  let M := ∑ q : U, |B q|
  refine ⟨M,Finset.sum_nonneg (fun q _ => abs_nonneg _),?_⟩
  intro u t s hs ht
  let q : U := ⟨a u,⟨u,rfl⟩⟩
  let z : Y := (s,fun j => (t j:ℝ))
  have hz : z ∈ S := ⟨Metric.mem_closedBall.mpr (by simpa only [Real.dist_eq] using hs),
    ⟨fun j => NNReal.coe_nonneg (t j),ht⟩⟩
  have hpath : HasDerivAt (fun s' : ℝ => (s',z.2)) ((1,0):Y) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s z.2)
  have hder := (((hf q).differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt s hpath
  have hp := hasDerivAt_evenResidualWordCoefficient_old C x (update v i s) I J u t i hi
  rw [update_self] at hp
  simp only [update_idem] at hp
  have hEq : C.z (b u) 0 m (kernelTimes (update v i s) t)*
      entry (part C (b u) (kernelTimes (update v i s) t) m i) m I J = D q z := by
    exact hp.unique hder
  change |C.z (b u) 0 m (kernelTimes (update v i s) t)*
    entry (part C (b u) (kernelTimes (update v i s) t) m i) m I J| ≤ M
  rw [hEq]
  calc
    |D q z| = ‖D q z‖ := (Real.norm_eq_abs _).symm
    _ ≤ B q := hB q z hz
    _ ≤ |B q| := le_abs_self _
    _ ≤ M := Finset.single_le_sum (f := fun q : U => |B q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)

variable {X : Type} {V : Type*} [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem integral_evenResidual_derivative (ν : Measure (HaarLabel G)) [SigmaFinite ν]
    {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
    (x : History G) (v : ℤ → ℝ) (i : ℤ) (hi : i < 0) (I J : Finset ℤ) (L : ℝ) (hL : 0 ≤ L)
    (f : ((Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) → V)
    (hf : Integrable f ((wordMeasure ν (m+1)).prod (durationMeasure m L)))
    (h₀ : Integrable (fun z => residualWordCoefficient .even C x v I J z.1 z.2 • f z)
      ((wordMeasure ν (m+1)).prod (durationMeasure m L))) :
    let D := fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) =>
      C.z (kernelLabels x z.1) 0 m (kernelTimes v z.2) *
        entry (part C (kernelLabels x z.1) (kernelTimes v z.2) m i) m I J
    Integrable (fun z => D z • f z) ((wordMeasure ν (m+1)).prod (durationMeasure m L)) ∧
    HasDerivAt (fun s => ∫ z, residualWordCoefficient .even C x (update v i s) I J z.1 z.2 • f z
      ∂(wordMeasure ν (m+1)).prod (durationMeasure m L))
      (∫ z, D z • f z ∂(wordMeasure ν (m+1)).prod (durationMeasure m L)) (v i) := by
  let Z := (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)
  let μ := (wordMeasure ν (m+1)).prod (durationMeasure m L)
  let a (s : ℝ) (z : Z) := residualWordCoefficient .even C x (update v i s) I J z.1 z.2
  let D (s : ℝ) (z : Z) := C.z (kernelLabels x z.1) 0 m (kernelTimes (update v i s) z.2) *
    entry (part C (kernelLabels x z.1) (kernelTimes (update v i s) z.2) m i) m I J
  have hm (s : ℝ) : Measurable (a s) := (continuous_residualWordCoefficient .even hC x _ I J).measurable
  have hd (s : ℝ) (z : Z) : HasDerivAt (fun t => a t z) (D s z) s := by
    have h := hasDerivAt_evenResidualWordCoefficient_old C x (update v i s) I J z.1 z.2 i hi
    simpa only [a,D,update_idem,update_self] using h
  let hstep := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hsteps : Tendsto hstep atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop),
      Eventually.of_forall fun n => ?_⟩
    exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))
  have hDm (s : ℝ) : StronglyMeasurable (D s) := by
    have hlim : Tendsto (fun n : ℕ => (hstep n)⁻¹ • (a (s+hstep n)-a s)) atTop (𝓝 (D s)) :=
      tendsto_pi_nhds.mpr fun z => by
        simpa only [Pi.smul_apply, Pi.sub_apply, Function.comp_def] using
          (hd s z).tendsto_slope_zero.comp hsteps
    exact stronglyMeasurable_of_tendsto atTop
      (fun n => ((hm (s+hstep n)).sub (hm s)).stronglyMeasurable.const_smul ((hstep n)⁻¹)) hlim
  obtain ⟨M,_,hM⟩ := uniform_residualWordDerivative (m := m) C hfinite x v i hi I J L
  have hT : ∀ᵐ z ∂μ, ∀ j, (z.2 j:ℝ) ≤ L := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_durationMeasure_sum_le m hL)] with z hz
    intro j
    exact (Finset.single_le_sum (f := fun k => (z.2 k:ℝ))
      (fun k _ => NNReal.coe_nonneg (z.2 k)) (Finset.mem_univ j)).trans hz
  have hb (s : ℝ) (z : Z) (hs : s ∈ Metric.closedBall (v i) 1) (ht : ∀ j, (z.2 j:ℝ) ≤ L) :
      ‖D s z • f z‖ ≤ M*‖f z‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM z.1 z.2 s (by simpa only [Metric.mem_closedBall,Real.dist_eq] using hs) ht)
      (norm_nonneg _)
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s z => a s z • f z)
    (F' := fun s z => D s z • f z) (bound := fun z => M*‖f z‖)
    (Metric.closedBall_mem_nhds _ (by norm_num : 0 < (1:ℝ)))
    (Eventually.of_forall fun s => (hm s).stronglyMeasurable.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (by simpa only [a,update_eq_self] using h₀) ((hDm _).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (hT.mono fun z hz s hs => hb s z hs hz) (hf.norm.const_mul M)
    (ae_of_all _ fun z s _ => (hd s z).smul_const (f z))
  simpa only [a,D,update_eq_self] using result

end Bost.LocallyCompact.HaarWords
