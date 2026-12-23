module

public import Bost.Index.ResidualDerivative
public import Bost.Index.TestForms
public import Bost.Index.CovPast
public import Bost.An.Rows.UniformSum

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.VectorMeasure BoundedContinuousFunction
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Rows Bost.LocallyCompact
open Bost.LocallyCompact.VectorKernelSampling Bost.Index.Concat

universe u v
variable {G : Type u} {X : Type v} {Gh D A : Type*} [Group G] [MulAction G X]
  [Monoid Gh] [MeasurableSpace Gh] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (S : Setting G X Gh D)

private abbrev CommonJumps {ι X : Type*} (L : ι → ℤ → X) (s : Finset ℤ) : Prop :=
  ∀ a i, L a i ≠ L a (i+1) → i ∈ s

private theorem finiteJumps_of_common {ι X : Type*} {L : ι → ℤ → X} {s : Finset ℤ}
    (h : CommonJumps L s) (a : ι) : FiniteJumps (L a) :=
  s.finite_toSet.subset fun i hi => h a i hi

private theorem common_trunc {ι X : Type*} {L : ι → ℤ → X} {s : Finset ℤ}
    (h : CommonJumps L s) (m : ℕ) : CommonJumps (fun a => trunc m (L a)) s := by
  intro a i hi
  by_cases e : i < m
  · exact h a i (by simpa [trunc,min_eq_left e.le,min_eq_left (show i + 1 ≤ (m : ℤ) by omega)] using hi)
  · exfalso
    exact hi (by simp [trunc,min_eq_right (show (m : ℤ) ≤ i by omega),min_eq_right (show (m : ℤ) ≤ i + 1 by omega)])

private theorem common_drop {ι X : Type*} {L : ι → ℤ → X} {s : Finset ℤ}
    (h : CommonJumps L s) (m : ℕ) :
    CommonJumps (fun a => drop m (L a)) (s.image fun i => i-(m:ℤ)) := by
  intro a i hi
  exact Finset.mem_image.mpr ⟨i+m,h a (i+m) (by
    simpa [drop,show i+1+(m:ℤ)=i+m+1 by ring] using hi),by ring⟩

private theorem common_comp {ι X Y : Type*} {L : ι → ℤ → X} {s : Finset ℤ}
    (h : CommonJumps L s) (r : X → Y) : CommonJumps (fun a => r ∘ L a) s :=
  fun a i hi => h a i (fun e => hi (congrArg r e))

private def RowsSmooth {ι A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (f : ι → (ℤ → ℝ) → Gr A) : Prop := ∀ I, SmoothFamily fun a w => f a w I

namespace RowsSmooth

variable {ι : Type*} {f g : ι → (ℤ → ℝ) → Gr A}

omit [CompleteSpace A] in
private theorem constant (p : Gr A) : RowsSmooth (fun _ : ι => fun _ => p) :=
  fun I => SmoothFamily.const (C:=‖p I‖) fun _ => le_rfl

omit [CompleteSpace A] in
private theorem add (hf : RowsSmooth f) (hg : RowsSmooth g) :
    RowsSmooth (fun a w => f a w + g a w) := fun I => (hf I).add (hg I)

omit [CompleteSpace A] in
private theorem zsmul (hf : RowsSmooth f) (n : ℤ) : RowsSmooth (fun a w => n • f a w) :=
  fun I => (hf I).zsmul n

omit [CompleteSpace A] in
private theorem sub (hf : RowsSmooth f) (hg : RowsSmooth g) :
    RowsSmooth (fun a w => f a w - g a w) := by
  simpa only [neg_one_zsmul,sub_eq_add_neg] using hf.add (hg.zsmul (-1))

omit [CompleteSpace A] in
private theorem sum {κ : Type*} {F : κ → ι → (ℤ → ℝ) → Gr A} (s : Finset κ)
    (hF : ∀ j∈s, RowsSmooth (F j)) : RowsSmooth (fun a w => ∑ j∈s, F j a w) := by
  intro I
  simpa only [Gr.sum_apply] using SmoothFamily.sum s (fun j hj => hF j hj I)

omit [CompleteSpace A] in
private theorem mul (hf : RowsSmooth f) (hg : RowsSmooth g) :
    RowsSmooth (fun a w => f a w * g a w) := by
  intro I
  simp only [Gr.mul_apply]
  exact SmoothFamily.sum I.powerset fun J _ => ((hf J).mul (hg (I \ J))).zsmul _

omit [CompleteSpace A] in
private theorem diff (hf : RowsSmooth f) : RowsSmooth (fun a => d (f a)) := by
  intro I
  simp only [d_apply]
  exact SmoothFamily.sum I fun j _ => ((hf (I.erase j)).pd j).zsmul _

omit [CompleteSpace A] in
private theorem shift (hf : RowsSmooth f) (m : ℕ) :
    RowsSmooth (fun a => pull (Reidx.shift m) (f a)) := by
  intro I
  simp only [pull,push_shift_apply]
  exact (hf (I.image (· - (m:ℤ)))).comp (fun w => w ∘ Reidx.shift m) fun _ hv i => hv _

omit [CompleteSpace A] in
private theorem scale (hf : RowsSmooth f) {c : (ℤ → ℝ) → ℝ} (hc : SmoothFamily.Plot c) :
    RowsSmooth (fun a w => c w • f a w) := fun I => (hf I).smul hc

omit [CompleteSpace A] in
private theorem algebraMap {f : ι → (ℤ → ℝ) → Gr ℝ} (hf : RowsSmooth f) :
    RowsSmooth (fun a w => mapHom (algebraMap ℝ A) (f a w)) := by
  intro I
  constructor
  intro E _ _ _ w hw
  obtain ⟨g,hg,he⟩ := (hf I).run w hw
  let C : ℝ →L[ℝ] A := algebraMapCLM ℝ A
  refine ⟨fun z => C.compLeftContinuousBounded _ (g z),
    (C.compLeftContinuousBounded _).contDiff.comp hg,?_⟩
  intro z a
  change C (atLabel a (g z)) = Algebra.algebraMap ℝ A (f a (w z) I)
  rw [he]
  rfl

end RowsSmooth

namespace Setting

def FormSmooth (_S : Setting G X Gh D) (f : Form X A) : Prop :=
  ∀ {ι : Type v} (L : ι → ℤ → X) (s : Finset ℤ),
    (∀ a i, L a i ≠ L a (i+1) → i ∈ s) →
    ∀ I, SmoothFamily fun a w => f (L a) w I

omit [CompleteSpace A] in
theorem FormSmooth.gcd {f : Form X A} (hf : S.FormSmooth f) {L : ℤ → X}
    (hL : FiniteJumps L) : GCD ∞ (f L) := fun I =>
  (hf (fun _ : PUnit.{v+1} => L) hL.toFinset (fun _ _ hi => hL.mem_toFinset.mpr hi) I).cd PUnit.unit

omit [CompleteSpace A] in
theorem FormSmooth.one : S.FormSmooth (1 : Form X A) :=
  fun {_} _ _ _ I => SmoothFamily.const (C:=‖(1:Gr A) I‖) fun _ => le_rfl

omit [CompleteSpace A] in
private theorem form_rows (hC : S.C.FinitePatterns) {ι : Type*} (L : ι → ℤ → X) {s : Finset ℤ}
    (h : CommonJumps L s) (l : ℤ) :
    RowsSmooth (fun a => S.C.liftForm A (S.lift (L a)) l) := by
  let b := fun a => S.lift (L a)
  have hb : CommonJumps b s := common_comp h S.σ
  let r := fun z : Set.range b => z.val
  have hr : CommonJumps r s := by
    rintro ⟨_,a,rfl⟩ i hi
    exact hb a i hi
  intro I
  exact SmoothFamily.of_pattern ((hC.form hr l I).pre (fun a => (⟨b a,mem_range_self a⟩ : Set.range b)))
    (fun a => S.C.plot_form (finiteJumps_of_common hb a) l I)

private theorem transport_rows (hC : S.C.FinitePatterns) {ι : Type*} (L : ι → ℤ → X)
    {s : Finset ℤ} (h : CommonJumps L s) (m : ℕ) :
    Pattern (fun a => S.transport (L a) m) ∧ ∀ a, SmoothFamily.Plot (S.transport (L a) m) := by
  let b := fun a => S.lift (L a)
  have hb : CommonJumps b s := common_comp h S.σ
  let r := fun z : Set.range b => z.val
  have hr : CommonJumps r s := by
    rintro ⟨_,a,rfl⟩ i hi
    exact hb a i hi
  exact ⟨(hC.z hr 0 m).pre (fun a => (⟨b a,mem_range_self a⟩ : Set.range b)),
    fun a => S.C.plot_z (finiteJumps_of_common hb a) 0 m⟩

omit [CompleteSpace A] in
theorem stateForm_smooth {F : State G ℝ} (hF : SmoothState F) :
    S.FormSmooth (stateForm (D:=A) S.σ F) := by
  intro ι L s h
  let x := fun a => testHistory S.σ (L a)
  have hx : CommonJumps (fun a => (x a).b) s := by
    intro a i hi
    change (x a).b i ≠ (x a).b (i+1) at hi
    rw [show (x a).b = oldLift S.σ (L a) from testHistory_b _ (finiteJumps_of_common h a)] at hi
    by_cases e : i < 0
    · exact h a i (fun he => hi (by simp [oldLift,min_eq_left e.le,min_eq_left (show i + 1 ≤ (0 : ℤ) by omega),he]))
    · exact (hi (by simp [oldLift,min_eq_right (show (0 : ℤ) ≤ i by omega),min_eq_right (show (0 : ℤ) ≤ i + 1 by omega)])).elim
  let r := fun z : Set.range x => z.val
  have hr : ∀ a i, (r a).b i ≠ (r a).b (i+1) → i∈s := by
    rintro ⟨_,a,rfl⟩ i hi
    exact hx a i hi
  have hsm : RowsSmooth (fun a => F (x a) 1) := fun I =>
    (hF.family r (fun _ => 1) s hr I).reindex (fun a => (⟨x a,mem_range_self a⟩ : Set.range x))
  exact hsm.algebraMap (A:=A)

private theorem common_ext {ι : Type*} {L : ι → ℤ → X} {s : Finset ℤ}
    (h : CommonJumps L s) {m : ℕ} (g : ι → Fin (m+1) → Gh) :
    CommonJumps (fun a => S.ext (L a) (g a)) (s ∪ Finset.Icc (0:ℤ) m) := by
  intro a i hi
  by_cases e : i < 0
  · exact Finset.mem_union_left _ (h a i (by simpa [ext_nonpos S _ _ e.le,ext_nonpos S _ _ (show i + 1 ≤ (0 : ℤ) by omega)] using hi))
  · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,le_of_not_gt (fun hm => hi (ext_const S _ _ hm))⟩)

private theorem common_col {ι : Type*} {L : ι → ℤ → X} {s : Finset ℤ}
    (h : CommonJumps L s) {m : ℕ} (g : ι → Fin (m+1) → Gh) :
    CommonJumps (fun a => S.col (L a) (g a))
      ((s ∪ Finset.Icc (0:ℤ) m).image (· - (m:ℤ))) := by
  intro a i hi
  exact Finset.mem_image.mpr ⟨i+m,S.common_ext h g a (i+m) (fun he => hi (by
    simp [Setting.col,show i+1+(m:ℤ)=i+m+1 by ring,he])),by ring⟩

private def ParamRowsSmooth {ι : Type*} (f : ι → ℝ → (ℤ → ℝ) → Gr D) : Prop :=
  ∀ (I : Finset ℤ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : E → ℝ) (w : E → ℤ → ℝ), ContDiff ℝ ∞ U → (∀ i, ContDiff ℝ ∞ fun x => w x i) →
    ∃ g : E → BFamily ι D, ContDiff ℝ ∞ g ∧ ∀ x a, atLabel a (g x) = f a (U x) (w x) I

private theorem simplexRaw_param {ι : Type*} (m : ℕ) (f : ι → ℝ → (ℤ → ℝ) → Gr D)
    (hf : ParamRowsSmooth f) :
    ParamRowsSmooth (fun a U w => simplexRaw U m (f a U) w) := by
  induction m generalizing f with
  | zero => exact hf
  | succ n ih =>
    apply ih
    intro I E _ _ _ U w hU hw
    let p := fun z : E × ℝ => update (w z.1) ((n+1:ℕ):ℤ)
      (w z.1 n + (U z.1-w z.1 n)*z.2)
    have hp (i : ℤ) : ContDiff ℝ ∞ fun z => p z i := by
      by_cases e : i = ((n+1:ℕ):ℤ)
      · subst i; simp only [p,update_self]
        exact ((hw n).comp contDiff_fst).add (((hU.comp contDiff_fst).sub
          ((hw n).comp contDiff_fst)).mul contDiff_snd)
      · simp only [p,update_of_ne e]
        exact (hw i).comp contDiff_fst
    obtain ⟨g,hg,he⟩ := hf (insert ((n+1:ℕ):ℤ) I) (U ∘ Prod.fst) p (hU.comp contDiff_fst) hp
    have hi := OAI.ScalarConductivity.contDiff_compact_integral (μ:=volume) hg
      (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    refine ⟨fun x => (U x-w x n) • ∫ t in Icc (0:ℝ) 1, g (x,t),
      (hU.sub (hw n)).smul hi,fun x a => ?_⟩
    have hg' : IntegrableOn (fun t => g (x,t)) (Icc (0:ℝ) 1) :=
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        isCompact_Icc
    rw [_root_.map_smul,← ContinuousLinearMap.integral_comp_comm (atLabel a) hg',integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [he]
    exact intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1)
      (fun t => f a (U x) (update (w x) ((n+1:ℕ):ℤ) t) (insert ((n+1:ℕ):ℤ) I))
        (U x-w x n) (w x n) |>.trans (by simp)

private theorem simplex_rows {ι : Type*} (f : ι → (ℤ→ℝ) → Gr D)
    (hf : RowsSmooth f) (m : ℕ) {U : (ℤ → ℝ) → ℝ} (hU : SmoothFamily.Plot U) :
    RowsSmooth (fun a w => simplex (U w) m (f a) w) := by
  intro I
  apply SmoothFamily.zsmul
  constructor
  intro E _ _ _ w hw
  exact simplexRaw_param m (fun a _ => f a) (fun I _ _ _ _ _ w _ hw => (hf I).run w hw)
    I (fun x => U (w x)) w (hU w hw) hw

private theorem integrand_rows (hC : S.C.FinitePatterns) {ι : Type v} (b : ι → ℤ → X)
    {s : Finset ℤ} (hb : CommonJumps b s) {m : ℕ} (g : ι → Fin (m+1) → Gh)
    {a : Form X ℝ} {f : Form X D} (ha : S.FormSmooth a) (hf : S.FormSmooth f) :
    RowsSmooth (fun i => S.integrand m a f (b i) (g i)) := by
  have he := S.common_ext hb g
  have hc := S.common_col hb g
  have ht := S.transport_rows hC _ he m
  have h₁ : RowsSmooth (fun i w => S.transport (S.ext (b i) (g i)) m w • a (S.ext (b i) (g i)) w) :=
    fun I => (ha _ _ he I).scale ht.1 ht.2
  have h₂ : RowsSmooth (fun i => f (S.col (b i) (g i))) := hf _ _ hc
  exact (h₁.algebraMap (A:=D)).mul (h₂.shift m)

omit [CompleteSpace D] in
private theorem smoothFamily_clockJet {ι : Type*} {f : ι → (ℤ → ℝ) → D}
    (hf : SmoothFamily f) (l : List ℤ) :
    SmoothFamily fun a w => clockJet l (f a) w := by
  induction l with
  | nil => exact hf
  | cons j l ih => exact ih.pd j

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem partition_weight {ι κ Y : Type*} [MeasurableSpace Y]
    (μ : VectorMeasure Y D) [IsFiniteMeasure μ.variation] (Λ : ι → Y → κ)
    (hm : ∀ i k, MeasurableSet (Λ i ⁻¹' {k})) :
    Weight (fun i k => μ (Λ i ⁻¹' {k})) (μ.variation.real univ) := by
  have hsum (i : ι) (s : Finset κ) :
      ∑ k∈s, ‖μ (Λ i ⁻¹' {k})‖ ≤ μ.variation.real univ := by
    refine (Finset.sum_le_sum fun k _ => norm_measure_le_variation (μ:=μ) (E:=Λ i ⁻¹' {k})).trans ?_
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    refine sum_measure_le_measure_univ (μ:=μ.variation) (fun k _ => (hm i k).nullMeasurableSet) ?_
    intro k _ k' _ hne
    exact (show Disjoint (Λ i ⁻¹' {k}) (Λ i ⁻¹' {k'}) from Set.disjoint_left.2 fun y hy hy' =>
      hne ((mem_singleton_iff.1 hy).symm.trans (mem_singleton_iff.1 hy'))).aedisjoint
  exact ⟨ENNReal.toReal_nonneg,fun i => summable_of_sum_le (fun _ => norm_nonneg _) (hsum i),
    fun i => Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (hsum i)⟩

private theorem weight_pd {ι κ : Type*} {c : ι → κ → D} {C : ℝ} (hc : Weight c C)
    {f : ι × κ → (ℤ → ℝ) → D} (hf : SmoothFamily f) (i : ι) (j : ℤ) (w : ℤ → ℝ) :
    pd j (fun z => ∑' k, c i k * f (i,k) z) w =
      ∑' k, c i k * pd j (f (i,k)) w := by
  let u : ℝ → ℤ → ℝ := update w j
  have hu (k : ℤ) : ContDiff ℝ ∞ fun t => u t k := by
    by_cases e : k = j
    · subst k
      simp only [u,update_self]
      exact contDiff_id
    · simpa [u,update_of_ne e] using (contDiff_const (c:=w k) : ContDiff ℝ ∞ (fun _ : ℝ => w k))
  obtain ⟨g,hg,he⟩ := hf.run u hu
  let h := ((hg.differentiable (by simp)) (w j)).hasDerivAt
  have hd (a : ι × κ) : (atLabel a) (deriv g (w j)) = pd j (f a) w := by
    have h' := (atLabel a).hasFDerivAt.comp_hasDerivAt (w j) h
    simpa only [Function.comp_def,he,u,pd] using h'.deriv.symm
  let U := (atLabel i).comp hc.op
  have heU (x : BFamily (ι × κ) D) : U x = ∑' k, c i k * atLabel (i,k) x := rfl
  have hU : (fun t => U (g t)) = fun t => ∑' k, c i k * f (i,k) (update w j t) := by
    funext t
    simp only [heU,he,u]
  have hderiv := (U.hasFDerivAt.comp_hasDerivAt (w j) h).deriv
  change deriv (fun t => U (g t)) (w j) = _ at hderiv
  rw [hU] at hderiv
  simpa only [pd,heU,hd] using hderiv

theorem weight_clockJet {ι κ : Type*} {c : ι → κ → D} {C : ℝ} (hc : Weight c C)
    {f : ι × κ → (ℤ → ℝ) → D} (hf : SmoothFamily f) (l : List ℤ) (i : ι) (w : ℤ → ℝ) :
    clockJet l (fun z => ∑' k, c i k * f (i,k) z) w =
      ∑' k, c i k * clockJet l (f (i,k)) w := by
  induction l generalizing w with
  | nil => rfl
  | cons j l ih =>
    simp only [clockJet]
    rw [funext ih]
    exact weight_pd hc (smoothFamily_clockJet hf l) i j w

private theorem vint_label_eq {κ Y : Type*} [MeasurableSpace Y]
    (μ : VectorMeasure Y D) [IsFiniteMeasure μ.variation] (Λ : Y → κ)
    (hc : (range Λ).Countable) (hm : ∀ y, MeasurableSet (Λ ⁻¹' {y}))
    (F : κ → D) {M : ℝ} (hM : ∀ y, ‖F y‖ ≤ M) :
    (∫ᵛ t, F (Λ t) ∂[rowMul; μ]) = ∑' y, μ (Λ ⁻¹' {y}) * F y :=
  (hasSum_vint_label μ Λ hc hm F (fun t => hM (Λ t))).tsum_eq.symm

private def labRepresentative {m : ℕ} (b : ℤ → X) (y : (ℤ → X) × (ℤ → X)) : Fin (m+1) → Gh :=
  if h : y ∈ range (lab S b (n:=m)) then h.choose else fun _ => 1

private theorem lab_representative {m : ℕ} (b : ℤ → X) (g : Fin (m+1) → Gh) :
    lab S b (n:=m) (S.labRepresentative (m:=m) b (lab S b g)) = lab S b g := by
  have h : lab S b g ∈ range (lab S b (n:=m)) := mem_range_self g
  rw [labRepresentative,dite_eq_left h]
  exact h.choose_spec

private def simplexLabel (m : ℕ) (B : ℝ) (a : Form X ℝ) (f : Form X D)
    (b : ℤ → X) (y : (ℤ → X) × (ℤ → X)) (w : ℤ → ℝ) : Gr D :=
  simplex (w 0+B) m (S.integrand m a f b (S.labRepresentative b y)) w

private theorem simplexLabel_lab (m : ℕ) (B : ℝ) (a : Form X ℝ) (f : Form X D)
    (b : ℤ → X) (g : Fin (m+1) → Gh) (w : ℤ → ℝ) :
    S.simplexLabel m B a f b (lab S b g) w = simplex (w 0+B) m (S.integrand m a f b g) w := by
  unfold simplexLabel
  simp only [integrand_eq,S.lab_representative]

private theorem simplexLabel_rows (hC : S.C.FinitePatterns) {ι : Type v} (b : ι → ℤ → X)
    {s : Finset ℤ} (hb : CommonJumps b s) {a : Form X ℝ} {f : Form X D}
    (ha : S.FormSmooth a) (hf : S.FormSmooth f) (m : ℕ) (B : ℝ) :
    RowsSmooth (fun (z : ι × ((ℤ → X) × (ℤ → X))) => S.simplexLabel m B a f (b z.1) z.2) := by
  let κ := (ℤ → X) × (ℤ → X)
  let L : ι × κ → ℤ → X := fun z => b z.1
  let g : ι × κ → Fin (m+1) → Gh := fun z => S.labRepresentative (b z.1) z.2
  have hL : CommonJumps L s := fun z j => hb z.1 j
  exact simplex_rows (fun z => S.integrand m a f (L z) (g z))
    (S.integrand_rows hC L hL g ha hf) m (fun _ hw => (hw 0).add contDiff_const)

private theorem T_label_eq [Countable X] (hS : Good S) (m : ℕ) (B : ℝ) (a : Form X ℝ)
    (f : Form X D) (b : ℤ → X) (hb : FiniteJumps b) (w : ℤ → ℝ) (I : Finset ℤ)
    {M : ℝ} (hM : ∀ y, ‖S.simplexLabel m B a f b y w I‖ ≤ M) :
    S.T m B a f b w I =
      ∑' y, S.W.P (m+1) (lab S b (n:=m) ⁻¹' {y}) * S.simplexLabel m B a f b y w I := by
  rw [← vint_label_eq (S.W.P (m+1)) (lab S b (n:=m)) (countable_range_lab S hb m)
    (fun y => meas_lab S hS.meas b id (fun j => ⟨j,fun _ => rfl⟩) y) _ hM]
  simp only [S.simplexLabel_lab]
  rfl

theorem FormSmooth.T [Countable X] (hS : Good S) (hC : S.C.FinitePatterns) {a : Form X ℝ}
    {f : Form X D} (ha : S.FormSmooth a) (hf : S.FormSmooth f) (m : ℕ) (B : ℝ) :
    S.FormSmooth (S.T m B a f) := by
  intro ι b s hb I
  have hΦ := S.simplexLabel_rows hC b hb ha hf m B I
  have hw := partition_weight (S.W.P (m+1)) (fun i => lab S (b i) (n:=m))
    (fun i y => meas_lab S hS.meas (b i) id (fun j => ⟨j, fun _ => rfl⟩) y)
  convert hw.smooth hΦ using 1
  funext i w
  obtain ⟨M,hM⟩ := hΦ.bound w
  exact S.T_label_eq hS m B a f (b i) (finiteJumps_of_common hb i) w I (fun y => hM (i,y))

theorem FormSmooth.clockJet_T [Countable X] (hS : Good S) (hC : S.C.FinitePatterns)
    {a : Form X ℝ} {f : Form X D} (ha : S.FormSmooth a) (hf : S.FormSmooth f) (m : ℕ) (B : ℝ)
    {b : ℤ → X} (hb : FiniteJumps b) (v : ℤ → ℝ) (I : Finset ℤ) (l : List ℤ) :
    clockJet l (fun w => S.T m B a f b w I) v =
      (S.W.vint fun g : Fin (m+1) → Gh => ⟨fun J => clockJet l
        (fun w => simplex (w 0+B) m (S.integrand m a f b g) w J) v⟩) I := by
  let κ := (ℤ → X) × (ℤ → X)
  let Λ : (Fin (m+1) → Gh) → κ := lab S b
  let F : PUnit.{v+1} × κ → (ℤ → ℝ) → D := fun z w => S.simplexLabel m B a f b z.2 w I
  have hF : SmoothFamily F := S.simplexLabel_rows hC (fun _ : PUnit.{v+1} => b)
    (s:=hb.toFinset) (fun _ _ hj => hb.mem_toFinset.mpr hj) ha hf m B I
  have hm (y : κ) : MeasurableSet (Λ ⁻¹' {y}) :=
    meas_lab S hS.meas b id (fun j => ⟨j,fun _ => rfl⟩) y
  let μ := S.W.P (m+1)
  have hw := partition_weight μ (fun _ : PUnit.{v+1} => Λ) (fun _ => hm)
  have he (w : ℤ → ℝ) : S.T m B a f b w I = ∑' y, μ (Λ ⁻¹' {y}) * F (PUnit.unit,y) w := by
    obtain ⟨M,hM⟩ := hF.bound w
    exact S.T_label_eq hS m B a f b hb w I (fun y => hM (PUnit.unit,y))
  simp_rw [he]
  rw [weight_clockJet hw hF l PUnit.unit v]
  obtain ⟨M,hM⟩ := (smoothFamily_clockJet hF l).bound v
  rw [← vint_label_eq μ Λ (countable_range_lab S hb m) hm _ (fun y => hM (PUnit.unit,y))]
  change (∫ᵛ t, clockJet l (F (PUnit.unit,Λ t)) v ∂[rowMul; μ]) = _
  simp only [F,Λ,S.simplexLabel_lab]
  rfl

theorem FormSmooth.P [Countable X] (hS : Good S) (hC : S.C.FinitePatterns)
    {f : Form X D} (hf : S.FormSmooth f) : S.FormSmooth (S.P f) :=
  FormSmooth.T S hS hC (FormSmooth.one S) hf 0 0

theorem FormSmooth.clockJet_P [Countable X] (hS : Good S) (hC : S.C.FinitePatterns)
    {f : Form X D} (hf : S.FormSmooth f) {b : ℤ → X} (hb : FiniteJumps b)
    (v : ℤ → ℝ) (I : Finset ℤ) (l : List ℤ) :
    clockJet l (fun w => S.P f b w I) v =
      (S.W.vint fun g : Fin 1 → Gh => ⟨fun J => clockJet l (fun w => f (S.col b g) w J) v⟩) I := by
  simpa only [Setting.P,simplex,simplexRaw,Gr.mk_apply,zero_mul,pow_zero,one_smul,
    Setting.integrand,Setting.transport,Conn.z,Conn.logZ,Nat.cast_zero,intervalIntegral.integral_same,
    Real.exp_zero,Pi.one_apply,map_one,one_mul,pull_shift_zero] using
    FormSmooth.clockJet_T S hS hC (FormSmooth.one S) hf 0 0 hb v I l

theorem FormSmooth.covPast (hC : S.C.FinitePatterns) {f : Form X D} (hf : S.FormSmooth f) :
    S.FormSmooth (S.covPast f) := by
  intro ι b s hb
  have h₁ := S.form_rows (A:=D) hC (fun a => trunc 0 (b a)) (common_trunc hb 0) 0
  have h₂ : RowsSmooth (fun a => f (b a)) := hf b s hb
  exact h₂.diff.add (h₁.mul h₂)

theorem FormSmooth.d [Countable X] (hS : Good S) (hC : S.C.FinitePatterns)
    {f : Form X D} (hf : S.FormSmooth f) : S.FormSmooth (S.D f) :=
  FormSmooth.P S hS hC (FormSmooth.covPast S hC hf)


private theorem logZ_rows (hC : S.C.FinitePatterns) {ι : Type*} (L : ι → ℤ → X)
    {s : Finset ℤ} (h : CommonJumps L s) (l r : ℤ) :
    RowsSmooth (fun a w => scalar (S.C.logZ (S.lift (L a)) l r w)) := by
  let b := fun a => S.lift (L a)
  have hb : CommonJumps b s := common_comp h S.σ
  let q := fun z : Set.range b => z.val
  have hq : CommonJumps q s := by
    rintro ⟨_,a,rfl⟩ i hi
    exact hb a i hi
  have hpat : Pattern (fun a => S.C.logZ (b a) l r) :=
    (((hC.all hq).factors (g:=fun z => S.C.logZ (q z) l r) (fun a a' ha => by
      funext w
      simp only [Conn.logZ,Conn.theta,congrFun ha w]))).pre
        (fun a => (⟨b a,mem_range_self a⟩ : Set.range b))
  have hplot (a : ι) : SmoothFamily.Plot (S.C.logZ (b a) l r) := by
    let ht := finiteJumps_of_common hb a
    intro E _ _ _ v hv
    refine (S.C.cd_logZ ht l r).plot (insert l (insert r ht.toFinset)) ?_ v hv
    intro w w' he
    have ha (t : ℝ) (i : ℤ) := S.C.irrel w w' (b a) t i fun j hj =>
      he j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht.mem_toFinset.mpr hj)))
    simp only [Conn.logZ,Conn.theta,he l (by simp),he r (by simp),ha]
  intro I
  by_cases e : I = ∅
  · simpa [Gr.scalar_apply,e] using (SmoothFamily.of_pattern (A:=ℝ) hpat hplot)
  · simpa [Gr.scalar_apply,e] using (SmoothFamily.zero (ι:=ι) (A:=ℝ))

private theorem form_rows_real (hC : S.C.FinitePatterns) {ι : Type*} (L : ι → ℤ → X)
    {s : Finset ℤ} (h : CommonJumps L s) (l : ℤ) :
    RowsSmooth (fun a => S.C.form (S.lift (L a)) l) := by
  intro I
  simpa only [Conn.liftForm,mapHom_apply,Algebra.algebraMap_self, RingHom.id_apply] using
    S.form_rows (A:=ℝ) hC L h l I

private theorem y_rows (hC : S.C.FinitePatterns) {ι : Type*} (L : ι → ℤ → X)
    {s : Finset ℤ} (h : CommonJumps L s) (l r : ℤ) :
    RowsSmooth (fun i => S.C.y (S.lift (L i)) l r) := by
  have e : (fun i => S.C.y (S.lift (L i)) l r) = fun i w =>
      S.C.form (S.lift (L i)) r w - S.C.form (S.lift (L i)) l w -
        d (fun z => scalar (S.C.logZ (S.lift (L i)) l r z)) w :=
    funext fun a => funext (S.C.y_eq (finiteJumps_of_common (common_comp h S.σ) a) l r)
  rw [e]
  exact ((S.form_rows_real hC L h r).sub (S.form_rows_real hC L h l)).sub
    ((S.logZ_rows hC L h l r).diff)

private theorem letterForm_smooth (hC : S.C.FinitePatterns) (l : Letter) :
    S.FormSmooth (S.letterForm l) := by
  intro ι L s h
  cases l with
  | h => exact RowsSmooth.constant 1
  | y => exact S.y_rows hC L h 0 1
  | o => exact (S.form_rows_real hC L h 0).diff

omit [CompleteSpace A] in
theorem FormSmooth.concat {a f : Form X A} (ha : S.FormSmooth a) (hf : S.FormSmooth f) (m : ℕ) :
    S.FormSmooth (concat m a f) := by
  intro ι L s h
  have ha' : RowsSmooth (fun i => a (trunc m (L i))) := ha _ _ (common_trunc h m)
  have hf' : RowsSmooth (fun i => f (drop m (L i))) := hf _ _ (common_drop h m)
  exact ha'.mul (hf'.shift m)

private theorem evList_smooth (hC : S.C.FinitePatterns) (u : List Letter) :
    S.FormSmooth (S.evList u) := by
  induction u with
  | nil => exact FormSmooth.one S
  | cons l u ih =>
    intro ι L s h
    have hmul : RowsSmooth (fun i => concat (letterLen l) (S.letterForm l) (S.evList u) (L i)) :=
      FormSmooth.concat S (S.letterForm_smooth hC l) ih (letterLen l) L s h
    exact hmul.zsmul _

theorem ev_smooth (hC : S.C.FinitePatterns) (x : Word) : S.FormSmooth (S.ev x) := by
  intro ι L s h
  unfold ev Finsupp.sum
  apply RowsSmooth.sum
  intro j _
  have he : RowsSmooth (fun i => S.evList (FreeMonoid.toList j) (L i)) :=
    S.evList_smooth hC _ L s h
  exact he.zsmul _

theorem coeffW_smooth (hC : S.C.FinitePatterns) (m : ℕ) : S.FormSmooth (S.coeffW m) :=
  S.ev_smooth hC _

private theorem chiT_plot {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (m : ℕ) :
    SmoothFamily.Plot (chiT χ m) := by
  intro E _ _ _ w hw
  exact hχ.comp ((hw m).sub (hw 0))

theorem Wpart_smooth (hC : S.C.FinitePatterns) (m : ℕ) : S.FormSmooth (Wpart S m) := by
  intro ι L s h
  exact (show RowsSmooth (fun i => S.coeffW m (L i)) from S.coeffW_smooth hC m L s h).scale
    (chiT_plot Kernel.cut_smooth m)

theorem Rpart_smooth (hC : S.C.FinitePatterns) (m : ℕ) : S.FormSmooth (S.Rpart m) := by
  intro ι L s h
  have hχ : RowsSmooth (fun _ : ι => fun w => scalar (chiT Kernel.cut m w)) := by
    intro I
    by_cases he : I = ∅
    · simpa [Gr.scalar_apply,he] using
        (SmoothFamily.const (C:=1) (fun _ : ι => by norm_num : ∀ _ : ι, ‖(1:ℝ)‖ ≤ 1)).smul (chiT_plot Kernel.cut_smooth m)
    · simpa [Gr.scalar_apply,he] using (SmoothFamily.zero (ι:=ι) (A:=ℝ))
  have hχd : RowsSmooth (fun _ : ι => dchiT Kernel.cut m) := by
    have e : d (fun w => scalar (chiT Kernel.cut m w)) = dchiT Kernel.cut m :=
      funext (d_chiT (Kernel.cut_smooth.differentiable (by simp)) m)
    exact e ▸ hχ.diff
  have hw (n : ℕ) : RowsSmooth (fun i => S.coeffW n (L i)) := S.coeffW_smooth hC n L s h
  have hsum : RowsSmooth (fun a w => ∑ i ∈ Finset.Ioo 0 m, ((-1:ℤ)^(m-i)) •
      ((Kernel.cut (w i-w 0)*Kernel.cut (w m-w i)-chiT Kernel.cut m w) •
        concat i (S.coeffW i) (S.coeffW (m-i)) (L a) w)) := by
    apply RowsSmooth.sum
    intro i _
    have hco : RowsSmooth (fun a => concat i (S.coeffW i) (S.coeffW (m-i)) (L a)) :=
      FormSmooth.concat S (S.coeffW_smooth hC i) (S.coeffW_smooth hC (m-i)) i L s h
    apply RowsSmooth.zsmul
    apply hco.scale
    intro E _ _ _ w hw
    exact ((Kernel.cut_smooth.comp ((hw i).sub (hw 0))).mul
      (Kernel.cut_smooth.comp ((hw m).sub (hw i)))).sub (chiT_plot Kernel.cut_smooth m w hw)
  intro I
  simpa only [Rpart,Pi.neg_apply,coeffC,neg_one_zsmul] using
    ((((hχd.mul (hw m)).zsmul ((-1:ℤ)^m)).add hsum).zsmul (-1)) I


theorem simplex_integrand_smooth (hC : S.C.FinitePatterns) {a : Form X ℝ} {f : Form X D}
    (ha : S.FormSmooth a) (hf : S.FormSmooth f) (m : ℕ) (B : ℝ)
    {b : ℤ → X} (hb : FiniteJumps b) (I : Finset ℤ) :
    SmoothFamily fun (g : Fin (m+1) → Gh) w => simplex (w 0+B) m (S.integrand m a f b g) w I := by
  have h := S.simplexLabel_rows hC (fun _ : PUnit.{v+1} => b) (s:=hb.toFinset)
    (fun _ _ hj => hb.mem_toFinset.mpr hj) ha hf m B I
  simpa only [S.simplexLabel_lab] using h.reindex (fun g => (PUnit.unit,lab S b (n:=m) g))

theorem simplex_const_integrand_smooth (hC : S.C.FinitePatterns) {a : Form X ℝ} {f : Form X D}
    (ha : S.FormSmooth a) (hf : S.FormSmooth f) (m : ℕ) (U : ℝ)
    {b : ℤ → X} (hb : FiniteJumps b) (I : Finset ℤ) :
    SmoothFamily fun (g : Fin (m+1) → Gh) w => simplex U m (S.integrand m a f b g) w I := by
  let κ := (ℤ → X) × (ℤ → X)
  let g : κ → Fin (m+1) → Gh := fun y => S.labRepresentative b y
  have h := S.integrand_rows hC (fun _ : κ => b)
    (s:=hb.toFinset) (fun _ _ hj => hb.mem_toFinset.mpr hj) g ha hf
  have hp : SmoothFamily.Plot (fun _ => U) := fun _ _ => contDiff_const
  have hsm := simplex_rows (fun y => S.integrand m a f b (g y)) h m (U:=fun _ => U) (fun w hw => hp w hw) I
  have he (y : Fin (m+1) → Gh) : S.integrand m a f b (g (lab S b y)) = S.integrand m a f b y := by
    simp only [integrand_eq,g,S.lab_representative]
  simpa only [he] using hsm.reindex (fun y => lab S b (n:=m) y)

theorem FormSmooth.cov (hC : S.C.FinitePatterns) {f : Form X D} (hf : S.FormSmooth f) :
    S.FormSmooth (fun L => Ops.cov (S.C.liftForm D (S.lift L) 0) (f L)) := by
  intro ι L s h
  have h₁ := S.form_rows (A:=D) hC L h 0
  have h₂ : RowsSmooth (fun i => f (L i)) := hf L s h
  exact h₂.diff.add (h₁.mul h₂)

omit [CompleteSpace A] in
private theorem FormSmooth.zero : S.FormSmooth (0 : Form X A) :=
  fun {_} _ _ _ _ => SmoothFamily.zero

omit [CompleteSpace A] in
private theorem FormSmooth.zsmul {f : Form X A} (hf : S.FormSmooth f) (n : ℤ) :
    S.FormSmooth (n • f) := by
  intro ι L s h
  exact (show RowsSmooth (fun i => f (L i)) from hf L s h).zsmul n

omit [CompleteSpace A] in
private theorem FormSmooth.sub {f g : Form X A} (hf : S.FormSmooth f) (hg : S.FormSmooth g) :
    S.FormSmooth (f - g) := by
  intro ι L s h
  exact (show RowsSmooth (fun i => f (L i)) from hf L s h).sub (hg L s h)

private theorem faceL_smooth (hC : S.C.FinitePatterns) (k : ℕ) (u : List Letter) :
    S.FormSmooth (S.faceL k u) := by
  induction u generalizing k with
  | nil => exact FormSmooth.one S
  | cons l u ih =>
    have hconcat (j : ℕ) : S.FormSmooth (concat (letterLen l) (S.letterForm l) (S.faceL j u)) :=
      FormSmooth.concat S (S.letterForm_smooth hC l) (ih j) (letterLen l)
    intro ι L s hb I
    cases l with
    | h =>
      by_cases hk : k = 1
      · rw [Setting.faceL,ite_eq_left hk]
        exact FormSmooth.zsmul S (S.evList_smooth hC u) ((-1:ℤ)^(listLen u * letterPar .h)) L s hb I
      · rw [Setting.faceL,ite_eq_right hk]
        exact FormSmooth.zsmul S (hconcat (k-letterLen .h)) ((-1:ℤ)^(listLen u * letterPar .h)) L s hb I
    | y =>
      by_cases hk : k = 1
      · rw [Setting.faceL,ite_eq_left hk]
        exact FormSmooth.zero (A:=ℝ) S L s hb I
      · rw [Setting.faceL,ite_eq_right hk]
        exact FormSmooth.zsmul S (hconcat (k-letterLen .y)) ((-1:ℤ)^(listLen u * letterPar .y)) L s hb I
    | o =>
      rw [Setting.faceL]
      exact FormSmooth.zsmul S (hconcat (k-letterLen .o)) ((-1:ℤ)^(listLen u * letterPar .o)) L s hb I

theorem faceE_smooth (hC : S.C.FinitePatterns) (k : ℕ) (x : Word) :
    S.FormSmooth (S.faceE k x) := by
  intro ι L s h
  unfold faceE Finsupp.sum
  apply RowsSmooth.sum
  intro j _
  have hface : RowsSmooth (fun i => S.faceL k (FreeMonoid.toList j) (L i)) :=
    S.faceL_smooth hC k _ L s h
  exact hface.zsmul _

theorem interior_smooth (hC : S.C.FinitePatterns) (m : ℕ) {a : Form X ℝ}
    (ha : S.FormSmooth a) : S.FormSmooth (S.interior m a) := by
  intro ι L s h
  have hy := S.y_rows hC L h 0 m
  have hA : RowsSmooth (fun i => a (L i)) := ha L s h
  exact (hA.diff.sub (hy.mul hA)).zsmul _

theorem cut_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (m : ℕ) {a : Form X ℝ}
    (ha : S.FormSmooth a) : S.FormSmooth (cut χ m a) := by
  intro ι L s h
  exact (show RowsSmooth (fun i => a (L i)) from ha L s h).scale (chiT_plot hχ m)

theorem cutIdentityCoeff_smooth (hC : S.C.FinitePatterns) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (m : ℕ) (j : Fin 3 ⊕ ℕ) : S.FormSmooth (cutIdentityCoeff S χ m j) := by
  cases j with
  | inl j =>
    fin_cases j
    · change S.FormSmooth (if m = 0 then S.ev (Word.gen .o) - 1 else 0)
      by_cases h : m = 0
      · rw [ite_eq_left h]
        exact FormSmooth.sub S (S.ev_smooth hC _) (FormSmooth.one S)
      · rw [ite_eq_right h]
        exact FormSmooth.zero S
    · exact S.interior_smooth hC m (S.cut_smooth hχ m (S.coeffW_smooth hC m))
    · exact S.cut_smooth hχ m (S.ev_smooth hC _)
  | inr i =>
    exact FormSmooth.zsmul S (FormSmooth.concat S (S.cut_smooth hχ i (S.coeffW_smooth hC i))
      (S.cut_smooth hχ (m-i) (S.coeffW_smooth hC (m-i))) i) _


private theorem rawK_rows (hC : S.C.FinitePatterns) {ι : Type*} (L : ι → ℤ → X)
    {s : Finset ℤ} (h : CommonJumps L s) (m : ℕ) (l : ℤ) :
    RowsSmooth (fun a w => Kernel.K S.C (S.lift (L a)) w m l) := by
  induction m using Nat.strong_induction_on generalizing l with
  | h m ih =>
    match m with
    | 0 =>
      simp only [Kernel.K.eq_1,Conn.omega]
      exact ((S.form_rows_real hC L h l).diff).sub (RowsSmooth.constant 1)
    | 1 =>
      simp only [Kernel.K.eq_2,Conn.omega]
      exact (S.y_rows hC L h l (l+1)).mul (((S.form_rows_real hC L h (l+1)).diff).sub (RowsSmooth.constant 1))
    | m+2 =>
      simp only [Kernel.K.eq_3]
      exact ((S.y_rows hC L h l (l+1)).mul (ih (m+1) (by omega) (l+1))).sub
        (RowsSmooth.sum _ fun i _ => (ih (min i m) (by omega) (l+2)).mul (ih (m-i) (by omega) (l+2+i)))

private theorem rawW_rows (hC : S.C.FinitePatterns) {ι : Type*} (L : ι → ℤ → X)
    {s : Finset ℤ} (h : CommonJumps L s) (m : ℕ) (l : ℤ) :
    RowsSmooth (fun a w => Kernel.W S.C (S.lift (L a)) w m l) := by
  cases m with
  | zero => exact RowsSmooth.constant 0
  | succ m => exact (S.rawK_rows hC L h m (l+1)).zsmul _

private theorem rawR_rows (hC : S.C.FinitePatterns) {ι : Type*} (L : ι → ℤ → X)
    {s : Finset ℤ} (h : CommonJumps L s) (m : ℕ) (l : ℤ) :
    RowsSmooth (fun a w => Kernel.R S.C (S.lift (L a)) w m l) := by
  have hd : RowsSmooth (fun _ : ι => fun w => Kernel.dcut w l m) :=
    (RowsSmooth.constant (dv (l+m)-dv l : Gr ℝ)).scale (fun w hw =>
      Kernel.cut_smooth.deriv'.comp ((hw (l+m)).sub (hw l)))
  have hl (i : ℤ) (n : ℕ) : SmoothFamily.Plot (fun w => Kernel.cut (Kernel.len w i n)) :=
    fun w hw => Kernel.cut_smooth.comp ((hw (i+n)).sub (hw i))
  have hgap (i : ℕ) : SmoothFamily.Plot (fun w => Kernel.cut (Kernel.len w l i)*Kernel.cut (Kernel.len w (l+i) (m-i))-
      Kernel.cut (Kernel.len w l m)) := fun w hw => ((hl l i w hw).mul (hl (l+i) (m-i) w hw)).sub (hl l m w hw)
  simpa only [Kernel.R,neg_one_zsmul] using
    (((hd.mul (S.rawW_rows hC L h m l)).zsmul ((-1:ℤ)^m)).add
      (RowsSmooth.sum (Finset.range (m+1)) fun i _ => (((S.rawW_rows hC L h i l).mul
        (S.rawW_rows hC L h (m-i) (l+i))).scale (hgap i)).zsmul ((-1:ℤ)^(m-i)))).zsmul (-1)

private theorem connection_rows (hC : S.C.FinitePatterns) {ι : Type*} (L : ι → ℤ → X)
    {s : Finset ℤ} (h : CommonJumps L s) (m : ℕ) (l : ℤ) :
    RowsSmooth (fun a w => Kernel.connection S.C (S.lift (L a)) w m l) := by
  intro I
  by_cases hI : I.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hI
    simp only [Kernel.connection,oneForm_singleton]
    by_cases hi : i < l
    · simp only [ite_eq_left hi]
      have h₁ := S.form_rows_real hC L h l {i}
      have h₂ := S.logZ_rows hC L h l (l+m) ∅
      simp only [Conn.form,oneForm_singleton] at h₁
      simp only [Gr.scalar_apply] at h₂
      exact h₁.add (h₂.pd i)
    · simp only [ite_eq_right hi]
      exact SmoothFamily.zero
  · simp only [Kernel.connection,oneForm_of_card_ne _ hI]
    exact SmoothFamily.zero

theorem DRpart_smooth (hC : S.C.FinitePatterns) (m : ℕ) : S.FormSmooth (S.DRpart m) := by
  intro ι L s h
  have hR := S.rawR_rows hC L h m 0
  have hd : RowsSmooth (fun a => Gr.oldD 0 (fun w => Kernel.R S.C (S.lift (L a)) w m 0)) := by
    intro I
    simp only [Gr.oldD,Gr.mk_apply]
    exact SmoothFamily.sum _ (fun i _ => ((hR (I.erase i)).pd i).zsmul _)
  exact hd.add ((S.connection_rows hC L h m 0).mul hR)

theorem kernelS_smooth (hC : S.C.FinitePatterns) (m : ℕ) (l : ℤ) :
    S.FormSmooth (fun b w => Kernel.S S.C (S.lift b) w m l) := by
  intro ι L s h
  have hR := S.rawR_rows hC L h m l
  have hd : RowsSmooth (fun a => Gr.oldD l (fun w => Kernel.R S.C (S.lift (L a)) w m l)) := by
    intro I
    simp only [Gr.oldD,Gr.mk_apply]
    exact SmoothFamily.sum _ (fun i _ => ((hR (I.erase i)).pd i).zsmul _)
  have h₀ := (hd.add ((S.connection_rows hC L h m l).mul hR)).zsmul ((-1:ℤ)^m)
  have h₁ := RowsSmooth.sum (Finset.range (m+1)) fun i _ =>
    (((S.rawW_rows hC L h i l).mul (S.rawR_rows hC L h (m-i) (l+i))).scale
      (c := fun w => Kernel.cut (Kernel.len w l i)) (fun w hw =>
        Kernel.cut_smooth.comp ((hw (l+i)).sub (hw l)))).zsmul ((-1:ℤ)^(m-i))
  exact h₀.add h₁

theorem oddPiece_smooth [Countable X] (hC : S.C.FinitePatterns) (m : ℕ) (i : Option ℕ) : S.FormSmooth (S.oddPiece m i) := by
  intro ι L s h
  cases i with
  | none => exact (show RowsSmooth (fun a => S.DRpart m (L a)) from S.DRpart_smooth hC m L s h).zsmul _
  | some i => exact (show RowsSmooth (fun a => S.WRpart m i (L a)) from FormSmooth.concat S
      (S.Wpart_smooth hC i) (S.Rpart_smooth hC (m-i)) i L s h).zsmul _

end Setting
end Bost.Index
