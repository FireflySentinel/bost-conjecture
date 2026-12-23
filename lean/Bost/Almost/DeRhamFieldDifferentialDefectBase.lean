module

public import Bost.Almost.DeRhamFieldDefect
public import Bost.Almost.DeRhamFieldOdd
public import Bost.Almost.DeRhamDifferentialPolynomialError
public import Bost.Almost.DeRhamPolynomialContinuity
public import Bost.Almost.DeRhamCompatibleGraphRank

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

theorem scalarTranslate_module {Q : Type*} [Group Q] [TopologicalSpace Q]
    {len : ContinuousLength Q} {E : BanachPair ℂ ℂ}
    (W : WeightedBanachPairAction len E
      (IsometricAction.trivial : IsometricAction ℂ Q ℂ).toMonoidHom)
    (hL : ∀ a y, E.left a y = a • y) (hR : ∀ a x, E.right a x = a • x)
    {T : E.Operator} (hT : E.IsModuleOperator T) (g : Q) : E.IsModuleOperator (W.translate g T) := by
  constructor
  · intro a y
    rw [hL,hL,map_smul]
  · intro a x
    rw [hR,hR,map_smul]
  · intro y x
    rw [W.translate_left,W.translate_right]
    let u := W.leftAction.action g⁻¹ y
    let v := W.rightAction.action g⁻¹ x
    have hl : W.leftAction.action g u = y := act_act_inv _ _ _
    have hr : W.rightAction.action g v = x := act_act_inv _ _ _
    have h₁ := W.pairing_compatible g (T.1 u) v
    have h₂ := W.pairing_compatible g u (T.2 v)
    rw [hr] at h₁
    rw [hl] at h₂
    exact h₁.trans ((hT.pairing u v).trans h₂.symm)

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    {M : ℝ} (hM : 0 ≤ M) (ht₁ : ∀ z, 0 ≤ t z) (ht₂ : ∀ z, t z ≤ M)

local instance expLeftDifferential : ∀ z, Fact (1 ≤ ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance expMixedDifferential : ∀ z, (ENNReal.ofReal (p z)).HolderConjugate
    (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local instance expPairDifferential : ∀ z, (ENNReal.ofReal ((leftJRightWeight t p hp1 z).2.val)).HolderConjugate
    (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "n" => C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1
local notation:max "hG" z:max => C.deRhamFieldGraphBound t a p q ht ha hp hq hp1 hq1 z
local notation:max "hA" z:max => C.deRhamFieldAmbientBound t a p q ht ha hp hq hp1 hq1 z
local notation "A" => C.deRhamFieldAction (leftJRightWeight t p hp1) (leftJWeight t q hq1)
  (ht.prodMk (hp.subtype_mk fun z => zero_lt_one.trans (hp1 z))) (continuous_leftJWeight t q ht hq hq1)
  (fun _ => rfl) hM ht₁ ht₂

local notation:max "P" z:max => ENNReal.ofReal (p z)
local notation:max "Q₀" z:max => ENNReal.ofReal (q z)
local notation:max "S" z:max g:max => C.deRhamDifferentialGroupFirst (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hA z) g
local notation:max "H" z:max g:max => C.deRhamDifferentialGroupSecond (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hA z) g
local notation:max "T" z:max g:max => FieldPair.OperatorFamily.fiberDefect A D z g

omit [IsTopologicalGroup Q] in
theorem deRhamFieldDifferentialDefect_right (z : Z) (g : Q) (x : C.Edom (t z) (P z)) :
    ((T z g).2 x).val = (S z g x.val.1,H z g x.val.1-S z g x.val.2) := by
  have hn := C.deRhamFieldCorrectionCount_ne_zero t a p q ht ha hp hq hp1 hq1
  have h₀ : (T z g).2 x = ((A).fiberGroup (F) z).rightAction.action g
      (((D).fiber z).2 (((A).fiberGroup (F) z).rightAction.action g⁻¹ x)) - ((D).fiber z).2 x :=
    congrArg (fun y => y - ((D).fiber z).2 x) (((A).fiberGroup (F) z).translate_right g ((D).fiber z) x)
  have hU : ((A).fiberGroup (F) z).rightAction.action =
      (C.deRhamRightActionAt (s := t z) (p := P z) (ht₁ z) ENNReal.ofReal_ne_top).action := rfl
  rw [hU] at h₀
  have hm : ((C.deRhamRightActionAt (s := t z) (p := P z) (ht₁ z) ENNReal.ofReal_ne_top).action g
      (C.deRhamCorrectedD (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hG z)
        ((C.deRhamRightActionAt (s := t z) (p := P z) (ht₁ z) ENNReal.ofReal_ne_top).action g⁻¹ x)) -
      C.deRhamCorrectedD (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hG z) x).val =
      (S z g x.val.1,H z g x.val.1-S z g x.val.2) :=
    C.deRhamDifferentialGroup_matrix (t := t z) (p := P z) (ENNReal.one_lt_ofReal.mpr (hp1 z))
      ENNReal.ofReal_ne_top (a z) n (hG z) (hA z) (ht₁ z) hn g x
  have hD (y : C.Edom (t z) (P z)) : ((D).fiber z).2 y =
      C.deRhamCorrectedD (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hG z) y :=
    congrArg (fun f : C.Edom (t z) (P z) →L[ℂ] C.Edom (t z) (P z) => f y)
      (C.deRhamFieldCorrectedDifferential_right t a p q ht ha hp hq hp1 hq1 z)
  have h₁ := h₀.trans (congrArg₂ (fun u v : C.Edom (t z) (P z) => u - v)
    (congrArg ((C.deRhamRightActionAt (s := t z) (p := P z) (ht₁ z) ENNReal.ofReal_ne_top).action g)
      (hD ((C.deRhamRightActionAt (s := t z) (p := P z) (ht₁ z) ENNReal.ofReal_ne_top).action g⁻¹ x))) (hD x))
  exact (congrArg Subtype.val h₁).trans hm

omit [IsTopologicalGroup Q] in
private theorem deRhamFieldDifferentialDefect_module (z : Z) (g : Q) :
    ((F).fiberPair z).IsModuleOperator (T z g) :=
  isModuleOperator_sub (scalarTranslate_module ((A).fiberGroup (F) z) (fun _ _ => rfl) (fun _ _ => rfl)
    ((D).module_fiber z) g) ((D).module_fiber z)

omit [IsTopologicalGroup Q] in
include hM ht₁ ht₂ in
theorem deRhamFieldDifferentialDefect_polynomial_approx (g₀ : Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ U ∈ 𝓝 g₀, ∀ g ∈ U, ∀ z,
      ‖S z g-(C.differentialGroupFirstPolynomial (a z) n N g).op (t z) (P z) ENNReal.ofReal_ne_top‖ ≤ ε ∧
      ‖H z g-(C.differentialGroupSecondPolynomial (a z) n N g).op (t z) (P z) ENNReal.ofReal_ne_top‖ ≤ ε := by
  let r := C.deRhamCorrectionBound t a p q ht ha hp hq hp1 hq1
  obtain ⟨hr0,hr,hrz⟩ := C.deRhamFieldAmbientUniform t a p q ht ha hp hq hp1 hq1
  let I₁ := 1+(1-r)⁻¹
  let K := 2*I₁+1
  have hI : 0 ≤ I₁ := by dsimp [I₁]; positivity [show r < 1 from hr]
  obtain ⟨A₀,hA₀⟩ := (isCompact_univ : IsCompact (univ : Set Z)).exists_bound_of_continuousOn ha.continuousOn
  have ha' (z : Z) : |a z| ≤ |A₀| := by
    rw [← Real.norm_eq_abs]
    exact (hA₀ z (mem_univ z)).trans (le_abs_self _)
  have hn := C.deRhamFieldCorrectionCount_ne_zero t a p q ht ha hp hq hp1 hq1
  obtain ⟨R,hR,hRz⟩ := C.exists_correctionRemainderPolynomial_bound M |A₀| (abs_nonneg A₀) n hn
  have hRem (z : Z) := hRz (t z) (a z) (P z) ENNReal.ofReal_ne_top
    ((abs_of_nonneg (ht₁ z)).trans_le (ht₂ z)) (ha' z) (hA z)
  let T₀ := I₁^n*R+1
  have hT₀ : 0 < T₀ := by dsimp [T₀]; positivity
  let L := C.orbitLength g₀+1
  let G := {g : Q | C.orbitLength g < L}
  let lam₀ := Real.exp (2*M*L)+1
  let η := min 1 (ε/(lam₀*(2*T₀+1)))
  have hNeighborhood : G ∈ 𝓝 g₀ :=
    (C.orbitLength.continuous_toFun.continuousAt).eventually_lt_const (lt_add_one _)
  have hη : 0 < η := lt_min one_pos (div_pos hε (by dsimp [lam₀]; positivity))
  have hlimit : Tendsto (fun N : ℕ => ((n:ℝ)*K^n*I₁*R)*r^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ r from hr0) (show r < 1 from hr)).const_mul ((n:ℝ)*K^n*I₁*R)
  have hlarge := (hlimit.eventually_lt_const hη).and (eventually_ge_atTop (1:ℕ))
  obtain ⟨N,hN,hN₀⟩ := hlarge.exists
  refine ⟨N,G,hNeighborhood,?_⟩
  intro g hg z
  let T₁ := C.deRhamCorrectedT ENNReal.ofReal_ne_top (a z) n (hA z)
  let T₂ := (C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE (a z) n N).op
    (t z) (P z) ENNReal.ofReal_ne_top
  have hE : ‖T₁-T₂‖ ≤ η := (C.correctedTPolynomial_error ENNReal.ofReal_ne_top (a z) n hr
    (hrz z) (hRem z) (Nat.ne_of_gt hN₀)).trans hN.le
  have hB₁ : ‖T₁‖ ≤ I₁^n*R := C.correctedT_norm_bound ENNReal.ofReal_ne_top (a z) n hr (hrz z) (hRem z) hn
  have hB₂ : ‖T₂‖ ≤ T₀ := by
    rw [show T₂ = T₁-(T₁-T₂) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hB₁ (hE.trans (min_le_left _ _)))
  have hC : Real.exp (2*|t z| * C.orbitLength g)+1 ≤ lam₀ := by
    dsimp [lam₀]
    refine add_le_add (Real.exp_le_exp.mpr ?_) le_rfl
    have hg' : C.orbitLength g ≤ L := (show C.orbitLength g < L from hg).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((abs_of_nonneg (ht₁ z)).trans_le (ht₂ z)) (by norm_num))
      hg' (C.orbitLength.nonneg g) (by positivity)
  have herr := C.differentialGroupPolynomial_error ENNReal.ofReal_ne_top (a z) n N
    (hA z) g η T₀ hE (hB₁.trans (le_add_of_nonneg_right zero_le_one)) hB₂
  have hlam : 0 ≤ lam₀ := by dsimp [lam₀]; positivity
  have hηb : lam₀*(2*T₀+1)*η ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by dsimp [lam₀]; positivity)).mp (min_le_right _ _)
  refine ⟨herr.1.trans ((mul_le_mul_of_nonneg_right hC hη.le).trans ?_),
    herr.2.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans ?_)⟩
  · refine (mul_le_mul_of_nonneg_right ?_ hη.le).trans hηb
    exact le_mul_of_one_le_right hlam (by linarith)
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ hη.le).trans hηb
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hlam

omit [IsTopologicalGroup Q] in
theorem deRhamFieldDifferentialDefect_rank_error (z : Z) (g : Q) {m : ℕ} (u : Fin m → (F).R.Core)
    (b : Fin m → (F).L.Core) {δ : ℝ}
    (hS : ‖S z g-C.plainRank (s := t z) (p := P z) (fun i => C.testFormGraphEmb (u i))
      (fun i => C.testDualGraphEmb (s := t z) (p := P z) (q := Q₀ z) (b i))‖ ≤ δ)
    (hH : ‖H z g-C.plainRankDefect (s := t z) (p := P z) (fun i => C.testFormGraphEmb (u i))
      (fun i => C.testDualGraphEmb (s := t z) (p := P z) (q := Q₀ z) (b i))‖ ≤ δ) :
    ‖T z g-∑ i, ((F).fiberPair z).rankOne ((F).R.emb z (u i)) ((F).L.emb z (b i))‖ ≤ 3*δ := by
  have hm := C.deRhamFieldDifferentialDefect_module t a p q ht ha hp hq hp1 hq1 hM ht₁ ht₂ z g
  have hright := C.deRhamFieldDifferentialDefect_right t a p q ht ha hp hq hp1 hq1 hM ht₁ ht₂ z g
  have hleft := C.plainGraph_left_matrix (q := Q₀ z) (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top
    _ hm _ _ hright
  exact C.plainGraph_pair_rank_error (q := Q₀ z) (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top
    (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (b i))
    _ _ _ hright hleft hS hH

end Chart
end Bost.Lafforgue
