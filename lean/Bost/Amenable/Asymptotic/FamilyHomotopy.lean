module

public import Bost.Amenable.Asymptotic.FamilyData
public import Bost.Amenable.Asymptotic.CompactDistance
public import Bost.Amenable.Asymptotic.PointwiseUnit
public import Bost.Amenable.Asymptotic.MovingCentral
public import Bost.Amenable.Asymptotic.QuasicentralExistence
public import Bost.Amenable.Asymptotic.Representation
public import Bost.Amenable.Asymptotic.SuspensionMorphism
public import Bost.Amenable.Asymptotic.UnitHomotopy
public import Bost.Amenable.Asymptotic.Extension

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement OAI.Pureness

local notation "T" => Set.Ici (1 : ℝ)

variable {G J M A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [NonUnitalCStarAlgebra J]
  [SeparableSpace J] [CStarAlgebra M] [NonUnitalCStarAlgebra A] [SeparableSpace A]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem isClosed_tendsto_unit_mul (u : T → M) (hu : ∀ t, ‖u t‖ ≤ 1)
    (αM : IsometricAction ℂ G C(I, M)) [αM.PreservesStar] :
    IsClosed {X : contFns αM |
      Tendsto (fun t => ContinuousMap.const I (u t) * X.val t - X.val t) atTop (𝓝 0)} ∧
    IsClosed {X : contFns αM |
      Tendsto (fun t => ContinuousMap.const I (u t) * X.val t -
        X.val t * ContinuousMap.const I (u t)) atTop (𝓝 0)} := by
  have hc (t : T) : ‖ContinuousMap.const I (u t)‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => hu t
  have key (L : T → C(I, M) → C(I, M)) (hL : ∀ t x y, L t (x - y) = L t x - L t y)
      (hLn : ∀ t x, ‖L t x‖ ≤ 2 * ‖x‖) :
      IsClosed {X : contFns αM | Tendsto (fun t => L t (X.val t)) atTop (𝓝 0)} := by
    refine isClosed_of_closure_subset fun X hX => ?_
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨Y, hY, hXY⟩ := Metric.mem_closure_iff.mp hX (ε / 4) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hY (ε / 4) (by positivity)] with t ht
    rw [dist_zero_right] at ht ⊢
    have h1 : ‖X.val t - Y.val t‖ ≤ dist X Y := by
      rw [dist_eq_norm]
      exact (X.val - Y.val).norm_coe_le_norm t
    have e : L t (X.val t) = L t (X.val t - Y.val t) + L t (Y.val t) := by
      rw [hL, sub_add_cancel]
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    refine lt_of_le_of_lt (add_le_add ((hLn _ _).trans (mul_le_mul_of_nonneg_left h1 zero_le_two))
      le_rfl) ?_
    linarith
  refine ⟨key (fun t x => ContinuousMap.const I (u t) * x - x) (fun t x y => ?_) (fun t x => ?_),
    key (fun t x => ContinuousMap.const I (u t) * x - x * ContinuousMap.const I (u t))
      (fun t x y => ?_) (fun t x => ?_)⟩
  · rw [mul_sub]
    abel
  · refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hc t)))
      le_rfl
  · rw [mul_sub, sub_mul]
    abel
  · refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hc t)))
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hc t)))

theorem exists_familyHomotopy (αJ : IsometricAction ℂ G J) [αJ.StronglyContinuous]
    [αJ.PreservesStar] (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)
    (hι : Function.Injective ι) (hideal : ∀ (x : M) (k : J), ∃ k' : J, ι k' = x * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) (αA : IsometricAction ℂ G A) [αA.StronglyContinuous]
    (β : A →⋆ₙₐ[ℂ] C₀(openCube 1, ℂ)) (hβ : ∀ g a, β (αA g a) = β a) {m n P Q : M}
    (U : contFns αM) (h : FamilyData αM ι m n P Q U.val) (hP : P ∈ contElems αM)
    (hQ : Q ∈ contElems αM) (S₀ : Set M) (hS₀ : IsSeparable S₀)
    (hS₀c : ∀ x ∈ S₀, x ∈ contElems αM) :
    ∃ (v : QuasicentralUnit αJ ι S₀) (r₀ : T → ℝ), HasContinuousBound r₀ ∧
      ∀ r : T → T, Continuous r →
      (∀ t, r₀ t ≤ r t) →
      ∃ Φ : AsymptoticMorphism (suspensionAction αA 1) (sectionAction (J := I) αJ),
        ∀ (f : C₀(openCube 1, ℂ)) (a : A) (ρ : I), Tendsto (fun t =>
          ι (Φ.map t (scalarCoefficientSection f a) ρ) -
            cfc (extendZero cubeCoordinate f) (ι (v.unit (r t))) *
              (cfc (extendZero cubeCoordinate (β a)) (segmentWeight (1 - m) U.val t ρ) *
                (P * Q))) atTop (𝓝 0) := by
  let : PartialOrder M := CStarAlgebra.spectralOrder _
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing _
  let : PartialOrder J := CStarAlgebra.spectralOrder _
  let : StarOrderedRing J := CStarAlgebra.spectralOrderedRing _
  have hm : 0 ≤ m := by
    obtain ⟨b, hb⟩ := h.product.positive_left
    rw [hb]
    exact star_mul_self_nonneg _
  have msa : IsSelfAdjoint m := .of_nonneg hm
  have hm1 : m ≤ 1 := by
    have h1 : ‖m * m‖ ≤ 1 := by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ msa.mul_self_nonneg).mpr ?_
      rw [← h.product.square]
      obtain ⟨b, hb⟩ := h.product.positive_right
      have nsa : IsSelfAdjoint n := hb ▸ IsSelfAdjoint.star_mul_self b
      exact le_add_of_nonneg_right nsa.mul_self_nonneg
    rw [msa.norm_mul_self] at h1
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hm).mp (by nlinarith [norm_nonneg m])
  have hh : IsSelfAdjoint (1 - m) := (IsSelfAdjoint.one M).sub msa
  have hhn : ‖1 - m‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr hm1)).mpr (sub_le_self _ hm)
  have hhG : 1 - m ∈ contElems αM := sub_mem (one_mem _) h.product.continuous_left
  have hU (t : T) : IsSelfAdjoint (U.val t) := by
    obtain ⟨b, hb⟩ := h.positive t
    rw [hb]
    exact IsSelfAdjoint.star_mul_self b
  have hpq : P * Q ∈ contElems αM := mul_mem hP hQ
  obtain ⟨K, hK⟩ := exists_rangeIdeal ι hι hideal
  let q := K.quotientStarHom
  have hqc : Continuous q := K.quotientStarHom_continuous
  have F := h.pairFamily U.val.continuous K hK
  let π : C(I, M) →⋆ₐ[ℂ] C(I, K.Quotient) := ContinuousMap.compStarAlgHom I q hqc
  have hπc : Continuous π := ContinuousMap.continuous_postcomp (⟨q, hqc⟩ : C(M, K.Quotient))
  have : LocallyCompactSpace (openCube 1) := isOpen_openCube_one.locallyCompactSpace
  let e := cubeCoordinate
  have he : IsOpenEmbedding e := isOpenEmbedding_cubeCoordinate
  have he0 : (0 : ℝ) ∉ range e := zero_notMem_range_cubeCoordinate
  have he1 : (1 : ℝ) ∉ range e := one_notMem_range_cubeCoordinate
  have : (sectionAction (J := I) αM).PreservesStar := inferInstance
  let s (a : A) : contFns (sectionAction (J := I) αM) :=
    familySymbol αM U hh hhn hU h.norm_le e he hhG hpq (β a)
  have hsval (a : A) (t : T) : (s a).val t =
      cfc (extendZero e (β a)) (segmentWeight (1 - m) U.val t) *
        ContinuousMap.const I (P * Q) :=
    familySymbol_val αM U hh hhn hU h.norm_le e he hhG hpq (β a) t
  have hβc : Continuous β := AddMonoidHomClass.continuous_of_bound β 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le β x).trans_eq (one_mul _).symm
  have hsc : Continuous s :=
    (continuous_familySymbol αM U hh hhn hU h.norm_le e he hhG hpq).comp hβc
  have hπs (a : A) (t : T) : π ((s a).val t) = (F.symbol e he (β a)).val t := by
    have hW := isSelfAdjoint_segmentWeight (1 - m) U.val hh hU t
    have e1 : π (cfc (extendZero e (β a)) (segmentWeight (1 - m) U.val t)) =
        cfc (extendZero e (β a)) (π (segmentWeight (1 - m) U.val t)) :=
      StarAlgHom.map_cfc (S := ℂ) π (extendZero e (β a)) (segmentWeight (1 - m) U.val t)
        (continuous_extendZero e he (β a)).continuousOn hπc hW.isStarNormal
        (hW.map π).isStarNormal
    have e2 : π (segmentWeight (1 - m) U.val t) =
        segmentWeight (q (1 - m)) (fun t => q (U.val t)) t := by
      refine ContinuousMap.ext fun ρ => ?_
      change q (((ρ : ℝ) : ℂ) • (1 - m) + ((1 - (ρ : ℝ) : ℝ) : ℂ) • U.val t) = _
      rw [map_add, map_smul, map_smul]
      rfl
    have e3 : π (ContinuousMap.const I (P * Q)) = ContinuousMap.const I (q P * q Q) :=
      ContinuousMap.ext fun _ => map_mul q P Q
    rw [hsval, map_mul, e1, e2, e3, F.symbol_val]
  let Dmul (z : A × A) : contFns (sectionAction (J := I) αM) := s (z.1 * z.2) - s z.1 * s z.2
  let Dstar (a : A) : contFns (sectionAction (J := I) αM) := s (star a) - star (s a)
  let Dinv (z : G × A) : contFns (sectionAction (J := I) αM) :=
    translateHom (sectionAction (J := I) αM) z.1 (s z.2) - s z.2
  have hDmulc : Continuous Dmul := (hsc.comp continuous_mul).sub
    ((hsc.comp continuous_fst).mul (hsc.comp continuous_snd))
  have hDstarc : Continuous Dstar := (hsc.comp continuous_star).sub hsc.star
  have hDinvc : Continuous Dinv := by
    refine Continuous.sub ?_ (hsc.comp continuous_snd)
    refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    let tr (g : G) := translateHom (sectionAction (J := I) αM) g
    have h1 : Tendsto (fun z : G × A => ‖s z.2 - s z₀.2‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((hsc.comp continuous_snd).tendsto z₀)
    have h2c : Continuous fun g : G => tr g (s z₀.2) := by
      have h : Continuous fun g : G => translateFun (sectionAction (J := I) αM) g (s z₀.2).val :=
        (s z₀.2).property
      exact h.subtype_mk _
    have h2 : Tendsto (fun z : G × A => ‖tr z.1 (s z₀.2) - tr z₀.1 (s z₀.2)‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((h2c.comp continuous_fst).tendsto z₀)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3
    refine (norm_sub_le_norm_sub_add_norm_sub _ (tr z.1 (s z₀.2)) _).trans (add_le_add ?_ le_rfl)
    change ‖tr z.1 (s z.2) - tr z.1 (s z₀.2)‖ ≤ _
    rw [← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le (tr z.1) _
  have hπmul (z : A × A) : Tendsto (fun t => π ((Dmul z).val t)) atTop (𝓝 0) := by
    refine (F.tendsto_symbol_mul e he he0 he1 (β z.1) (β z.2)).congr fun t => ?_
    change _ = π ((s (z.1 * z.2)).val t - (s z.1).val t * (s z.2).val t)
    rw [map_sub π, map_mul π, hπs, hπs, hπs, map_mul β]
  have hπstar (a : A) : Tendsto (fun t => π ((Dstar a).val t)) atTop (𝓝 0) := by
    refine (F.tendsto_symbol_star e he he0 he1 (β a)).congr fun t => ?_
    change _ = π ((s (star a)).val t - star ((s a).val t))
    rw [map_sub π, map_star π, hπs, hπs, map_star β]
  have hπinv (z : G × A) : Tendsto (fun t => π ((Dinv z).val t)) atTop (𝓝 0) := by
    obtain ⟨g, a⟩ := z
    have hKg (x : M) (hx : x ∈ K.ideal) : αM g x ∈ K.ideal := by
      obtain ⟨k, rfl⟩ := (hK x).mp hx
      exact (hK _).mpr ⟨αJ g k, hιg g k⟩
    obtain ⟨τ, hτc, hτ⟩ := exists_quotientTranslate αM K g hKg
    have hq0 {x : M} (hx : x ∈ range ι) : q x = 0 := K.quotientStarHom_eq_zero.mpr ((hK x).mpr hx)
    have hlim {X : T → M} (hX : Tendsto X atTop (𝓝 0)) :
        Tendsto (fun t => q (X t)) atTop (𝓝 0) := by
      have h1 := (hqc.tendsto 0).comp hX
      rwa [map_zero] at h1
    have hn : 0 ≤ n := by
      obtain ⟨b, hb⟩ := h.product.positive_right
      rw [hb]
      exact star_mul_self_nonneg _
    have hkey (x : M) (hx : n * x ∈ range ι) : q ((1 - m) * x) = 0 :=
      K.quotientStarHom_eq_zero.mpr (one_sub_mul_mem K m n x hm h.product.square ((hK _).mpr hx))
    have hinv := F.tendsto_symbol_invariant e he he0 he1 τ hτc
      (by
        rw [hτ, ← sub_eq_zero, ← map_sub]
        refine hq0 ?_
        have e : αM g (1 - m) - (1 - m) = -(αM g m - m) := by
          rw [map_sub, map_one]
          abel
        rw [e]
        exact (hK _).mp (K.ideal.neg_mem ((hK _).mpr (h.product.invariant_left g))))
      (by
        refine (hlim (h.invariant g)).congr fun t => ?_
        rw [map_sub, hτ])
      (by
        rw [← map_one q, ← map_sub q, hτ, ← map_sub q, ← map_mul q, sub_sub_cancel]
        exact hq0 (h.product.invariant_first g))
      (by
        refine (hlim (h.invariant_first g)).congr fun t => ?_
        rw [map_mul, map_sub, map_one, map_sub, hτ])
      (by
        rw [hτ, ← map_sub q, ← map_mul q]
        exact hkey _ (h.product.invariant_second g))
      (fun t => by
        rw [hτ, ← map_sub q, ← map_mul q]
        exact hq0 (h.invariant_second g t))
      (β a)
    refine hinv.congr fun t => ?_
    change _ = π (sectionAction (J := I) αM g ((s a).val t) - (s a).val t)
    rw [map_sub π, ← hπs]
    refine congrArg (· - π ((s a).val t)) (ContinuousMap.ext fun ρ => ?_)
    change τ (q ((s a).val t ρ)) = q (αM g ((s a).val t ρ))
    exact hτ _
  obtain ⟨d, hd⟩ := exists_dense_seq A
  have : Nonempty G := ⟨1⟩
  obtain ⟨γ, hγ⟩ := exists_dense_seq G
  obtain ⟨enum, henum⟩ := exists_surjective_nat ((ℕ × ℕ) ⊕ ℕ ⊕ (ℕ × ℕ))
  let D (k : (ℕ × ℕ) ⊕ ℕ ⊕ (ℕ × ℕ)) : contFns (sectionAction (J := I) αM) :=
    Sum.elim (fun z => Dmul (d z.1, d z.2))
      (Sum.elim (fun i => Dstar (d i)) (fun z => Dinv (γ z.1, d z.2))) k
  have hDπ (k) : Tendsto (fun t => π ((D k).val t)) atTop (𝓝 0) := by
    rcases k with z | i | z
    · exact hπmul _
    · exact hπstar _
    · exact hπinv _
  have hjoint (X : contFns (sectionAction (J := I) αM)) :
      Continuous fun z : T × I => X.val z.1 z.2 :=
    continuous_eval.comp ((X.val.continuous.comp continuous_fst).prodMk continuous_snd)
  let S : Set M := S₀ ∪ ⋃ i : ℕ, range fun z : T × I => (s (d i)).val z.1 z.2
  have hS : IsSeparable S :=
    hS₀.union (IsSeparable.iUnion fun i => isSeparable_range (hjoint _))
  have hSc : ∀ x ∈ S, x ∈ contElems αM := by
    rintro x (hx | hx)
    · exact hS₀c x hx
    obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hx
    change Continuous fun g : G => αM g ((s (d i)).val z.1 z.2)
    have h : Continuous fun g : G => translateFun (sectionAction (J := I) αM) g (s (d i)).val :=
      (s (d i)).property
    exact (continuous_eval_const z.2).comp
      ((continuous_eval_const z.1).comp h)
  obtain ⟨v⟩ := exists_quasicentralUnit αJ αM ι hι hideal hιg S hS hSc
  have hcompact (k : ℕ) (X : contFns (sectionAction (J := I) αM)) :
      IsCompact ((fun z : T × I => X.val z.1 z.2) '' ({t : T | (t : ℝ) ≤ k} ×ˢ univ)) :=
    ((isCompact_time_window k).prod isCompact_univ).image (hjoint X)
  let bound (j : ℕ) (t' t : T) : ℝ :=
    max (‖ContinuousMap.const I (ι (v.unit t')) * (D (enum j)).val t - (D (enum j)).val t‖ -
        2 * ‖π ((D (enum j)).val t)‖)
      ‖ContinuousMap.const I (ι (v.unit t')) * (s (d j)).val t -
        (s (d j)).val t * ContinuousMap.const I (ι (v.unit t'))‖
  have hbound : ∀ (j k : ℕ), ∀ ε > (0 : ℝ), ∀ᶠ t' in atTop, ∀ t : T, (t : ℝ) ≤ k →
      bound j t' t ≤ ε := by
    intro j k ε hε
    have h1 := eventually_norm_unit_mul_sub_le_of_isCompact K hK hι v _
      (hcompact k (D (enum j))) hε
    have h2 := eventually_norm_unit_commutator_le_of_isCompact v hι _ (hcompact k (s (d j)))
      (by
        rintro _ ⟨z, -, rfl⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, z, rfl⟩)) hε
    filter_upwards [h1, h2] with t' ht1 ht2 t ht
    refine max_le (sub_le_iff_le_add.mpr ?_) ?_
    · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ρ => ?_
      change ‖ι (v.unit t') * (D (enum j)).val t ρ - (D (enum j)).val t ρ‖ ≤ _
      refine (ht1 _ ⟨(t, ρ), ⟨ht, mem_univ _⟩, rfl⟩).trans ?_
      rw [add_comm ε]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((π ((D (enum j)).val t)).norm_coe_le_norm ρ) zero_le_two) le_rfl
    · refine (ContinuousMap.norm_le _ hε.le).mpr fun ρ => ?_
      exact ht2 _ ⟨(t, ρ), ⟨ht, mem_univ _⟩, rfl⟩
  obtain ⟨r₀, hrb, hr₀⟩ := exists_reparametrization bound hbound
  refine ⟨v.restrict subset_union_left, fun t => max (r₀ t) t, hrb.max hasContinuousBound_val,
    fun r hr hrt => ?_⟩
  have hrtop : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun t => Subtype.coe_le_coe.mp ((le_max_right _ _).trans (hrt t)))
      tendsto_id
  have hb := hr₀ r fun t => (le_max_left _ _).trans (hrt t)
  let w := v.reparam r hr hrtop
  have hu (t : T) : ‖ι (w.unit t)‖ ≤ 1 := by
    rw [NonUnitalStarAlgHom.norm_map ι hι]
    exact w.norm_le_one t
  have hZ := isClosed_tendsto_unit_mul (fun t => ι (w.unit t)) hu (sectionAction (J := I) αM)
  have hDw (k) : Tendsto (fun t => ContinuousMap.const I (ι (w.unit t)) * (D k).val t -
      (D k).val t) atTop (𝓝 0) := by
    obtain ⟨j, rfl⟩ := henum k
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h2 := (hDπ (enum j)).norm
    rw [norm_zero] at h2
    filter_upwards [hb j (ε / 2) (half_pos hε),
      h2.eventually_lt_const (show (0 : ℝ) < ε / 8 by positivity)] with t ht ht2
    rw [dist_zero_right]
    have h3 := sub_le_iff_le_add.mp ((le_max_left _ _).trans ht)
    change ‖ContinuousMap.const I (ι (v.unit (r t))) * (D (enum j)).val t -
      (D (enum j)).val t‖ < ε
    exact lt_of_le_of_lt h3 (by linarith)
  have hmul (a b : A) : Tendsto (fun t => ContinuousMap.const I (ι (w.unit t)) *
      (Dmul (a, b)).val t - (Dmul (a, b)).val t) atTop (𝓝 0) := by
    refine closure_minimal (s := range (Prod.map d d)) ?_ (hZ.1.preimage hDmulc)
      ((hd.prodMap hd) (a, b))
    rintro _ ⟨z, rfl⟩
    exact hDw (Sum.inl z)
  have hstar (a : A) : Tendsto (fun t => ContinuousMap.const I (ι (w.unit t)) *
      (Dstar a).val t - (Dstar a).val t) atTop (𝓝 0) := by
    refine closure_minimal (s := range d) ?_ (hZ.1.preimage hDstarc) (hd a)
    rintro _ ⟨i, rfl⟩
    exact hDw (Sum.inr (Sum.inl i))
  have hinv (g : G) (a : A) : Tendsto (fun t => ContinuousMap.const I (ι (w.unit t)) *
      (Dinv (g, a)).val t - (Dinv (g, a)).val t) atTop (𝓝 0) := by
    refine closure_minimal (s := range (Prod.map γ d)) ?_ (hZ.1.preimage hDinvc)
      ((hγ.prodMap hd) (g, a))
    rintro _ ⟨z, rfl⟩
    exact hDw (Sum.inr (Sum.inr z))
  have hcom (a : A) : Tendsto (fun t => ContinuousMap.const I (ι (w.unit t)) * (s a).val t -
      (s a).val t * ContinuousMap.const I (ι (w.unit t))) atTop (𝓝 0) := by
    refine closure_minimal (s := range d) ?_ (hZ.2.preimage hsc) (hd a)
    rintro _ ⟨j, rfl⟩
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hb j (ε / 2) (half_pos hε)] with t ht
    rw [dist_zero_right]
    exact lt_of_le_of_lt ((le_max_right _ _).trans ht) (half_lt_self hε)
  have : (sectionAction (J := I) αJ).StronglyContinuous := sectionAction_continuous αJ
  have hzero (X : T → C(I, M)) (hX : ∀ t, X t = 0) :
      Tendsto (fun t => ContinuousMap.const I (ι (w.unit t)) * X t - X t) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun t => by rw [hX, mul_zero, sub_zero]
  obtain ⟨Ψ, -, hΨr, hΨmul, hΨadd, hΨsmul, hΨstar, hΨg, hΨf⟩ :=
    exists_movingCentralHom (A := A) (X := openCube 1) (sectionAction (J := I) αJ)
      (sectionAction (J := I) αM) (pointwiseHom ι) (pointwiseHom_injective ι hι)
      (exists_pointwiseHom_mul ι hι hideal)
      (fun g k => ContinuousMap.ext fun ρ => hιg g (k ρ)) s (pointwiseUnit w) hcom hmul
      (fun a b => hzero _ fun t => by
        have e : s (a + b) = s a + s b := by
          change familySymbol αM U hh hhn hU h.norm_le e he hhG hpq (β (a + b)) = _
          rw [map_add, familySymbol_add]
        rw [e]
        exact sub_self _)
      (fun c a => hzero _ fun t => by
        have e : s (c • a) = c • s a := by
          change familySymbol αM U hh hhn hU h.norm_le e he hhG hpq (β (c • a)) = _
          rw [map_smul, familySymbol_smul]
        rw [e]
        exact sub_self _)
      hstar αA
      (fun g a => by
        have e : s (αA g a) = s a := by
          change familySymbol αM U hh hhn hU h.norm_le e he hhG hpq (β (αA g a)) = _
          rw [hβ]
        rw [e]
        exact hinv g a)
      e he he0 he1
  choose Θ hΘ using fun x t => exists_pointwiseHom_eq ι hι ((Ψ x).val t)
    (fun ρ => by
      obtain ⟨y, hy⟩ := hΨr x t
      exact ⟨y ρ, DFunLike.congr_fun hy ρ⟩)
  have hiso : Isometry (pointwiseHom ι) := AddMonoidHomClass.isometry_of_norm _ fun x =>
    NonUnitalStarAlgHom.norm_map _ (pointwiseHom_injective ι hι) x
  have hn (x : C(I, J)) : ‖pointwiseHom ι x‖ = ‖x‖ :=
    NonUnitalStarAlgHom.norm_map _ (pointwiseHom_injective ι hι) x
  have hΘc (x) : Continuous (Θ x) :=
    hiso.isEmbedding.continuous_iff.mpr ((Ψ x).val.continuous.congr fun t => (hΘ x t).symm)
  let Θb (x : C₀(openCube 1, A)) : T →ᵇ C(I, J) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (Θ x) (hΘc x) ‖(Ψ x).val‖ fun t => by
      rw [← hn, hΘ]
      exact (Ψ x).val.norm_coe_le_norm t
  have hlim (X : contFns (sectionAction (J := I) αM))
      (hX : X ∈ (vanishing (sectionAction (J := I) αM)).ideal) (Y : T → C(I, J))
      (hY : ∀ t, pointwiseHom ι (Y t) = X.val t) : Tendsto Y atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h1 := ((mem_vanishing _ X).mp hX).norm
    rw [norm_zero] at h1
    refine h1.congr fun t => ?_
    rw [← hY, hn]
  obtain ⟨Φ, hΦ⟩ := exists_asymptoticMorphism_of_asymptoticHom (suspensionAction αA 1)
    (sectionAction (J := I) αJ) Θb
    (fun a b => hlim _ (hΨmul a b) _ fun t => by
      change pointwiseHom ι (Θ (a * b) t - Θ a t * Θ b t) = _
      rw [map_sub, map_mul, hΘ, hΘ, hΘ]
      rfl)
    (fun a b => by
      have h1 := hlim _ (hΨadd a b) (fun t => Θ (a + b) t - (Θ a t + Θ b t)) fun t => by
        rw [map_sub, map_add, hΘ, hΘ, hΘ]
        rfl
      exact h1.congr fun t => (sub_sub _ _ _).symm)
    (fun c a => hlim _ (hΨsmul c a) _ fun t => by
      change pointwiseHom ι (Θ (c • a) t - c • Θ a t) = _
      rw [map_sub, map_smul, hΘ, hΘ]
      rfl)
    (fun a => hlim _ (hΨstar a) _ fun t => by
      change pointwiseHom ι (Θ (star a) t - star (Θ a t)) = _
      rw [map_sub, map_star, hΘ, hΘ]
      rfl)
    (fun g a => hlim _ (hΨg g a (suspensionAction αA 1 g a) fun _ => rfl) _ fun t => by
      change pointwiseHom ι (Θ (suspensionAction αA 1 g a) t -
        sectionAction (J := I) αJ g (Θ a t)) = _
      rw [map_sub, hΘ, show pointwiseHom ι (sectionAction (J := I) αJ g (Θ a t)) =
        sectionAction (J := I) αM g (pointwiseHom ι (Θ a t)) from
          ContinuousMap.ext fun ρ => hιg g _, hΘ]
      rfl)
  refine ⟨Φ, fun f a ρ => ?_⟩
  let x := scalarCoefficientSection f a
  have h1 : Tendsto (fun t => pointwiseHom ι (Φ.map t x) - (Ψ x).val t) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h := (hΦ x).norm
    rw [norm_zero] at h
    refine h.congr fun t => ?_
    rw [← hΘ, ← map_sub, hn]
    rfl
  have h2 := h1.add (hΨf f a)
  rw [add_zero] at h2
  have h3 := ((continuous_eval_const ρ).tendsto (0 : C(I, M))).comp h2
  rw [ContinuousMap.zero_apply] at h3
  refine h3.congr fun t => ?_
  have hwsa : IsSelfAdjoint (ι (w.unit t)) := (isSelfAdjoint_unit αJ ι w t).map ι
  have hcst : IsSelfAdjoint (ContinuousMap.const I (ι (w.unit t))) :=
    ContinuousMap.ext fun _ => hwsa.star_eq
  let ev : C(I, M) →⋆ₐ[ℂ] M :=
    { toFun := fun x => x ρ
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  have e1 : (cfc (extendZero e f) (ContinuousMap.const I (ι (w.unit t)))) ρ =
      cfc (extendZero e f) (ι (w.unit t)) :=
    StarAlgHom.map_cfc (S := ℂ) ev (extendZero e f)
      (ContinuousMap.const I (ι (w.unit t))) (continuous_extendZero e he f).continuousOn
      (continuous_eval_const ρ) hcst.isStarNormal hwsa.isStarNormal
  have hW := isSelfAdjoint_segmentWeight (1 - m) U.val hh hU t
  have e2 : (cfc (extendZero e (β a)) (segmentWeight (1 - m) U.val t)) ρ =
      cfc (extendZero e (β a)) (segmentWeight (1 - m) U.val t ρ) :=
    StarAlgHom.map_cfc (S := ℂ) ev (extendZero e (β a))
      (segmentWeight (1 - m) U.val t) (continuous_extendZero e he (β a)).continuousOn
      (continuous_eval_const ρ) hW.isStarNormal
      (hW.map ev).isStarNormal
  change ι (Φ.map t x ρ) - (Ψ x).val t ρ + ((Ψ x).val t ρ -
    (cfc (extendZero e f) (ContinuousMap.const I (ι (w.unit t)))) ρ * (s a).val t ρ) = _
  rw [e1, hsval]
  change _ + (_ - _ * ((cfc (extendZero e (β a)) (segmentWeight (1 - m) U.val t)) ρ * (P * Q))) = _
  rw [e2, sub_add_sub_cancel]
  rfl

end Bost.Asymptotic
