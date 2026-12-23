module

public import Bost.Amenable.Asymptotic.CentralUnit
public import Bost.Amenable.Asymptotic.Interpolation
public import Bost.Amenable.Asymptotic.ContinuousElements
public import Bost.LocallyCompact.HaarMonotoneQuasicentral

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ComplexOrder

namespace Bost.Asymptotic

open Analytic OAI.Pureness

theorem tendsto_of_dense_of_norm_le {V : Type*} [NormedAddCommGroup V] {T : ℕ → V →+ V}
    (hT : ∀ n x, ‖T n x‖ ≤ ‖x‖) {d : ℕ → V} (hd : DenseRange d)
    (h : ∀ k, Tendsto (fun n => T n (d k)) atTop (𝓝 (d k))) (x : V) :
    Tendsto (fun n => T n x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := hd.exists_dist_lt x (show 0 < ε / 3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h k) (ε / 3) (by positivity)] with n hn
  have h1 : dist (T n x) (T n (d k)) ≤ dist x (d k) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hT n _
  have h2 := dist_triangle4 (T n x) (T n (d k)) (d k) x
  rw [dist_comm (d k) x] at h2
  linarith

theorem nonneg_of_nonneg_image {J M : Type*} [NonUnitalCStarAlgebra J] [PartialOrder J]
    [StarOrderedRing J] [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    (ι : J →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι) {k : J} (hk : 0 ≤ ι k) : 0 ≤ k := by
  have hsa : IsSelfAdjoint k := hι (by rw [map_star]; exact (IsSelfAdjoint.of_nonneg hk).star_eq)
  have : IsStarNormal (ι k) := (hsa.map ι).isStarNormal
  let g : ℂ → ℂ := fun z => (Real.sqrt z.re : ℂ)
  have hg : Continuous g :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp Complex.continuous_re)
  obtain ⟨c, hc⟩ := cfc_mem_range_of_isSelfAdjoint ι hι hsa g hg (by simp [g])
  have h : star (cfc g (ι k)) * cfc g (ι k) = ι k := by
    rw [← cfc_star g (ι k), ← cfc_mul (fun z => star (g z)) g (ι k)
      hg.star.continuousOn hg.continuousOn]
    refine (cfc_congr fun z hz => ?_).trans (cfc_id' ℂ (ι k))
    have hz0 : 0 ≤ z := spectrum_nonneg_of_nonneg hk hz
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hz0
    change star (Real.sqrt z.re : ℂ) * (Real.sqrt z.re : ℂ) = z
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hre]
    exact Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact him)
  have hk' : k = star c * c := hι (by rw [map_mul, map_star, hc, h])
  rw [hk']
  exact star_mul_self_nonneg c

theorem exists_quasicentralUnit {G J M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [NonUnitalCStarAlgebra J] [SeparableSpace J] [CStarAlgebra M]
    (αJ : IsometricAction ℂ G J) [αJ.StronglyContinuous]
    (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)
    (hι : Function.Injective ι) (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) (S : Set M) (hS : IsSeparable S)
    (hSc : ∀ m ∈ S, Continuous fun g : G => αM g m) :
    Nonempty (QuasicentralUnit αJ ι S) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : PartialOrder M := CStarAlgebra.spectralOrder _
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing _
  let : PartialOrder J := CStarAlgebra.spectralOrder _
  let : StarOrderedRing J := CStarAlgebra.spectralOrderedRing _
  let : PartialOrder (contElems αM) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (contElems αM) := CStarAlgebra.spectralOrderedRing _
  have hιn (k : J) : ‖ι k‖ = ‖k‖ := NonUnitalStarAlgHom.norm_map ι hι k
  have hιc : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hιn).continuous
  have hrange : IsClosed (range ι) :=
    (AddMonoidHomClass.isometry_of_norm ι hιn).isClosedEmbedding.isClosed_range
  have hιE (k : J) : ι k ∈ contElems αM := by
    have h : Continuous fun g : G => ι (αJ g k) :=
      hιc.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := αJ) k)
    exact h.congr fun g => hιg g k
  have hrstar {x : M} (hx : x ∈ range ι) : star x ∈ range ι := by
    obtain ⟨k, rfl⟩ := hx
    exact ⟨star k, map_star ι k⟩
  have hrright {x : M} (hx : x ∈ range ι) (m : M) : x * m ∈ range ι := by
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨k', hk'⟩ := hideal (star m) (star k)
    exact ⟨star k', by rw [map_star, hk', map_star, star_mul, star_star, star_star]⟩
  have hrleft (m : M) {x : M} (hx : x ∈ range ι) : m * x ∈ range ι := by
    obtain ⟨k, rfl⟩ := hx
    exact hideal m k
  let R : TwoSidedIdeal M := TwoSidedIdeal.mk' (range ι) ⟨0, map_zero ι⟩
    (fun {x y} hx hy => by
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩)
    (fun {x} hx => by
      obtain ⟨a, ha⟩ := hx
      exact ⟨-a, by rw [map_neg, ha]⟩)
    (fun {x y} hy => hrleft x hy) (fun {x y} hx => hrright hx y)
  have hR (x : M) : x ∈ R ↔ x ∈ range ι := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  obtain ⟨KE, hKE⟩ : ∃ K : ClosedStarIdeal (contElems αM), ∀ x, x ∈ K.ideal ↔ x.val ∈ range ι := by
    have hE (x : contElems αM) : x ∈ R.comap (contElems αM).subtype ↔ x.val ∈ range ι :=
      (TwoSidedIdeal.mem_comap _).trans (hR _)
    exact ⟨⟨R.comap (contElems αM).subtype, fun {x} hx => (hE _).mpr (hrstar ((hE x).mp hx)), by
      have h : (R.comap (contElems αM).subtype : Set (contElems αM)) =
          (fun x : contElems αM => x.val) ⁻¹' range ι := Set.ext hE
      rw [h]
      exact hrange.preimage continuous_subtype_val⟩, hE⟩
  have hKg (g : G) (x : contElems αM) (hx : x ∈ KE.ideal) : contElemsAction αM g x ∈ KE.ideal := by
    obtain ⟨k, hk⟩ := (hKE x).mp hx
    exact (hKE _).mpr ⟨αJ g k, by rw [hιg, hk]; rfl⟩
  have : Nonempty J := ⟨0⟩
  obtain ⟨d, hdS, hdd⟩ : ∃ d : ℕ → M, (∀ k, d k ∈ insert 0 S) ∧
      ∀ x ∈ S, ∀ ε > 0, ∃ k, ‖x - d k‖ < ε := by
    have : SeparableSpace (insert (0 : M) S : Set M) :=
      (hS.union (finite_singleton (0 : M)).isSeparable).mono
        (insert_eq (0 : M) S ▸ by rw [union_comm]) |>.separableSpace
    have : Nonempty (insert (0 : M) S : Set M) := ⟨⟨0, mem_insert _ _⟩⟩
    refine ⟨fun k => (denseSeq (insert (0 : M) S : Set M) k).val,
      fun k => (denseSeq (insert (0 : M) S : Set M) k).property, fun x hx ε hε => ?_⟩
    obtain ⟨k, hk⟩ := (denseRange_denseSeq (insert (0 : M) S : Set M)).exists_dist_lt
      ⟨x, mem_insert_of_mem _ hx⟩ hε
    exact ⟨k, by rwa [Subtype.dist_eq, dist_eq_norm] at hk⟩
  have hdc (k : ℕ) : d k ∈ contElems αM := by
    rcases hdS k with h | h
    · rw [h]
      exact zero_mem _
    · exact hSc _ h
  let j := denseSeq J
  let F (n : ℕ) : Finset (contElems αM) := by
    classical
    exact (Finset.range (n + 1)).image fun k => ⟨d k, hdc k⟩
  let W (n : ℕ) : Finset (contElems αM) := by
    classical
    exact (Finset.range (n + 1)).image fun k => ⟨ι (j k), hιE (j k)⟩
  have hFmem {n k : ℕ} (h : k ≤ n) : (⟨d k, hdc k⟩ : contElems αM) ∈ F n := by
    classical
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩
  have hWmem {n k : ℕ} (h : k ≤ n) : (⟨ι (j k), hιE (j k)⟩ : contElems αM) ∈ W n := by
    classical
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩
  have hWK (n : ℕ) (x : contElems αM) (hx : x ∈ W n) : x ∈ KE.ideal := by
    classical
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hKE _).mpr ⟨j k, rfl⟩
  let C := CompactExhaustion.choice G
  obtain ⟨v, -, -, hv, hinv, hF, hW⟩ :=
    Bost.LocallyCompact.exists_haarMonotoneQuasicentralSequence (contElemsAction αM)
      Measure.haar KE hKg (fun n => C n) (fun n => C.isCompact n) F W hWK
      (fun n => 1 / ((n : ℝ) + 1)) (fun n => Nat.one_div_pos_of_nat)
  have hw (n : ℕ) : ∃ k : J, ι k = (v (n + 1)).val := (hKE _).mp (hv (n + 1)).1
  choose w hw using hw
  have hw0 (n : ℕ) : 0 ≤ w n := by
    refine nonneg_of_nonneg_image ι hι ?_
    obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hv (n + 1)).2.1
    rw [hw, hb]
    exact star_mul_self_nonneg b.val
  have hwsa (n : ℕ) : star (w n) = w n := (IsSelfAdjoint.of_nonneg (hw0 n)).star_eq
  have hwn (n : ℕ) : ‖w n‖ ≤ 1 := by
    rw [← hιn, hw]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hv (n + 1)).2.1).mpr (hv (n + 1)).2.2
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hleft (x : J) : Tendsto (fun n => w n * x) atTop (𝓝 x) := by
    refine tendsto_of_dense_of_norm_le (T := fun n => AddMonoidHom.mulLeft (w n))
      (fun n y => (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hwn n)))
      (denseRange_denseSeq J) (fun k => ?_) x
    change Tendsto (fun n => w n * j k) atTop (𝓝 (j k))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsmall)
    filter_upwards [eventually_ge_atTop k] with n hn
    have h := (hW n _ (hWmem hn)).le
    change ‖ι (j k) - (v (n + 1)).val * ι (j k)‖ ≤ _ at h
    rwa [← hw, ← map_mul, ← map_sub, hιn, norm_sub_rev] at h
  have hright (x : J) : Tendsto (fun n => x * w n) atTop (𝓝 x) := by
    have h := (hleft (star x)).star
    rw [star_star] at h
    refine h.congr fun n => ?_
    rw [star_mul, star_star, hwsa]
  let c (n : ℕ) (m : M) : M := ι (w n) * m - m * ι (w n)
  have hcadd (n : ℕ) (x y : M) : c n (x + y) = c n x + c n y := by
    simp only [c, mul_add, add_mul]
    abel
  have hcn (n : ℕ) (m : M) : ‖c n m‖ ≤ 2 * ‖m‖ := by
    have h1 : ‖ι (w n)‖ ≤ 1 := (hιn _).trans_le (hwn n)
    have h2 := (norm_mul_le (ι (w n)) m).trans (mul_le_of_le_one_left (norm_nonneg _) h1)
    have h3 := (norm_mul_le m (ι (w n))).trans (mul_le_of_le_one_right (norm_nonneg _) h1)
    exact (norm_sub_le _ _).trans ((add_le_add h2 h3).trans_eq (two_mul _).symm)
  have hcι (x : J) : Tendsto (fun n => c n (ι x)) atTop (𝓝 0) := by
    have h := (hιc.tendsto 0).comp (show Tendsto (fun n => w n * x - x * w n) atTop (𝓝 0) by
      simpa only [sub_self] using (hleft x).sub (hright x))
    rw [map_zero] at h
    refine h.congr fun n => ?_
    change ι (w n * x - x * w n) = _
    rw [map_sub, map_mul, map_mul]
  have hcd (k : ℕ) : Tendsto (fun n => c n (d k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [eventually_ge_atTop k] with n hn
    have h := (hF n _ (hFmem hn)).le
    change ‖d k * (v (n + 1)).val - (v (n + 1)).val * d k‖ ≤ _ at h
    rwa [← hw, norm_sub_rev] at h
  have hcs (x : M) (hx : x ∈ S) : Tendsto (fun n => c n x) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := hdd x hx (ε / 4) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (hcd k) (ε / 4) (by positivity)] with n hn
    rw [dist_zero_right] at hn ⊢
    have h : c n x = c n (d k) + c n (x - d k) := by rw [← hcadd, add_sub_cancel]
    rw [h]
    have h3 := hcn n (x - d k)
    have h4 := norm_add_le (c n (d k)) (c n (x - d k))
    linarith
  have hunit (t : Set.Ici (1 : ℝ)) : 0 ≤ interpolate w t :=
    interpolate_mem (convex_Ici (0 : J)) w t.property (hw0 _) (hw0 _)
  refine ⟨{ unit := fun t => interpolate w t
            continuous_unit := continuous_interpolate w
            positive := fun t => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hunit t)
            norm_le_one := fun t => ?_
            approximate := fun x => ?_
            central := ?_
            invariant := fun K hK => ?_ }⟩
  · have h : interpolate w t ∈ Metric.closedBall (0 : J) 1 :=
      interpolate_mem (convex_closedBall 0 1) w t.property
        (mem_closedBall_zero_iff.mpr (hwn _)) (mem_closedBall_zero_iff.mpr (hwn _))
    exact mem_closedBall_zero_iff.mp h
  · have h := (tendsto_interpolate (hleft x)).sub_const x
    rw [sub_self] at h
    refine h.congr fun t => congrArg (· - x) ?_
    exact (linearMap_interpolate ((LinearMap.mulRight ℝ x)) w t).symm
  · intro x hx
    let T : J →ₗ[ℝ] M :=
      { toFun := fun k => ι k * x - x * ι k
        map_add' := fun k l => by
          simp only [map_add, add_mul, mul_add]
          abel
        map_smul' := fun r k => by
          have h : ι (r • k) = r • ι k := by
            rw [← Complex.coe_smul r k, map_smul, Complex.coe_smul]
          simp only [h, RingHom.id_apply, smul_mul_assoc, mul_smul_comm, smul_sub] }
    refine (tendsto_interpolate (a := fun n => T (w n)) (hcs x hx)).congr fun t => ?_
    exact (linearMap_interpolate T w t).symm
  · obtain ⟨m, hm⟩ := C.exists_superset_of_isCompact hK
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsmall (ε / 2) (half_pos hε))
    filter_upwards [tendsto_floor_sub_one.eventually (eventually_ge_atTop (max m N))] with t ht g hg
    have hbound (n : ℕ) (hn : max m N ≤ n) : ‖αJ g (w n) - w n‖ ≤ ε / 2 := by
      have hgn : g ∈ C n := C.subset ((le_max_left _ _).trans hn) (hm hg)
      have h := (hinv n g hgn).le
      change ‖αM g (v (n + 1)).val - (v (n + 1)).val‖ ≤ _ at h
      rw [← hw, ← hιg, ← map_sub, hιn] at h
      have h' := hN n ((le_max_right _ _).trans hn)
      rw [dist_zero_right] at h'
      exact h.trans ((le_abs_self _).trans h'.le)
    let T : J →ₗ[ℝ] J :=
      { toFun := fun k => αJ g k - k
        map_add' := fun k l => by
          rw [map_add]
          abel
        map_smul' := fun r k => by
          have h : αJ g (r • k) = r • αJ g k := by
            rw [← Complex.coe_smul r k, αJ.smul_toMonoidHom, Complex.coe_smul]
          rw [h, RingHom.id_apply, smul_sub] }
    have h : interpolate (fun n => T (w n)) t ∈ Metric.closedBall (0 : J) (ε / 2) :=
      interpolate_mem (convex_closedBall 0 (ε / 2)) _ t.property
        (mem_closedBall_zero_iff.mpr (hbound _ ht))
        (mem_closedBall_zero_iff.mpr (hbound _ (ht.trans (Nat.le_succ _))))
    rw [← linearMap_interpolate T w t] at h
    have h' : ‖αJ g (interpolate w t) - interpolate w t‖ ≤ ε / 2 := mem_closedBall_zero_iff.mp h
    rw [dist_zero_left]
    exact h'.trans_lt (half_lt_self hε)

end Bost.Asymptotic
