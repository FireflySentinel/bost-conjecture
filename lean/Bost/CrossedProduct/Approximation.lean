module

public import Bost.Graded.Family
public import Bost.Majorant
public import Bost.CrossedProduct.Subgroup
public import Bost.CoefficientAssembly.Positions

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.Operator Pointwise ENNReal unitInterval

namespace Bost.CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} {ι : Type} [Fintype ι] [DecidableEq ι]

def trunc (D : Finset G) : CrossedProduct α →+ CrossedProduct α where
  toFun x := mk (Set.indicator (D : Set G) x) (by
    refine (x.summable_norm.indicator (D : Set G)).congr fun g => ?_
    exact (norm_indicator_eq_indicator_norm _ _).symm)
  map_zero' := by ext g; simp
  map_add' x y := by
    ext g
    by_cases hg : g ∈ (D : Set G)
    · simp [Set.indicator_of_mem hg]
    · simp [Set.indicator_of_notMem hg]

theorem trunc_apply_of_mem {D : Finset G} {g : G} (hg : g ∈ D) (x : CrossedProduct α) :
    trunc D x g = x g := Set.indicator_of_mem hg _

theorem trunc_apply_of_notMem {D : Finset G} {g : G} (hg : g ∉ D) (x : CrossedProduct α) :
    trunc D x g = 0 := Set.indicator_of_notMem hg _

theorem continuous_trunc (D : Finset G) : Continuous (trunc (α := α) D) := by
  refine AddMonoidHomClass.continuous_of_bound _ 1 fun x => ?_
  rw [one_mul, norm_eq_tsum, norm_eq_tsum]
  exact (trunc D x).summable_norm.tsum_le_tsum (fun g => by
    by_cases hg : g ∈ D
    · simp [trunc_apply_of_mem hg]
    · simp [trunc_apply_of_notMem hg]) x.summable_norm

def cutMatrix (D : Finset G) (p : Matrix ι ι (CrossedProduct α)) :
    Matrix ι ι (CrossedProduct α) := p.map (trunc D)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_cutMatrix (D : Finset G) :
    Continuous (cutMatrix (ι := ι) (α := α) D) :=
  continuous_id.matrix_map (continuous_trunc D)

omit [Fintype ι] [DecidableEq ι] in
theorem cutMatrix_eq_of_support {D : Finset G} {p : Matrix ι ι (CrossedProduct α)}
    (hp : ∀ i j g, g ∉ D → p i j g = 0) : cutMatrix D p = p := by
  apply Matrix.ext
  intro i j
  apply CrossedProduct.ext
  intro g
  change trunc D (p i j) g = p i j g
  by_cases hg : g ∈ D
  · exact trunc_apply_of_mem hg _
  · rw [trunc_apply_of_notMem hg, hp i j g hg]

def groupMatrix (α : IsometricAction 𝕜 G A) :
    Matrix ι ι (CrossedProduct α) →+* Ell1 G (Matrix ι ι (CrossedProduct α)) :=
  (Ell1.matrixEquiv G (CrossedProduct α) ι).toRingHom.comp
    ((diagonal (α := α)).toRingHom.mapMatrix)

@[simp] theorem groupMatrix_apply (p : Matrix ι ι (CrossedProduct α)) (g : G) (i j : ι) :
    groupMatrix α p g i j = single g (p i j g) := rfl

theorem continuous_groupMatrix : Continuous (groupMatrix (ι := ι) α) :=
  Ell1.continuous_matrixEquiv.comp (continuous_id.matrix_map (continuous_diagonal (α := α)))

theorem groupMatrix_smul (c : 𝕜) (p : Matrix ι ι (CrossedProduct α)) :
    groupMatrix α (c • p) = c • groupMatrix α p := by
  apply Ell1.ext
  intro g
  apply Matrix.ext
  intro i j
  rw [Ell1.smul_apply, Matrix.smul_apply, groupMatrix_apply, groupMatrix_apply,
    Matrix.smul_apply, smul_apply, single_smul]

theorem groupMatrix_cutMatrix (D : Finset G) (p : Matrix ι ι (CrossedProduct α)) :
    groupMatrix α (cutMatrix D p) = Ell1.trunc D (groupMatrix α p) := by
  apply Ell1.ext
  intro g
  apply Matrix.ext
  intro i j
  by_cases hg : g ∈ D
  · rw [Ell1.trunc_apply_of_mem hg, groupMatrix_apply, groupMatrix_apply]
    change single g (trunc D (p i j) g) = single g (p i j g)
    rw [trunc_apply_of_mem hg]
  · rw [Ell1.trunc_apply_of_notMem hg, groupMatrix_apply]
    change single (α := α) g (trunc D (p i j) g) = 0
    rw [trunc_apply_of_notMem hg, single_zero]

private theorem norm_matrix_map {R S : Type*} [NormedRing R] [NormedRing S]
    (f : R → S) (hf : ∀ r, ‖f r‖ = ‖r‖) (p : Matrix ι ι R) : ‖p.map f‖ = ‖p‖ := by
  refine le_antisymm (Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_)
    (Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_)
  · simpa only [Matrix.map_apply, hf] using Ell1.matrix_row_sum_le p i
  · simpa only [Matrix.map_apply, hf] using Ell1.matrix_row_sum_le (p.map f) i

theorem norm_groupMatrix_apply (p : Matrix ι ι (CrossedProduct α)) (g : G) :
    ‖groupMatrix α p g‖ = ‖p.map fun x => x g‖ := by
  change ‖(p.map fun x => x g).map (single (α := α) g)‖ = _
  exact norm_matrix_map (single (α := α) g) (norm_single g) _

theorem norm_le_norm_groupMatrix (p : Matrix ι ι (CrossedProduct α)) :
    ‖p‖ ≤ ‖groupMatrix α p‖ := by
  calc
    ‖p‖ = ‖p.map (diagonal (α := α))‖ :=
      (norm_matrix_map (diagonal (α := α)) norm_diagonal p).symm
    _ = ‖(Ell1.matrixEquiv G (CrossedProduct α) ι).symm (groupMatrix α p)‖ := by
      change ‖p.map (diagonal (α := α))‖ = ‖(Ell1.matrixEquiv G (CrossedProduct α) ι).symm
        ((Ell1.matrixEquiv G (CrossedProduct α) ι) (p.map (diagonal (α := α))))‖
      rw [RingEquiv.symm_apply_apply]
    _ ≤ _ := Ell1.norm_matrixEquiv_symm_le _

def truncSegment (D : Finset G) (t : I) (p : Matrix ι ι (CrossedProduct α)) :
    Matrix ι ι (CrossedProduct α) :=
  p + algebraMap ℝ 𝕜 (t : ℝ) • (cutMatrix D p - p)

omit [Fintype ι] [DecidableEq ι] in
theorem truncSegment_zero (D : Finset G) (p : Matrix ι ι (CrossedProduct α)) :
    truncSegment D 0 p = p := by simp [truncSegment]

omit [Fintype ι] [DecidableEq ι] in
theorem truncSegment_one (D : Finset G) (p : Matrix ι ι (CrossedProduct α)) :
    truncSegment D 1 p = cutMatrix D p := by simp [truncSegment]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_truncSegment (D : Finset G) :
    Continuous fun w : I × Matrix ι ι (CrossedProduct α) => truncSegment D w.1 w.2 := by
  have ht := (algebraMap_isometry ℝ 𝕜).continuous.comp (continuous_subtype_val.comp
    (continuous_fst : Continuous (Prod.fst : I × Matrix ι ι (CrossedProduct α) → I)))
  exact continuous_snd.add (ht.smul (((continuous_cutMatrix D).comp continuous_snd).sub continuous_snd))

theorem exists_cutMatrix_segment {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {p : Z → Matrix ι ι (CrossedProduct α)} (hp : Continuous p)
    (hi : ∀ z, p z * p z = p z) (D₀ : Finset G) :
    ∃ D : Finset G, D₀ ⊆ D ∧ ∀ z t,
      let v := truncSegment D t (p z)
      ‖groupMatrix α (v - v * v)‖ < 1 / 16 := by
  classical
  let F := groupMatrix (ι := ι) α
  let Q := Set.range (fun z => F (p z))
  have hQ : IsCompact Q := isCompact_range (continuous_groupMatrix.comp hp)
  let U (x q : Ell1 G (Matrix ι ι (CrossedProduct α))) := ‖(q + x) - (q + x) * (q + x)‖ < 1 / 16
  have he : ∀ᶠ x in 𝓝 0, ∀ q ∈ Q, U x q := by
    apply hQ.eventually_forall_of_forall_eventually
    rintro q ⟨z, rfl⟩
    let f := fun w : Ell1 G (Matrix ι ι (CrossedProduct α)) ×
        Ell1 G (Matrix ι ι (CrossedProduct α)) => w.2 + w.1
    have hf : Continuous f := continuous_snd.add continuous_fst
    have hfix : F (p z) * F (p z) = F (p z) := by rw [← map_mul, hi]
    exact ((hf.sub (hf.mul hf)).norm.continuousAt.eventually
      (gt_mem_nhds (by norm_num [f, hfix] :
        ‖f (0, F (p z)) - f (0, F (p z)) * f (0, F (p z))‖ < 1 / 16)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨K, hK⟩ := Ell1.exists_trunc_uniform hQ hδ
  let D := K ∪ D₀
  refine ⟨D, Finset.subset_union_right, fun z t => ?_⟩
  have hnear : ‖F (cutMatrix D (p z)) - F (p z)‖ < δ := by
    rw [norm_sub_rev, groupMatrix_cutMatrix]
    exact hK D Finset.subset_union_left _ ⟨z, rfl⟩
  let c := algebraMap ℝ 𝕜 (t : ℝ)
  have hc : ‖c‖ ≤ 1 := by
    change ‖((t : ℝ) : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal, abs_of_nonneg t.property.1]
    exact t.property.2
  have hdist : c • (F (cutMatrix D (p z)) - F (p z)) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)).trans_lt hnear
  have hb := hball hdist (F (p z)) ⟨z, rfl⟩
  let v := truncSegment D t (p z)
  have hs : F v = F (p z) + c • (F (cutMatrix D (p z)) - F (p z)) := by
    change groupMatrix α (p z + c • (cutMatrix D (p z) - p z)) = _
    rw [map_add, groupMatrix_smul, map_sub]
  change ‖F (v - v * v)‖ < _
  rw [map_sub, map_mul, hs]
  exact hb

def restrictCoefficients (H : Subgroup G) : CrossedProduct α →+ CrossedProduct (α.restrict H.subtype) where
  toFun x := mk (fun h : H => x h) (x.summable_norm.comp_injective Subtype.val_injective)
  map_zero' := by apply CrossedProduct.ext; intro h; rfl
  map_add' _ _ := by apply CrossedProduct.ext; intro h; rfl

@[simp] theorem restrictCoefficients_apply (H : Subgroup G) (x : CrossedProduct α) (h : H) :
    restrictCoefficients H x h = x h := rfl

theorem continuous_restrictCoefficients (H : Subgroup G) :
    Continuous (restrictCoefficients (α := α) H) := by
  refine AddMonoidHomClass.continuous_of_bound _ 1 fun x => ?_
  simp only [one_mul, norm_eq_tsum, restrictCoefficients_apply]
  exact tsum_comp_le_tsum_of_inj x.summable_norm (fun _ => norm_nonneg _) Subtype.val_injective

def includeMatrix (α : IsometricAction 𝕜 G A) (H : Subgroup G) :
    Matrix ι ι (CrossedProduct (α.restrict H.subtype)) →+* Matrix ι ι (CrossedProduct α) :=
  (subgroupInclusion α H).toRingHom.mapMatrix

theorem continuous_includeMatrix (H : Subgroup G) :
    Continuous (includeMatrix (ι := ι) α H) :=
  continuous_id.matrix_map (isometry_mapDomain (α := α) H.subtype Subtype.val_injective).continuous

theorem includeMatrix_restrict_cutMatrix (H : Subgroup G) {D : Finset G}
    (hD : ∀ g ∈ D, g ∈ H) (p : Matrix ι ι (CrossedProduct α)) :
    includeMatrix α H ((cutMatrix D p).map (restrictCoefficients H)) = cutMatrix D p := by
  apply Matrix.ext
  intro i j
  apply CrossedProduct.ext
  intro g
  change subgroupInclusion α H (restrictCoefficients H (trunc D (p i j))) g = trunc D (p i j) g
  by_cases hg : g ∈ H
  · exact mapDomain_apply H.subtype Subtype.val_injective _ (⟨g, hg⟩ : H)
  · rw [trunc_apply_of_notMem (fun h => hg (hD g h))]
    exact mapDomain_apply_of_notMem H.subtype Subtype.val_injective _ (by
      rintro ⟨h, rfl⟩; exact hg h.property)

theorem norm_groupMatrix_includeMatrix (H : Subgroup G)
    (m : Matrix ι ι (CrossedProduct (α.restrict H.subtype))) :
    ‖groupMatrix α (includeMatrix α H m)‖ = ‖groupMatrix (α.restrict H.subtype) m‖ := by
  rw [Ell1.norm_eq_tsum, Ell1.norm_eq_tsum, ← H.subtype_injective.tsum_eq]
  · refine tsum_congr fun h => ?_
    rw [norm_groupMatrix_apply, norm_groupMatrix_apply]
    congr 1
    apply Matrix.ext
    intro i j
    exact mapDomain_apply H.subtype Subtype.val_injective _ h
  · intro g hg
    by_contra hn
    refine hg ?_
    change ‖groupMatrix α (includeMatrix α H m) g‖ = 0
    rw [norm_groupMatrix_apply]
    have he : (includeMatrix α H m).map (fun x => x g) = 0 := by
      apply Matrix.ext
      intro i j
      exact mapDomain_apply_of_notMem H.subtype Subtype.val_injective _ hn
    rw [he, norm_zero]

private theorem finite_support_defect {J R : Type*} [Group J] [NormedRing R] [CompleteSpace R]
    [DecidableEq J] {x : Ell1 J R} {D : Finset J} (h : ∀ g ∉ D, x g = 0) :
    ∀ g ∉ D ∪ D * D, x g = 0 ∧ (x - x * x) g = 0 := by
  intro g hg
  have hg₀ := h g (fun he => hg (Finset.mem_union_left _ he))
  refine ⟨hg₀, ?_⟩
  rw [Ell1.sub_apply, hg₀, Ell1.mul_apply, zero_sub, neg_eq_zero, ← tsum_zero (β := J) (α := R)]
  apply tsum_congr
  intro k
  by_cases hk : k ∈ D
  · rw [h (k⁻¹ * g) (by
      intro hh
      apply hg
      apply Finset.mem_union_right
      simpa using Finset.mul_mem_mul hk hh), mul_zero]
  · rw [h k hk, zero_mul]

variable {Z : Type*} [TopologicalSpace Z]

structure ExponentialApproximation (α : IsometricAction 𝕜 G A)
    (p : Z → Matrix ι ι (CrossedProduct α)) (E : Set Z) where
  subgroup : Subgroup G
  finitelyGenerated : Group.FG subgroup
  length : WordLen subgroup
  exponent : ℝ
  bound : ℝ
  exponent_pos : 0 < exponent
  family : Z → Matrix ι ι (CrossedProduct (α.restrict subgroup.subtype))
  continuous_family : Continuous family
  idempotent_family : ∀ z, family z * family z = family z
  exponentialMoment : ∀ z, ∑' g, ‖(family z).map (fun x => x g)‖ₑ *
    ENNReal.ofReal (Real.exp (exponent * length.len g)) ≤ ENNReal.ofReal bound
  homotopy : I × Z → Matrix ι ι (CrossedProduct α)
  continuous_homotopy : Continuous homotopy
  idempotent_homotopy : ∀ w, homotopy w * homotopy w = homotopy w
  start : ∀ z, homotopy (0, z) = p z
  finish : ∀ z, homotopy (1, z) = includeMatrix α subgroup (family z)
  fixed : ∀ z ∈ E, ∀ t, homotopy (t, z) = p z

theorem ExponentialApproximation.family_apply_of_mem
    {p : Z → Matrix ι ι (CrossedProduct α)} {E : Set Z}
    (d : ExponentialApproximation α p E) {z : Z} (hz : z ∈ E) (i j : ι) (h : d.subgroup) :
    d.family z i j h = p z i j h := by
  have he : includeMatrix α d.subgroup (d.family z) = p z :=
    (d.finish z).symm.trans (d.fixed z hz 1)
  have hcoeff := congrArg (fun m : Matrix ι ι (CrossedProduct α) => m i j h.val) he
  exact (mapDomain_apply d.subgroup.subtype Subtype.val_injective (d.family z i j) h).symm.trans
    hcoeff

theorem exists_exponentialApproximation [CompactSpace Z] {p : Z → Matrix ι ι (CrossedProduct α)}
    (hp : Continuous p) (hi : ∀ z, p z * p z = p z) (E : Set Z) (D₀ : Finset G)
    (hE : ∀ z ∈ E, ∀ i j g, g ∉ D₀ → p z i j g = 0) :
    ∃ d : ExponentialApproximation α p E, ∀ g ∈ D₀, g ∈ d.subgroup := by
  classical
  obtain ⟨D, hD₀, hD⟩ := exists_cutMatrix_segment hp hi D₀
  let H := Subgroup.closure (D : Set G)
  have hfG : Group.FG H := Group.closure_finset_fg D
  let _ : Group.FG H := hfG
  obtain ⟨L⟩ := exists_wordLen H
  let β := α.restrict H.subtype
  let v (z : Z) := (cutMatrix D (p z)).map (restrictCoefficients H)
  have hv : Continuous v :=
    ((continuous_cutMatrix D).comp hp).matrix_map (continuous_restrictCoefficients H)
  have hiV (z) : includeMatrix α H (v z) = cutMatrix D (p z) :=
    includeMatrix_restrict_cutMatrix H (fun _ hg => Subgroup.subset_closure hg) _
  let V (z : Z) := groupMatrix β (v z)
  have hV : Continuous V := continuous_groupMatrix.comp hv
  have hδ (z) : ‖V z - V z * V z‖ < 1 / 16 := by
    change ‖groupMatrix β (v z) - groupMatrix β (v z) * groupMatrix β (v z)‖ < _
    rw [← map_mul, ← map_sub, ← norm_groupMatrix_includeMatrix (α := α) H,
      map_sub, map_mul, hiV, ← truncSegment_one D (p z)]
    exact hD z 1
  have hsmall (z) : 4 * ‖v z - v z * v z‖ < 1 := by
    have h := norm_le_norm_groupMatrix (v z - v z * v z)
    rw [map_sub, map_mul] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt (by linarith [hδ z])
  let D' := (D.finite_toSet.preimage H.subtype_injective.injOn).toFinset
  have hSD (z : Z) : ∀ g ∉ D', V z g = 0 := by
    intro g hg
    have hg' : H.subtype g ∉ (D : Set G) := by
      simpa only [D', Set.Finite.mem_toFinset, Set.mem_preimage] using hg
    apply Matrix.ext
    intro i j
    rw [Matrix.zero_apply, groupMatrix_apply]
    change single (α := β) g (trunc D (p z i j) g.val) = 0
    rw [trunc_apply_of_notMem (show g.val ∉ D from hg'), single_zero]
  obtain ⟨a, M, ha, b, hb, hDom⟩ := Dom.compact_weight L (isCompact_range hV) (D' ∪ D' * D')
    (by rintro _ ⟨z, rfl⟩; exact finite_support_defect (hSD z))
    (by rintro _ ⟨z, rfl⟩; exact hδ z)
  let r (z : Z) := idemFix (v z)
  have hWeighted (z : Z) : ∑' g, ‖(r z).map (fun x => x g)‖ₑ *
      ENNReal.ofReal (Real.exp (a * L.len g)) ≤ ENNReal.ofReal M := by
    refine (ENNReal.tsum_le_tsum fun g => ?_).trans hb
    apply mul_le_mul'
    · have he : groupMatrix β (r z) = idemFix (V z) :=
        map_idemFix (groupMatrix (ι := ι) β).toNonUnitalRingHom continuous_groupMatrix (hsmall z)
      rw [← ofReal_norm, ← norm_groupMatrix_apply]
      change ENNReal.ofReal ‖groupMatrix β (r z) g‖ ≤ b g
      rw [he, ofReal_norm]
      exact hDom (V z) ⟨z, rfl⟩ g
    · apply ENNReal.ofReal_le_ofReal
      exact le_mul_of_one_le_right (Real.exp_nonneg _) (by
        change 1 ≤ (1 + (L.len g : ℝ)) ^ 2
        nlinarith [Nat.cast_nonneg (α := ℝ) (L.len g)])
  let w (t : I × Z) := truncSegment D t.1 (p t.2)
  have hw : Continuous w := (continuous_truncSegment D).comp
    (continuous_fst.prodMk (hp.comp continuous_snd))
  have hsmallW (t : I × Z) : 4 * ‖w t - w t * w t‖ < 1 := by
    have h := norm_le_norm_groupMatrix (w t - w t * w t)
    linarith [hD t.2 t.1]
  refine ⟨{
    subgroup := H
    finitelyGenerated := hfG
    length := L
    exponent := a
    bound := M
    exponent_pos := ha
    family := r
    continuous_family := continuous_idemFix_comp hv hsmall
    idempotent_family := fun z => idemFix_mul_self (hsmall z)
    exponentialMoment := hWeighted
    homotopy := fun t => idemFix (w t)
    continuous_homotopy := continuous_idemFix_comp hw hsmallW
    idempotent_homotopy := fun t => idemFix_mul_self (hsmallW t)
    start := ?_
    finish := ?_
    fixed := ?_ }, ?_⟩
  · intro z
    change idemFix (truncSegment D 0 (p z)) = p z
    rw [truncSegment_zero, idemFix_of_idem (hi z)]
  · intro z
    change idemFix (truncSegment D 1 (p z)) = includeMatrix α H (idemFix (v z))
    rw [truncSegment_one, ← hiV z]
    exact (map_idemFix (includeMatrix (ι := ι) α H).toNonUnitalRingHom
      (continuous_includeMatrix H) (hsmall z)).symm
  · intro z hz t
    change idemFix (truncSegment D t (p z)) = p z
    have he : cutMatrix D (p z) = p z :=
      cutMatrix_eq_of_support fun i j g hg => hE z hz i j g (fun h => hg (hD₀ h))
    simp [truncSegment, he, idemFix_of_idem (hi z)]
  · intro g hg
    exact Subgroup.subset_closure (hD₀ hg)

private theorem mem_mul_inv_of_smul {K : Finset G} [DecidableEq G] {x y : EFin G} {g : G}
    (hx : x.val.support ⊆ (K : Set G)) (hy : y.val.support ⊆ (K : Set G))
    (hxy : x = g • y) : g ∈ K * K⁻¹ := by
  have hn : ∃ h, y.val h ≠ 0 := by
    by_contra! h
    have hs := y.sum_eq
    simp only [h, finsum_zero, zero_ne_one] at hs
  obtain ⟨h, hh⟩ := hn
  have hgh : x.val (g * h) = y.val h := by
    rw [hxy, EFin.smul_apply, inv_mul_cancel_left]
  refine Finset.mem_mul.mpr ⟨g * h, hx (show x.val (g * h) ≠ 0 from hgh.symm ▸ hh),
    h⁻¹, Finset.mem_inv.mpr ⟨h, hy hh, rfl⟩, ?_⟩
  simp

theorem exists_exponentialApproximation_of_positions [CompactSpace Z] {p : Z →
    Matrix ι ι (CrossedProduct α)} (hp : Continuous p) (hi : ∀ z, p z * p z = p z)
    (E : Set Z) [CompactSpace E] (x : E → ι → Proper.Simplex G) (hx : Continuous x)
    (hctrl : ∀ (z : E) i j g, p z.val i j g ≠ 0 → x z i = g • x z j) :
    ∃ d : ExponentialApproximation α p E, ∀ (z : E) i,
      (x z i).val.val.support ⊆ (d.subgroup : Set G) := by
  classical
  obtain ⟨K, hK⟩ := CoefficientAssembly.compact_position_list hx
  obtain ⟨d, hd⟩ := exists_exponentialApproximation hp hi E (K ∪ K * K⁻¹) (by
    intro z hz i j g hg
    by_contra h
    let z' : E := ⟨z, hz⟩
    have hxy : (x z' i).val = g • (x z' j).val :=
      (congrArg Proper.Simplex.val (hctrl z' i j g h)).trans (Proper.val_smul g _)
    exact hg (Finset.mem_union_right _ (mem_mul_inv_of_smul (hK z' i) (hK z' j) hxy)))
  exact ⟨d, fun z i g hg => hd g (Finset.mem_union_left _ (hK z i hg))⟩

end Bost.CrossedProduct

namespace Bost.CrossedProduct.ExponentialApproximation

variable {G A ι : Type} [Group G] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Fintype ι] [DecidableEq ι] {Z : Type*} [TopologicalSpace Z]
  {α : IsometricAction ℝ G A} {p : Z → Matrix ι ι (CrossedProduct α)} {E : Set Z}

theorem transfer (d : ExponentialApproximation α p E) (h1 : ‖(1 : A)‖ ≤ 1) :
    ∃ (B : ℝ) (N : ℕ), ∀ (K : ℕ) (ε : ℝ), 3 ≤ K → 0 < ε →
      ∃ T : TransferData d.length (d.exponent / 2 / 2) B N K ε,
        CrossedFamilyTransfer (α.restrict d.subgroup.subtype) T d.family :=
  An.crossedFamily_of_exponentialMoment d.length d.exponent_pos (α.restrict d.subgroup.subtype)
    h1 d.continuous_family d.idempotent_family d.exponentialMoment

end Bost.CrossedProduct.ExponentialApproximation

namespace Bost.CrossedProduct.ExponentialApproximation

variable {𝕜 G A ι : Type} [RCLike 𝕜] [Group G] [NormedRing A]
  [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A]
  [Fintype ι] [DecidableEq ι] {Z : Type*} [TopologicalSpace Z]
  {α : IsometricAction 𝕜 G A} {p : Z → Matrix ι ι (CrossedProduct α)} {E : Set Z}

theorem transferRestrictScalarsReal (d : ExponentialApproximation α p E) (h1 : ‖(1 : A)‖ ≤ 1) :
    let β := (α.restrict d.subgroup.subtype).restrictScalarsReal
    ∃ (B : ℝ) (N : ℕ), ∀ (K : ℕ) (ε : ℝ), 3 ≤ K → 0 < ε →
      ∃ T : TransferData d.length (d.exponent / 2 / 2) B N K ε,
        CrossedFamilyTransfer β T d.family :=
  An.crossedFamily_of_exponentialMoment d.length d.exponent_pos
    (α.restrict d.subgroup.subtype).restrictScalarsReal h1
    d.continuous_family d.idempotent_family d.exponentialMoment

end Bost.CrossedProduct.ExponentialApproximation
