module

public import Bost.Corollaries.Envelope
public import Bost.Corollaries.AutoContractive

@[expose] public section

noncomputable section

namespace Bost.Corollaries

open scoped InnerProductSpace

universe u

section OpMatrix

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

abbrev Amp (ι : Type) (H : Type u) : Type u := PiLp 2 (fun _ : ι => H)

def opMatrix (T : ι → ι → (H →L[𝕜] H)) : Amp ι H →L[𝕜] Amp ι H :=
  ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι => H)).symm : (ι → H) →L[𝕜] Amp ι H).comp
    ((ContinuousLinearMap.pi fun i => ∑ j, (T i j).comp (ContinuousLinearMap.proj j)).comp
      (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι => H) : Amp ι H →L[𝕜] (ι → H)))

theorem opMatrix_apply (T : ι → ι → (H →L[𝕜] H)) (ξ : Amp ι H) (i : ι) :
    opMatrix T ξ i = ∑ j, T i j (ξ j) := by
  simp [opMatrix]

theorem opMatrix_mul (T S : ι → ι → (H →L[𝕜] H)) :
    opMatrix (fun i j => ∑ k, T i k * S k j) = opMatrix T * opMatrix S := by
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun i => ?_
  simp only [opMatrix_apply, mul_apply_eq_comp, sum_apply, map_sum]
  exact Finset.sum_comm

theorem norm_le_sum_apply (x : Amp ι H) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : ι => H) x
  have h2 : ‖x‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 :=
    h.le.trans (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _)
    two_ne_zero).mp h2

theorem norm_opMatrix_le (T : ι → ι → (H →L[𝕜] H)) :
    ‖opMatrix T‖ ≤ ∑ i, ∑ j, ‖T i j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun ξ => ?_
  calc ‖opMatrix T ξ‖ ≤ ∑ i, ‖opMatrix T ξ i‖ := norm_le_sum_apply _
    _ ≤ ∑ i, ∑ j, ‖T i j‖ * ‖ξ‖ := Finset.sum_le_sum fun i _ => by
        rw [opMatrix_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ j) (norm_nonneg _)))
    _ = (∑ i, ∑ j, ‖T i j‖) * ‖ξ‖ := by
        rw [Finset.sum_mul]
        simp_rw [Finset.sum_mul]

theorem norm_le_opMatrix [DecidableEq ι] (T : ι → ι → (H →L[𝕜] H)) (i j : ι) : ‖T i j‖ ≤ ‖opMatrix T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => ?_
  have h : opMatrix T ((PiLp.single 2 j ξ : Amp ι H)) i = T i j ξ := by
    rw [opMatrix_apply, Finset.sum_eq_single j]
    · rw [PiLp.single_eq_same]
    · intro k _ hk
      rw [PiLp.single_eq_of_ne 2 hk, map_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  calc ‖T i j ξ‖ = ‖opMatrix T ((PiLp.single 2 j ξ : Amp ι H)) i‖ := by rw [h]
    _ ≤ ‖opMatrix T ((PiLp.single 2 j ξ : Amp ι H))‖ := PiLp.norm_apply_le (opMatrix T ((PiLp.single 2 j ξ : Amp ι H))) i
    _ ≤ ‖opMatrix T‖ * ‖(PiLp.single 2 j ξ : Amp ι H)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖opMatrix T‖ * ‖ξ‖ := by rw [PiLp.norm_single]

variable [CompleteSpace H]

theorem opMatrix_star (T : ι → ι → (H →L[𝕜] H)) :
    star (opMatrix T) = opMatrix (fun i j => star (T j i)) := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, opMatrix_apply, sum_inner, inner_sum,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

end OpMatrix

section Units

variable (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] [DecidableEq ι] (L M : Type u)
  [NonUnitalNormedRing L] [StarRing L] [NormedSpace 𝕜 L]
  [NonUnitalNormedRing M] [StarRing M] [NormedSpace 𝕜 M]

structure MatrixUnits where
  unit : ι → ι → L →ₗ[𝕜] M
  entry : ι → ι → M →ₗ[𝕜] L
  entry_unit : ∀ i j k l a, entry i j (unit k l a) = if i = k ∧ j = l then a else 0
  sum_unit : ∀ x, ∑ i, ∑ j, unit i j (entry i j x) = x
  entry_mul : ∀ i j x y, entry i j (x * y) = ∑ k, entry i k x * entry k j y
  entry_star : ∀ i j x, entry i j (star x) = star (entry j i x)
  norm_entry_le : ∀ i j x, ‖entry i j x‖ ≤ ‖x‖
  norm_unit_le : ∀ i j a, ‖unit i j a‖ ≤ ‖a‖

namespace MatrixUnits

variable {𝕜 ι L M} (U : MatrixUnits 𝕜 ι L M)

theorem ext_entry {x y : M} (h : ∀ i j, U.entry i j x = U.entry i j y) : x = y := by
  rw [← U.sum_unit x, ← U.sum_unit y]
  simp only [h]

theorem entry_sum_unit (a : ι → ι → L) (k l : ι) :
    U.entry k l (∑ i, ∑ j, U.unit i j (a i j)) = a k l := by
  simp only [map_sum, U.entry_unit]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ l) h
  · intro i _ hi
    simp [Ne.symm hi]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem unit_mul (i j k l : ι) (a b : L) :
    U.unit i j a * U.unit k l b = if j = k then U.unit i l (a * b) else 0 := by
  refine U.ext_entry fun p q => ?_
  rw [U.entry_mul, Finset.sum_eq_single j]
  · simp only [U.entry_unit]
    by_cases hjk : j = k
    · subst hjk
      by_cases hp : p = i <;> by_cases hq : q = l <;> simp [hp, hq, U.entry_unit]
    · simp [hjk]
  · intro m _ hm
    simp [U.entry_unit, hm]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem unit_star (i j : ι) (a : L) : star (U.unit i j a) = U.unit j i (star a) := by
  refine U.ext_entry fun p q => ?_
  rw [U.entry_star, U.entry_unit, U.entry_unit]
  by_cases hp : p = j <;> by_cases hq : q = i <;> simp [hp, hq]

def corner (i : ι) : L →⋆ₙₐ[𝕜] M where
  toFun := U.unit i i
  map_smul' c a := map_smul (U.unit i i) c a
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' a b := ((U.unit_mul i i i i a b).trans (by simp)).symm
  map_star' a := (U.unit_star i i a).symm

theorem corner_apply (i : ι) (a : L) : U.corner i a = U.unit i i a := rfl

section Amp

variable (r : Rep 𝕜 L)

def ampHom : M →⋆ₙₐ[𝕜] (Amp ι r.H →L[𝕜] Amp ι r.H) where
  toFun x := opMatrix fun i j => r.π (U.entry i j x)
  map_smul' c x := ContinuousLinearMap.ext fun ξ => PiLp.ext fun i => by
    simp [opMatrix_apply, Finset.smul_sum]
  map_zero' := ContinuousLinearMap.ext fun ξ => PiLp.ext fun i => by
    simp [opMatrix_apply]
  map_add' x y := ContinuousLinearMap.ext fun ξ => PiLp.ext fun i => by
    simp [opMatrix_apply, Finset.sum_add_distrib]
  map_mul' x y := by
    simp only [U.entry_mul, map_sum, map_mul]
    exact opMatrix_mul _ _
  map_star' x := by
    simp only [U.entry_star, map_star]
    exact (opMatrix_star _).symm

theorem ampHom_apply (x : M) : U.ampHom r x = opMatrix fun i j => r.π (U.entry i j x) := rfl

theorem norm_ampHom_le (x : M) : ‖U.ampHom r x‖ ≤ ((Fintype.card ι : ℝ) * Fintype.card ι) * ‖x‖ := by
  rw [ampHom_apply]
  refine (norm_opMatrix_le _).trans ?_
  calc ∑ i, ∑ j, ‖r.π (U.entry i j x)‖ ≤ ∑ _i : ι, ∑ _j : ι, ‖x‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (r.le _).trans (U.norm_entry_le i j x)
    _ = ((Fintype.card ι : ℝ) * Fintype.card ι) * ‖x‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

variable [NormedStarGroup M]

def ampRep : Rep 𝕜 M where
  H := Amp ι r.H
  π := U.ampHom r
  le := norm_map_le_of_bound (U.ampHom r) _ (U.norm_ampHom_le r)

theorem norm_rep_entry_le (x : M) (i j : ι) :
    ‖r.π (U.entry i j x)‖ ≤ ‖toMax 𝕜 M x‖ :=
  (norm_le_opMatrix (fun i j => r.π (U.entry i j x)) i j).trans (norm_rep_le_toMax (U.ampRep r) x)

end Amp

variable [NormedStarGroup M]

theorem entryMax_bound (i j : ι) (x : M) :
    ‖toMax 𝕜 L (U.entry i j x)‖ ≤ 1 * ‖toMax 𝕜 M x‖ := by
  rw [one_mul]
  exact norm_toMax_le_of (norm_nonneg _) fun r => U.norm_rep_entry_le r x i j

omit [NormedStarGroup M] in
theorem unitMax_bound (i j : ι) (a : L) :
    ‖toMax 𝕜 M (U.unit i j a)‖ ≤ 1 * ‖toMax 𝕜 L a‖ := by
  rw [one_mul]
  refine norm_toMax_le_of (norm_nonneg _) fun σ => ?_
  have hc : ‖σ.π (U.unit j j (star a * a))‖ ≤ ‖toMax 𝕜 L (star a * a)‖ :=
    norm_rep_le_toMax (σ.comap (U.corner j) (U.norm_unit_le j j)) (star a * a)
  have key : ‖σ.π (U.unit i j a)‖ * ‖σ.π (U.unit i j a)‖ ≤ ‖toMax 𝕜 L a‖ * ‖toMax 𝕜 L a‖ :=
    calc ‖σ.π (U.unit i j a)‖ * ‖σ.π (U.unit i j a)‖
        = ‖star (σ.π (U.unit i j a)) * σ.π (U.unit i j a)‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖σ.π (U.unit j j (star a * a))‖ := by
          rw [← map_star, ← map_mul, U.unit_star, U.unit_mul]
          simp
      _ ≤ ‖toMax 𝕜 L (star a * a)‖ := hc
      _ = ‖toMax 𝕜 L a‖ * ‖toMax 𝕜 L a‖ := by
          rw [map_mul, map_star, CStarRing.norm_star_mul_self]
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr key

def entryMax (i j : ι) : MaxCStar 𝕜 M →L[𝕜] MaxCStar 𝕜 L :=
  ((toMaxₗ 𝕜 L).comp (U.entry i j)).extendOfNorm (toMaxₗ 𝕜 M)

def unitMax (i j : ι) : MaxCStar 𝕜 L →L[𝕜] MaxCStar 𝕜 M :=
  ((toMaxₗ 𝕜 M).comp (U.unit i j)).extendOfNorm (toMaxₗ 𝕜 L)

theorem entryMax_toMax (i j : ι) (x : M) :
    U.entryMax i j (toMax 𝕜 M x) = toMax 𝕜 L (U.entry i j x) :=
  LinearMap.extendOfNorm_eq (f := (toMaxₗ 𝕜 L).comp (U.entry i j)) (e := toMaxₗ 𝕜 M)
    (denseRange_toMax 𝕜 M) ⟨1, U.entryMax_bound i j⟩ x

omit [NormedStarGroup M] in
theorem unitMax_toMax (i j : ι) (a : L) :
    U.unitMax i j (toMax 𝕜 L a) = toMax 𝕜 M (U.unit i j a) :=
  LinearMap.extendOfNorm_eq (f := (toMaxₗ 𝕜 M).comp (U.unit i j)) (e := toMaxₗ 𝕜 L)
    (denseRange_toMax 𝕜 L) ⟨1, U.unitMax_bound i j⟩ a

def toMatrix (x : MaxCStar 𝕜 M) : Matrix ι ι (MaxCStar 𝕜 L) :=
  Matrix.of fun i j => U.entryMax i j x

def ofMatrix (c : Matrix ι ι (MaxCStar 𝕜 L)) : MaxCStar 𝕜 M :=
  ∑ i, ∑ j, U.unitMax i j (c i j)

omit [NormedStarGroup M] in
theorem toMatrix_apply (x : MaxCStar 𝕜 M) (i j : ι) : U.toMatrix x i j = U.entryMax i j x := rfl

omit [NormedStarGroup M] in
theorem continuous_toMatrix : Continuous U.toMatrix :=
  continuous_matrix fun i j => (U.entryMax i j).continuous

omit [NormedStarGroup M] in
theorem continuous_ofMatrix : Continuous U.ofMatrix :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (U.unitMax i j).continuous.comp (continuous_id.matrix_elem i j)

omit [NormedStarGroup M] in
theorem ofMatrix_toMax (a : ι → ι → L) :
    U.ofMatrix (Matrix.of fun i j => toMax 𝕜 L (a i j)) =
      toMax 𝕜 M (∑ i, ∑ j, U.unit i j (a i j)) := by
  simp only [ofMatrix, Matrix.of_apply, unitMax_toMax, map_sum]

theorem toMatrix_toMax (x : M) :
    U.toMatrix (toMax 𝕜 M x) = Matrix.of fun i j => toMax 𝕜 L (U.entry i j x) := by
  ext i j
  exact U.entryMax_toMax i j x

theorem ofMatrix_toMatrix (x : MaxCStar 𝕜 M) : U.ofMatrix (U.toMatrix x) = x := by
  have h : U.ofMatrix ∘ U.toMatrix ∘ toMax 𝕜 M = id ∘ toMax 𝕜 M := by
    funext y
    simp only [Function.comp_apply, id, toMatrix_toMax, ofMatrix_toMax, U.sum_unit]
  exact congrFun ((denseRange_toMax 𝕜 M).equalizer
    (U.continuous_ofMatrix.comp U.continuous_toMatrix) continuous_id h) x

theorem toMatrix_ofMatrix (c : Matrix ι ι (MaxCStar 𝕜 L)) : U.toMatrix (U.ofMatrix c) = c := by
  let g : (ι → ι → L) → Matrix ι ι (MaxCStar 𝕜 L) := fun a => Matrix.of fun i j => toMax 𝕜 L (a i j)
  have hd : DenseRange g :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => denseRange_toMax 𝕜 L
  have h : U.toMatrix ∘ U.ofMatrix ∘ g = id ∘ g := by
    funext a
    simp only [Function.comp_apply, id, g, ofMatrix_toMax, toMatrix_toMax, U.entry_sum_unit]
  exact congrFun (hd.equalizer (U.continuous_toMatrix.comp U.continuous_ofMatrix) continuous_id h) c

omit [NormedStarGroup M] in
theorem toMatrix_add (x y : MaxCStar 𝕜 M) : U.toMatrix (x + y) = U.toMatrix x + U.toMatrix y := by
  ext i j
  simp [toMatrix_apply]

omit [NormedStarGroup M] in
theorem toMatrix_smul (c : 𝕜) (x : MaxCStar 𝕜 M) : U.toMatrix (c • x) = c • U.toMatrix x := by
  ext i j
  simp [toMatrix_apply]

theorem toMatrix_mul (x y : MaxCStar 𝕜 M) : U.toMatrix (x * y) = U.toMatrix x * U.toMatrix y := by
  have hd := (denseRange_toMax 𝕜 M).prodMap (denseRange_toMax 𝕜 M)
  have h : (fun p : MaxCStar 𝕜 M × MaxCStar 𝕜 M => U.toMatrix (p.1 * p.2)) ∘
        Prod.map (toMax 𝕜 M) (toMax 𝕜 M) =
      (fun p : MaxCStar 𝕜 M × MaxCStar 𝕜 M => U.toMatrix p.1 * U.toMatrix p.2) ∘
        Prod.map (toMax 𝕜 M) (toMax 𝕜 M) := by
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, ← map_mul, toMatrix_toMax]
    ext i j
    simp [Matrix.mul_apply, U.entry_mul, map_sum]
  exact congrFun (hd.equalizer (U.continuous_toMatrix.comp continuous_mul)
    ((U.continuous_toMatrix.comp continuous_fst).matrix_mul
      (U.continuous_toMatrix.comp continuous_snd)) h) (x, y)

def toMatrixHom : MaxCStar 𝕜 M →ₙₐ[𝕜] Matrix ι ι (MaxCStar 𝕜 L) where
  toFun := U.toMatrix
  map_smul' := U.toMatrix_smul
  map_zero' := by
    simpa using U.toMatrix_add 0 0
  map_add' := U.toMatrix_add
  map_mul' := U.toMatrix_mul

def ofMatrixHom : Matrix ι ι (MaxCStar 𝕜 L) →ₙₐ[𝕜] MaxCStar 𝕜 M where
  toFun := U.ofMatrix
  map_smul' c x := by
    rw [MonoidHom.id_apply]
    conv_lhs => rw [← U.toMatrix_ofMatrix x]
    rw [← U.toMatrix_smul, U.ofMatrix_toMatrix]
  map_zero' := by
    conv_lhs => rw [← U.toMatrixHom.map_zero]
    exact U.ofMatrix_toMatrix 0
  map_add' x y := by
    conv_lhs => rw [← U.toMatrix_ofMatrix x, ← U.toMatrix_ofMatrix y]
    rw [← U.toMatrix_add, U.ofMatrix_toMatrix]
  map_mul' x y := by
    conv_lhs => rw [← U.toMatrix_ofMatrix x, ← U.toMatrix_ofMatrix y]
    rw [← U.toMatrix_mul, U.ofMatrix_toMatrix]

omit [Fintype ι] [NormedStarGroup M] in
theorem continuous_single (k : ι) : Continuous fun c : MaxCStar 𝕜 L => Matrix.single k k c :=
  continuous_matrix fun i j => by
    by_cases h : k = i ∧ k = j
    · obtain ⟨rfl, rfl⟩ := h
      have e : (fun c : MaxCStar 𝕜 L => Matrix.single k k c k k) = fun c => c :=
        funext fun c => by simp [Matrix.single]
      rw [e]
      exact continuous_id
    · have e : (fun c : MaxCStar 𝕜 L => Matrix.single k k c i j) = fun _ => 0 :=
        funext fun c => by simp [Matrix.single, h]
      rw [e]
      exact continuous_const

theorem toMatrix_corner (k : ι) (c : MaxCStar 𝕜 L) :
    U.toMatrix (maxMap (U.corner k) (U.norm_unit_le k k) c) = Matrix.single k k c := by
  have h : (fun c => U.toMatrix (maxMap (U.corner k) (U.norm_unit_le k k) c)) ∘ toMax 𝕜 L =
      (fun c => Matrix.single k k c) ∘ toMax 𝕜 L := by
    funext a
    change U.toMatrix (toMax 𝕜 M (U.unit k k a)) = Matrix.single k k (toMax 𝕜 L a)
    rw [toMatrix_toMax]
    ext i j
    rw [Matrix.of_apply, U.entry_unit]
    by_cases h : i = k ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h
      simp [Matrix.single_apply_same]
    · have h' : ¬(k = i ∧ k = j) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp only [Matrix.single, Matrix.of_apply, h, h', ite_false, map_zero]
  exact congrFun ((denseRange_toMax 𝕜 L).equalizer
    (U.continuous_toMatrix.comp (continuous_maxMap _ _)) (continuous_single k) h) c

end MatrixUnits

end Units

end Bost.Corollaries
