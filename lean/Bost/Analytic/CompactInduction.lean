module

public import Bost.Analytic.InducedCoefficients
public import Bost.CrossedProduct.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

noncomputable section

open scoped ZeroAtInfty BigOperators
open Filter Metric ZeroAtInftyContinuousMap

namespace Bost.Analytic

variable {𝕜 G X A : Type*} [NormedField 𝕜] [Group G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  (o : X) (s : X → G) (hs : ∀ x, s x • o = x)

def inducedCocycle (g : G) (x : X) : MulAction.stabilizer G o :=
  (inducedCoordinates o s hs x g).2

omit [TopologicalSpace X] [DiscreteTopology X] in
theorem inducedCocycle_val (g : G) (x : X) :
    (inducedCocycle o s hs g x).val = (s x)⁻¹ * g * s (g⁻¹ • x) := rfl

omit [TopologicalSpace X] [DiscreteTopology X] in
@[simp] theorem inducedCocycle_one (x : X) : inducedCocycle o s hs 1 x = 1 := by
  apply Subtype.ext
  simp [inducedCocycle_val]

omit [TopologicalSpace X] [DiscreteTopology X] in
theorem inducedCocycle_mul (g h : G) (x : X) :
    inducedCocycle o s hs (g * h) x =
      inducedCocycle o s hs g x * inducedCocycle o s hs h (g⁻¹ • x) := by
  apply Subtype.ext
  simp only [inducedCocycle_val, Subgroup.coe_mul, mul_inv_rev, mul_smul]
  group

variable (β : IsometricAction 𝕜 (MulAction.stabilizer G o) A)

def inducedTranslate (g : G) (f : C₀(X, A)) : C₀(X, A) where
  toFun x := β (inducedCocycle o s hs g x) (f (g⁻¹ • x))
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have ht : Tendsto (fun x : X => g⁻¹ • x) (cocompact X) (cocompact X) := by
      rw [cocompact_eq_cofinite]
      have hi : Function.Injective (fun x : X => g⁻¹ • x) := fun x y h => by
        simpa only [smul_inv_smul] using congrArg (fun z : X => g • z) h
      exact hi.tendsto_cofinite
    have hf := (zero_at_infty f).comp ht
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hf ε hε] with x hx
    simpa only [Function.comp_apply, dist_zero_right, IsometricAction.norm_apply] using hx

@[simp] theorem inducedTranslate_apply (g : G) (f : C₀(X, A)) (x : X) :
    inducedTranslate o s hs β g f x = β (inducedCocycle o s hs g x) (f (g⁻¹ • x)) := rfl

@[simp] theorem inducedTranslate_one (f : C₀(X, A)) :
    inducedTranslate o s hs β 1 f = f := by
  ext x
  simp

theorem inducedTranslate_mul (g h : G) (f : C₀(X, A)) :
    inducedTranslate o s hs β (g * h) f =
      inducedTranslate o s hs β g (inducedTranslate o s hs β h f) := by
  ext x
  simp only [inducedTranslate_apply, inducedCocycle_mul, mul_inv_rev, mul_smul,
    IsometricAction.mul_apply]

theorem inducedTranslate_norm_le (g : G) (f : C₀(X, A)) :
    ‖inducedTranslate o s hs β g f‖ ≤ ‖f‖ := by
  change ‖(inducedTranslate o s hs β g f).toBCF‖ ≤ ‖f‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
  intro x
  change ‖β (inducedCocycle o s hs g x) (f (g⁻¹ • x))‖ ≤ ‖f‖
  rw [IsometricAction.norm_apply]
  exact f.toBCF.norm_coe_le_norm _

theorem inducedTranslate_norm (g : G) (f : C₀(X, A)) :
    ‖inducedTranslate o s hs β g f‖ = ‖f‖ := by
  refine le_antisymm (inducedTranslate_norm_le o s hs β g f) ?_
  have h := inducedTranslate_norm_le o s hs β g⁻¹ (inducedTranslate o s hs β g f)
  rwa [← inducedTranslate_mul, inv_mul_cancel, inducedTranslate_one] at h

def inducedRingEquiv (g : G) : C₀(X, A) ≃+* C₀(X, A) where
  toFun := inducedTranslate o s hs β g
  invFun := inducedTranslate o s hs β g⁻¹
  left_inv f := by rw [← inducedTranslate_mul, inv_mul_cancel, inducedTranslate_one]
  right_inv f := by rw [← inducedTranslate_mul, mul_inv_cancel, inducedTranslate_one]
  map_add' f f' := by ext x; simp
  map_mul' f f' := by ext x; simp

def inducedAction : IsometricAction 𝕜 G C₀(X, A) where
  toMonoidHom :=
    { toFun := inducedRingEquiv o s hs β
      map_one' := by
        apply RingEquiv.ext
        exact inducedTranslate_one o s hs β
      map_mul' := fun g h => by
        apply RingEquiv.ext
        intro f
        exact inducedTranslate_mul o s hs β g h f }
  norm_toMonoidHom g f := inducedTranslate_norm o s hs β g f
  smul_toMonoidHom g c f := by
    change inducedTranslate o s hs β g (c • f) = c • inducedTranslate o s hs β g f
    ext x
    simp

@[simp] theorem inducedAction_apply (g : G) (f : C₀(X, A)) (x : X) :
    inducedAction o s hs β g f x = β (inducedCocycle o s hs g x) (f (g⁻¹ • x)) := rfl

section Cut

variable {Y B : Type*} [TopologicalSpace Y] [DiscreteTopology Y] [NormedAddCommGroup B]

def cutInducedRows (D : Finset Y) (f : C₀(Y, B)) : C₀(Y, B) where
  toFun y :=
    open Classical in
    if y ∈ D then f y else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [D.finite_toSet.compl_mem_cofinite] with y hy
    simp [show y ∉ D from hy]

theorem cutInducedRows_apply (D : Finset Y) (f : C₀(Y, B)) (y : Y) [DecidableEq Y] :
    cutInducedRows D f y = if y ∈ D then f y else 0 := by
  by_cases hy : y ∈ D <;> simp [cutInducedRows, hy]

theorem norm_cutInducedRows_le (D : Finset Y) (f : C₀(Y, B)) :
    ‖cutInducedRows D f‖ ≤ ‖f‖ := by
  classical
  change ‖(cutInducedRows D f).toBCF‖ ≤ ‖f‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
  intro y
  change ‖cutInducedRows D f y‖ ≤ ‖f‖
  rw [cutInducedRows_apply]
  split
  · exact f.toBCF.norm_coe_le_norm _
  · simp

theorem exists_cutInducedRows_close (f : C₀(Y, B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset Y, ‖f - cutInducedRows D f‖ ≤ ε := by
  classical
  have h := Metric.tendsto_nhds.1 (zero_at_infty f) ε hε
  rw [cocompact_eq_cofinite] at h
  have hf : Set.Finite {y | ¬ ‖f y‖ < ε} := by
    simpa only [dist_zero_right, eventually_cofinite] using h
  refine ⟨hf.toFinset, ?_⟩
  change ‖(f - cutInducedRows hf.toFinset f).toBCF‖ ≤ ε
  apply (BoundedContinuousFunction.norm_le hε.le).2
  intro y
  change ‖f y - cutInducedRows hf.toFinset f y‖ ≤ ε
  rw [cutInducedRows_apply]
  split
  · simp [hε.le]
  · rename_i hy
    have hlt : ‖f y‖ < ε := by simpa [Set.Finite.mem_toFinset] using hy
    simpa only [sub_zero] using hlt.le

theorem norm_sub_cutInducedRows_mono {D E : Finset Y} (hDE : D ⊆ E) (f : C₀(Y, B)) :
    ‖f - cutInducedRows E f‖ ≤ ‖f - cutInducedRows D f‖ := by
  classical
  change ‖(f - cutInducedRows E f).toBCF‖ ≤ ‖f - cutInducedRows D f‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro y
  change ‖f y - cutInducedRows E f y‖ ≤ _
  by_cases hy : y ∈ E
  · simp [cutInducedRows_apply, hy]
  · have hd : y ∉ D := fun h => hy (hDE h)
    rw [cutInducedRows_apply, ite_eq_right hy]
    have h := (f - cutInducedRows D f).toBCF.norm_coe_le_norm y
    change ‖f y - cutInducedRows D f y‖ ≤ ‖f - cutInducedRows D f‖ at h
    simpa only [cutInducedRows_apply, ite_eq_right hd] using h

end Cut

section Corners

local notation "RInd" => CrossedProduct (inducedAction o s hs β)

def InInducedCorner (D : Finset X) (a : RInd) : Prop :=
  ∀ g x, (x ∉ D ∨ g⁻¹ • x ∉ D) → a g x = 0

private theorem sum_mem_inducedCorner {ι : Type*} (D : Finset X) (F : Finset ι)
    (u : ι → RInd) (hu : ∀ i ∈ F, InInducedCorner o s hs β D (u i)) :
    InInducedCorner o s hs β D (∑ i ∈ F, u i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [InInducedCorner]
  | @insert i F hi ih =>
    intro g x hx
    rw [Finset.sum_insert hi, CrossedProduct.add_apply]
    change u i g x + (∑ j ∈ F, u j) g x = 0
    rw [hu i (Finset.mem_insert_self i F) g x hx,
      ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)) g x hx, add_zero]

variable [CompleteSpace A]

theorem exists_inducedCorner_close (a : RInd) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Finset X) (b : RInd), InInducedCorner o s hs β D b ∧ ‖a - b‖ < ε := by
  classical
  obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.1 a.hasSum_single (ε / 2) (by positivity)).exists
  change dist (∑ g ∈ F, CrossedProduct.single g (a g)) a < ε / 2 at hF
  let δ : ℝ := ε / (2 * (F.card + 1))
  have hδ : 0 < δ := by positivity
  choose L hL using fun g : G => exists_cutInducedRows_close (a g) hδ
  let D₀ := F.biUnion L
  let D : Finset X := D₀ ∪ F.biUnion (fun g => D₀.image (fun x => g⁻¹ • x))
  let b : RInd := ∑ g ∈ F, CrossedProduct.single g (cutInducedRows D₀ (a g))
  have hb : InInducedCorner o s hs β D b := by
    apply sum_mem_inducedCorner o s hs β D
    intro g hg k x hx
    by_cases hk : k = g
    · subst k
      have hnot : x ∉ D₀ := by
        intro hmem
        exact hx.elim (fun h => h (Finset.mem_union_left _ hmem)) fun h =>
          h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg,
            Finset.mem_image_of_mem (fun x => g⁻¹ • x) hmem⟩))
      simp [CrossedProduct.single_apply_self, cutInducedRows_apply, hnot]
    · simp [CrossedProduct.single_apply_of_ne hk]
  refine ⟨D, b, hb, ?_⟩
  let c : RInd := ∑ g ∈ F, CrossedProduct.single g (a g)
  have h₀ : ‖a - c‖ < ε / 2 := by simpa [c, dist_eq_norm, norm_sub_rev] using hF
  have h₁ : ‖c - b‖ ≤ F.card * δ := by
    unfold c b
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : G => δ) fun g hg => ?_).trans ?_
    · change ‖CrossedProduct.singleₗ g (a g) - CrossedProduct.singleₗ g (cutInducedRows D₀ (a g))‖ ≤ δ
      rw [← map_sub, CrossedProduct.singleₗ_apply, CrossedProduct.norm_single]
      exact (norm_sub_cutInducedRows_mono (fun y hy => Finset.mem_biUnion.mpr ⟨g, hg, hy⟩) _).trans (hL g)
    · simp
  have h₂ : (F.card : ℝ) * δ ≤ ε / 2 := by
    dsimp only [δ]
    have hp : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
    calc
      (F.card : ℝ) * (ε / (2 * ((F.card : ℝ) + 1))) =
          ((F.card : ℝ) * ε) / (2 * ((F.card : ℝ) + 1)) := by
        simp only [div_eq_mul_inv, mul_assoc]
      _ ≤ ε / 2 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  calc
    ‖a - b‖ = ‖(a - c) + (c - b)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖a - c‖ + ‖c - b‖ := norm_add_le _ _
    _ < ε := by linarith [h₁.trans h₂]

variable [Fintype (MulAction.stabilizer G o)]

def inducedCornerLabels (D : Finset X) : Finset G := by
  classical
  exact Finset.univ.image (fun v : ↥D × ↥D × MulAction.stabilizer G o =>
    inducedLabel o s v.1.1 v.2.1.1 v.2.2)

omit [CompleteSpace A] in
theorem inducedCorner_apply_eq_zero {D : Finset X} {a : RInd}
    (ha : InInducedCorner o s hs β D a) {g : G} (hg : g ∉ inducedCornerLabels o s D) :
    a g = 0 := by
  ext x
  change a g x = 0
  by_contra hn
  have hx : x ∈ D := by
    by_contra hx
    exact hn (ha g x (Or.inl hx))
  have hy : g⁻¹ • x ∈ D := by
    by_contra hy
    exact hn (ha g x (Or.inr hy))
  apply hg
  classical
  let j : ↥D × ↥D × MulAction.stabilizer G o :=
    (⟨x, hx⟩, ⟨g⁻¹ • x, hy⟩, inducedCocycle o s hs g x)
  apply Finset.mem_image.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  exact (inducedCoordinates o s hs x).symm_apply_apply g

def inducedCornerMatrix (D : Finset X) (a : RInd) : Matrix ↥D ↥D (CrossedProduct β) :=
  fun x y =>
    CrossedProduct.mk (fun h => a (inducedLabel o s x.1 y.1 h) x.1) (summable_of_ne_finset_zero (s := Finset.univ) (by simp))

omit [CompleteSpace A] in
@[simp] theorem inducedCornerMatrix_apply (D : Finset X) (a : RInd) (x y : ↥D)
    (h : MulAction.stabilizer G o) :
    inducedCornerMatrix o s hs β D a x y h = a (inducedLabel o s x.1 y.1 h) x.1 := rfl

def rowFromCornerMatrix (D : Finset X) (B : Matrix ↥D ↥D (CrossedProduct β))
    (g : G) : C₀(X, A) := by
  classical
  exact
    { toFun := fun x =>
        if hx : x ∈ D then
          if hy : g⁻¹ • x ∈ D then B ⟨x, hx⟩ ⟨g⁻¹ • x, hy⟩ (inducedCocycle o s hs g x) else 0
        else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [D.finite_toSet.compl_mem_cofinite] with x hx
        simp [show x ∉ D from hx] }

omit [CompleteSpace A] [Fintype (MulAction.stabilizer G o)] in
theorem rowFromCornerMatrix_apply (D : Finset X) (B : Matrix ↥D ↥D (CrossedProduct β))
    (g : G) (x : X) [DecidableEq X] :
    rowFromCornerMatrix o s hs β D B g x =
      if hx : x ∈ D then
        if hy : g⁻¹ • x ∈ D then B ⟨x, hx⟩ ⟨g⁻¹ • x, hy⟩ (inducedCocycle o s hs g x) else 0
      else 0 := by
  by_cases hx : x ∈ D <;> by_cases hy : g⁻¹ • x ∈ D <;> simp [rowFromCornerMatrix, hx, hy]

omit [CompleteSpace A] in
theorem rowFromCornerMatrix_off (D : Finset X) (B : Matrix ↥D ↥D (CrossedProduct β))
    (g : G) (hg : g ∉ inducedCornerLabels o s D) :
    rowFromCornerMatrix o s hs β D B g = 0 := by
  classical
  ext x
  rw [rowFromCornerMatrix_apply]
  by_cases hx : x ∈ D
  · by_cases hy : g⁻¹ • x ∈ D
    · exfalso
      apply hg
      let j : ↥D × ↥D × MulAction.stabilizer G o :=
        (⟨x, hx⟩, ⟨g⁻¹ • x, hy⟩, inducedCocycle o s hs g x)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (inducedCoordinates o s hs x).symm_apply_apply g⟩
    · simp [hx, hy]
  · simp [hx]

def fromInducedCornerMatrix (D : Finset X) (B : Matrix ↥D ↥D (CrossedProduct β)) : RInd :=
  CrossedProduct.mk (rowFromCornerMatrix o s hs β D B)
    (summable_of_ne_finset_zero (s := inducedCornerLabels o s D) fun g hg => by
      rw [rowFromCornerMatrix_off o s hs β D B g hg, norm_zero])

omit [CompleteSpace A] in
theorem fromInducedCornerMatrix_mem (D : Finset X) (B : Matrix ↥D ↥D (CrossedProduct β)) :
    InInducedCorner o s hs β D (fromInducedCornerMatrix o s hs β D B) := by
  classical
  intro g x hx
  change rowFromCornerMatrix o s hs β D B g x = 0
  rcases hx with hx | hx <;> simp [rowFromCornerMatrix_apply, hx]

def inducedCornerEquiv (D : Finset X) :
    {a : RInd // InInducedCorner o s hs β D a} ≃ Matrix ↥D ↥D (CrossedProduct β) where
  toFun a := inducedCornerMatrix o s hs β D a.1
  invFun B := ⟨fromInducedCornerMatrix o s hs β D B, fromInducedCornerMatrix_mem o s hs β D B⟩
  left_inv a := by
    classical
    apply Subtype.ext
    apply CrossedProduct.ext
    intro g
    ext x
    change rowFromCornerMatrix o s hs β D (inducedCornerMatrix o s hs β D a.1) g x = a.1 g x
    rw [rowFromCornerMatrix_apply]
    by_cases hx : x ∈ D
    · by_cases hy : g⁻¹ • x ∈ D
      · simp only [dite_eq_left hx, dite_eq_left hy, inducedCornerMatrix_apply]
        change a.1 ((inducedCoordinates o s hs x).symm (inducedCoordinates o s hs x g)) x = _
        rw [Equiv.symm_apply_apply]
      · rw [dite_eq_left hx, dite_eq_right hy, a.property g x (Or.inr hy)]
    · rw [dite_eq_right hx, a.property g x (Or.inl hx)]
  right_inv B := by
    classical
    apply Matrix.ext
    intro x y
    apply CrossedProduct.ext
    intro h
    change rowFromCornerMatrix o s hs β D B (inducedLabel o s x.1 y.1 h) x.1 = B x y h
    have e : (inducedCoordinates o s hs x.1) (inducedLabel o s x.1 y.1 h) = (y.1, h) :=
      by
        simpa only [inducedCoordinates_symm_apply] using
          (inducedCoordinates o s hs x.1).apply_symm_apply (y.1, h)
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    change (inducedLabel o s x.1 y.1 h)⁻¹ • x.1 = y.1 at e₁
    change inducedCocycle o s hs (inducedLabel o s x.1 y.1 h) x.1 = h at e₂
    rw [rowFromCornerMatrix_apply]
    simp only [dite_eq_left x.property, e₁, dite_eq_left y.property, e₂]

def inducedEval (x : X) : C₀(X, A) →L[𝕜] A :=
  LinearMap.mkContinuous
    { toFun := fun a => a x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by rw [one_mul]; exact f.toBCF.norm_coe_le_norm x)

omit [Fintype (MulAction.stabilizer G o)] in
theorem isClosed_inducedCorner (D : Finset X) :
    IsClosed {a : RInd | InInducedCorner o s hs β D a} := by
  have hset : {a : RInd | InInducedCorner o s hs β D a} =
      ⋂ (g : G) (x : X) (_ : x ∉ D ∨ g⁻¹ • x ∉ D), {a : RInd | a g x = 0} := by
    ext a
    simp [InInducedCorner]
  rw [hset]
  refine isClosed_iInter fun g => isClosed_iInter fun x => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((inducedEval (𝕜 := 𝕜) (A := A) x).continuous.comp
    (CrossedProduct.continuous_eval g)) continuous_const

theorem inducedCorner_norm_le_comparison {E : Type*} [Norm E] (compare : RInd → E)
    (hcoef : ∀ (a : RInd) (g : G), ‖a g‖ ≤ ‖compare a‖)
    {D : Finset X} {a : RInd} (ha : InInducedCorner o s hs β D a) :
    ‖a‖ ≤ (inducedCornerLabels o s D).card * ‖compare a‖ := by
  rw [CrossedProduct.norm_eq_tsum, tsum_eq_sum (s := inducedCornerLabels o s D)
    (fun g hg => by rw [inducedCorner_apply_eq_zero o s hs β ha hg, norm_zero])]
  calc
    ∑ g ∈ inducedCornerLabels o s D, ‖a g‖ ≤
        ∑ _g ∈ inducedCornerLabels o s D, ‖compare a‖ :=
      Finset.sum_le_sum fun g _ => hcoef a g
    _ = _ := by simp

omit [Fintype (MulAction.stabilizer G o)] in
theorem induced_mul_apply (a b : RInd) (k : G) (x : X) :
    (a * b) k x = ∑' g, a g x * β (inducedCocycle o s hs g x) (b (g⁻¹ * k) (g⁻¹ • x)) := by
  change inducedEval (𝕜 := 𝕜) x ((a * b) k) = _
  rw [CrossedProduct.mul_apply, (inducedEval (𝕜 := 𝕜) (A := A) x).map_tsum
    (CrossedProduct.summable_mul_conv a b k)]
  rfl

omit [Fintype (MulAction.stabilizer G o)] in
theorem mul_mem_inducedCorner {D : Finset X} {a b : RInd}
    (ha : InInducedCorner o s hs β D a) (hb : InInducedCorner o s hs β D b) :
    InInducedCorner o s hs β D (a * b) := by
  intro k x h
  rw [induced_mul_apply]
  refine (tsum_congr (g := fun _ : G => (0 : A)) fun g => ?_).trans tsum_zero
  rcases h with hx | hy
  · rw [ha g x (Or.inl hx), zero_mul]
  · have hSource : (g⁻¹ * k)⁻¹ • (g⁻¹ • x) = k⁻¹ • x := by
      rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
    rw [hb (g⁻¹ * k) (g⁻¹ • x) (Or.inr (by rwa [hSource])), map_zero, mul_zero]

omit [Fintype (MulAction.stabilizer G o)] in
def inducedCornerSubalgebra (D : Finset X) : NonUnitalSubalgebra 𝕜 RInd where
  carrier := {a | InInducedCorner o s hs β D a}
  mul_mem' := mul_mem_inducedCorner o s hs β
  zero_mem' := by simp [InInducedCorner]
  add_mem' {a b} ha hb := by
    intro g x hx
    rw [CrossedProduct.add_apply]
    change a g x + b g x = 0
    rw [ha g x hx, hb g x hx, add_zero]
  smul_mem' r a ha := by
    intro g x hx
    rw [CrossedProduct.smul_apply]
    change r • a g x = 0
    rw [ha g x hx, smul_zero]

omit [Fintype (MulAction.stabilizer G o)] in
instance inducedCorner_completeSpace (D : Finset X) :
    CompleteSpace (inducedCornerSubalgebra o s hs β D) :=
  (isClosed_inducedCorner o s hs β D).completeSpace_coe

theorem inducedCorner_closedEmbedding {E : Type*} [NormedAddCommGroup E]
    (compare : RInd →+ E) (hc : UniformContinuous compare)
    (hcoef : ∀ (a : RInd) (g : G), ‖a g‖ ≤ ‖compare a‖) (D : Finset X) :
    Topology.IsClosedEmbedding (fun a : inducedCornerSubalgebra o s hs β D => compare a.val) := by
  have h : AntilipschitzWith (inducedCornerLabels o s D).card
      (fun a : inducedCornerSubalgebra o s hs β D => compare a.val) :=
    AntilipschitzWith.of_le_mul_dist (fun a b => by
      have hab := (inducedCornerSubalgebra o s hs β D).sub_mem a.property b.property
      change dist a.val b.val ≤ _
      simpa only [dist_eq_norm, map_sub, NNReal.coe_natCast] using
        inducedCorner_norm_le_comparison o s hs β compare hcoef hab)
  exact h.isClosedEmbedding (hc.comp uniformContinuous_subtype_val)

omit [TopologicalSpace X] [DiscreteTopology X] [Fintype (MulAction.stabilizer G o)] in
private theorem inducedCoordinates_label (x y : X) (h : MulAction.stabilizer G o) :
    inducedCoordinates o s hs x (inducedLabel o s x y h) = (y, h) := by
  simpa only [inducedCoordinates_symm_apply] using
    (inducedCoordinates o s hs x).apply_symm_apply (y, h)

omit [TopologicalSpace X] [DiscreteTopology X] [Fintype ↥(MulAction.stabilizer G o)] in
private theorem inducedLabel_quotient (x y z : X) (h k : MulAction.stabilizer G o) :
    (inducedLabel o s x y h)⁻¹ * inducedLabel o s x z k =
      inducedLabel o s y z (h⁻¹ * k) := by
  have e := inducedLabel_mul o s x y z h (h⁻¹ * k)
  rw [mul_inv_cancel_left] at e
  rw [← e, inv_mul_cancel_left]

theorem inducedCornerMatrix_mul {D : Finset X} {a b : RInd}
    (ha : InInducedCorner o s hs β D a) :
    inducedCornerMatrix o s hs β D (a * b) =
      inducedCornerMatrix o s hs β D a * inducedCornerMatrix o s hs β D b := by
  classical
  apply Matrix.ext
  intro x z
  apply CrossedProduct.ext
  intro k
  let K := inducedLabel o s x.1 z.1 k
  let e : ↥D × MulAction.stabilizer G o ↪ G :=
    (Function.Embedding.prodMap (Function.Embedding.subtype _) (Function.Embedding.refl _)).trans
      (inducedCoordinates o s hs x.1).symm.toEmbedding
  let E : Finset G := Finset.univ.map e
  let f : G → A := fun g => a g x.1 * β (inducedCocycle o s hs g x.1) (b (g⁻¹ * K) (g⁻¹ • x.1))
  have he (y : ↥D × MulAction.stabilizer G o) : e y = inducedLabel o s x.1 y.1.1 y.2 := rfl
  have hF (g : G) (hg : g ∉ E) : f g = 0 := by
    have hbad : g⁻¹ • x.1 ∉ D := by
      intro hy
      let j : ↥D × MulAction.stabilizer G o := (⟨g⁻¹ • x.1, hy⟩, inducedCocycle o s hs g x.1)
      have hj : e j = g := (inducedCoordinates o s hs x.1).symm_apply_apply g
      exact hg (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
    change a g x.1 * _ = 0
    rw [ha g x.1 (Or.inr hbad), zero_mul]
  change (a * b) K x.1 = (inducedCornerMatrix o s hs β D a * inducedCornerMatrix o s hs β D b) x z k
  rw [induced_mul_apply, Matrix.mul_apply]
  change (∑' g, f g) = CrossedProduct.eval k
    (∑ y : ↥D, inducedCornerMatrix o s hs β D a x y * inducedCornerMatrix o s hs β D b y z)
  rw [map_sum, tsum_eq_sum hF, Finset.sum_map, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y hy
  rw [CrossedProduct.eval_apply, CrossedProduct.mul_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro h hh
  have ht := inducedCoordinates_label o s hs x.1 y.1 h
  have hx : (e (y, h))⁻¹ • x.1 = y.1 := congrArg Prod.fst ht
  have hc : inducedCocycle o s hs (e (y, h)) x.1 = h := congrArg Prod.snd ht
  have hK : (e (y, h))⁻¹ * K = inducedLabel o s y.1 z.1 (h⁻¹ * k) :=
    inducedLabel_quotient o s x.1 y.1 z.1 h k
  change f (e (y, h)) =
    inducedCornerMatrix o s hs β D a x y h * β h (inducedCornerMatrix o s hs β D b y z (h⁻¹ * k))
  simp only [f, hx, hc, hK, inducedCornerMatrix_apply]
  rw [he]

def inducedCornerRingEquiv (D : Finset X) :
    inducedCornerSubalgebra o s hs β D ≃+* Matrix ↥D ↥D (CrossedProduct β) where
  toEquiv := inducedCornerEquiv o s hs β D
  map_add' a b := by
    apply Matrix.ext
    intro x y
    apply CrossedProduct.ext
    intro h
    rfl
  map_mul' a b := inducedCornerMatrix_mul o s hs β a.property

end Corners

end Bost.Analytic
