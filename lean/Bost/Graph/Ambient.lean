module

public import Bost.Graph.Support

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure WithLp

namespace Bost.Graph

section Allowed

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  {α : IsometricAction ℂ G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {Q ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {z : ι → EFin X} {τ : Fin n → Q} {θ : ℝ} {x : Q → I}

local notation "𝔏" => LocallyCompact.HaarCrossedProduct α μ
local notation "𝔅" => Analytic.BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

open LocallyCompact.HaarCrossedProduct

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem supported_mono {s t : Set G} {a : 𝔏} (ha : Supported s a) (hst : s ⊆ t) :
    Supported t a :=
  ha.mono fun _ hg hgt => hg fun hgs => hgt (hst hgs)

omit [Fintype ι] [DecidableEq ι] in
theorem allowed_add {M N : Matrix ι ι 𝔅} (hM : Allowed α μ z τ θ x M)
    (hN : Allowed α μ z τ θ x N) : Allowed α μ z τ θ x (M + N) := by
  intro i i'
  refine ⟨fun h => ?_, supported_add (hM i i').2 (hN i i').2⟩
  by_contra h1
  apply h
  have h₁ : (ofLp (M i i')).fst = 0 := by
    by_contra h2
    exact h1 ((hM i i').1 h2)
  have h₂ : (ofLp (N i i')).fst = 0 := by
    by_contra h2
    exact h1 ((hN i i').1 h2)
  change (ofLp (M i i')).fst + (ofLp (N i i')).fst = 0
  rw [h₁, h₂, add_zero]

theorem allowed_algebraMap (c : ℂ) : Allowed α μ z τ θ x (algebraMap ℂ (Matrix ι ι 𝔅) c) := by
  intro i i'
  rw [Matrix.algebraMap_matrix_apply]
  by_cases h : i = i'
  · subst h
    rw [ite_eq_left rfl]
    exact ⟨fun _ => one_mem_matchSet_self z τ θ x i, supported_zero _⟩
  · rw [ite_eq_right h]
    exact ⟨fun h0 => absurd rfl h0, supported_zero _⟩

omit [DecidableEq ι] in
theorem allowed_mul {M N : Matrix ι ι 𝔅} (hM : Allowed α μ z τ θ x M)
    (hN : Allowed α μ z τ θ x N) : Allowed α μ z τ θ x (M * N) := by
  intro i i'
  constructor
  · intro h
    have hs : Analytic.scalarQuotient ℂ ((M * N) i i') =
        ∑ k, Analytic.scalarQuotient ℂ (M i k) * Analytic.scalarQuotient ℂ (N k i') := by
      rw [Matrix.mul_apply, _root_.map_sum]
      exact Finset.sum_congr rfl fun k _ => map_mul _ _ _
    have h' : Analytic.scalarQuotient ℂ ((M * N) i i') ≠ 0 := h
    rw [hs] at h'
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    have hk₁ : (ofLp (M i k)).fst ≠ 0 := left_ne_zero_of_mul hk
    have hk₂ : (ofLp (N k i')).fst ≠ 0 := right_ne_zero_of_mul hk
    simpa using mul_mem_matchSet ((hM i k).1 hk₁) ((hN k i').1 hk₂)
  · rw [Matrix.mul_apply]
    refine Finset.sum_induction _ (fun b : 𝔅 => Supported (matchSet z τ θ x i i') (ofLp b).snd)
      (fun _ _ ha hb => supported_add ha hb) (supported_zero _) fun k _ => ?_
    change Supported _ ((ofLp (M i k)).fst • (ofLp (N k i')).snd +
      (ofLp (N k i')).fst • (ofLp (M i k)).snd + (ofLp (M i k)).snd * (ofLp (N k i')).snd)
    refine supported_add (supported_add ?_ ?_)
      (supported_mul (hM i k).2 (hN k i').2 fun _ hg _ hh => mul_mem_matchSet hg hh)
    · by_cases h0 : (ofLp (M i k)).fst = 0
      · rw [h0, zero_smul]
        exact supported_zero _
      · refine supported_smul _ (supported_mono (hN k i').2 fun g hg => ?_)
        simpa using mul_mem_matchSet ((hM i k).1 h0) hg
    · by_cases h0 : (ofLp (N k i')).fst = 0
      · rw [h0, zero_smul]
        exact supported_zero _
      · refine supported_smul _ (supported_mono (hM i k).2 fun g hg => ?_)
        simpa using mul_mem_matchSet hg ((hN k i').1 h0)

end Allowed

section Ambient

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {Y κ : Type} [Fintype Y] [Fintype κ] [DecidableEq κ]
  {n : ℕ} (z : κ → EFin X) (τ : Fin n → Y) (θ : ℝ)

local notation "𝔏" => LocallyCompact.HaarCrossedProduct α μ
local notation "𝔅" => Analytic.BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

def valAt {R : Type*} [TopologicalSpace R] (x : Y → I) (F : Matrix κ κ C(Y → I, R)) :
    Matrix κ κ R :=
  F.map fun f => f x

omit [Fintype Y] [DecidableEq κ] [Fintype κ] in
theorem valAt_apply {R : Type*} [TopologicalSpace R] (x : Y → I) (F : Matrix κ κ C(Y → I, R))
    (i i' : κ) : valAt x F i i' = F i i' x := rfl

omit [Fintype Y] [DecidableEq κ] [Fintype κ] in
theorem valAt_add {R : Type*} [TopologicalSpace R] [Add R] [ContinuousAdd R] (x : Y → I)
    (F F' : Matrix κ κ C(Y → I, R)) : valAt x (F + F') = valAt x F + valAt x F' := rfl

omit [Fintype Y] [DecidableEq κ] in
theorem valAt_mul {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocSemiring R]
    [IsTopologicalSemiring R] (x : Y → I) (F F' : Matrix κ κ C(Y → I, R)) :
    valAt x (F * F') = valAt x F * valAt x F' := by
  refine Matrix.ext fun i i' => ?_
  simp only [valAt, Matrix.map_apply, Matrix.mul_apply, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.mul_apply]

omit [Fintype Y] in
theorem valAt_algebraMap {R : Type*} [TopologicalSpace R] [CommSemiring R] [IsTopologicalSemiring R]
    {S : Type*} [TopologicalSpace S] [Semiring S] [IsTopologicalSemiring S] [Algebra R S]
    [ContinuousSMul R S] (x : Y → I) (c : R) :
    valAt x (algebraMap R (Matrix κ κ C(Y → I, S)) c) = algebraMap R (Matrix κ κ S) c := by
  refine Matrix.ext fun i i' => ?_
  rw [valAt_apply, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
  split_ifs
  · rfl
  · rfl

omit [Fintype κ] [DecidableEq κ] in
theorem scalarPart_add {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L] [IsScalarTower ℂ L L]
    [SMulCommClass ℂ L L] (M N : Matrix κ κ (Analytic.BanachUnitization ℂ L)) :
    scalarPart (M + N) = scalarPart M + scalarPart N :=
  Matrix.map_add _ (map_add _) M N

theorem scalarPart_algebraMap {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] (c : ℂ) :
    scalarPart (algebraMap ℂ (Matrix κ κ (Analytic.BanachUnitization ℂ L)) c) =
      algebraMap ℂ (Matrix κ κ (Analytic.BanachUnitization ℂ L)) c := by
  refine Matrix.ext fun i i' => ?_
  rw [scalarPart, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
  split_ifs
  · rfl
  · exact map_zero _

def ambient : Subalgebra ℂ (Matrix κ κ C(Y → I, 𝔅)) where
  carrier := {F | ∀ x, Allowed α μ z τ θ x (valAt x F) ∧
    (x ∈ Outside τ θ → scalarPart (valAt x F) = valAt x F)}
  mul_mem' {F F'} hF hF' := fun x => by
    rw [valAt_mul]
    refine ⟨allowed_mul (hF x).1 (hF' x).1, fun hx => ?_⟩
    rw [scalarPart_mul, (hF x).2 hx, (hF' x).2 hx]
  add_mem' {F F'} hF hF' := fun x => by
    rw [valAt_add]
    refine ⟨allowed_add (hF x).1 (hF' x).1, fun hx => ?_⟩
    rw [scalarPart_add, (hF x).2 hx, (hF' x).2 hx]
  algebraMap_mem' c := fun x => by
    rw [valAt_algebraMap]
    exact ⟨allowed_algebraMap c, fun _ => scalarPart_algebraMap c⟩

variable (G) in
def scalarAmbient : Subalgebra ℂ (Matrix κ κ C(Y → I, ℂ)) where
  carrier := {F | ∀ x i i', F i i' x ≠ 0 → (1 : G) ∈ matchSet z τ θ x i i'}
  mul_mem' {F F'} hF hF' := fun x i i' h => by
    have h' : ∑ k, F i k x * F' k i' x ≠ 0 := by
      simpa only [Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.mul_apply] using h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    simpa using mul_mem_matchSet (hF x i k (left_ne_zero_of_mul hk))
      (hF' x k i' (right_ne_zero_of_mul hk))
  add_mem' {F F'} hF hF' := fun x i i' h => by
    by_contra h1
    apply h
    have h₁ : F i i' x = 0 := by
      by_contra h2
      exact h1 (hF x i i' h2)
    have h₂ : F' i i' x = 0 := by
      by_contra h2
      exact h1 (hF' x i i' h2)
    change F i i' x + F' i i' x = 0
    rw [h₁, h₂, add_zero]
  algebraMap_mem' c := fun x i i' h => by
    by_cases hi : i = i'
    · subst hi
      exact one_mem_matchSet_self z τ θ x i
    · exfalso
      apply h
      rw [Matrix.algebraMap_matrix_apply, ite_eq_right hi]
      rfl

end Ambient

section Maps

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {Y κ : Type} [Fintype Y] [Fintype κ] [DecidableEq κ]
  {n : ℕ} (z : κ → EFin X) (τ : Fin n → Y) (θ : ℝ)

local notation "𝔏" => LocallyCompact.HaarCrossedProduct α μ
local notation "𝔅" => Analytic.BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

theorem continuous_unitizationSnd {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L] :
    Continuous fun a : Analytic.BanachUnitization ℂ L => (ofLp a).snd :=
  continuous_snd.comp ((homeomorphProd 1 ℂ L).continuous.comp
    (uniformEquiv_unitization_addEquiv_prod ℂ L).continuous)

def postScalar : C(Y → I, 𝔅) →ₐ[ℂ] C(Y → I, ℂ) :=
  AlgHom.compLeftContinuous ℂ (Analytic.scalarQuotient ℂ).toAlgHom
    (Analytic.scalarQuotient ℂ).continuous

def postSection : C(Y → I, ℂ) →ₐ[ℂ] C(Y → I, 𝔅) :=
  AlgHom.compLeftContinuous ℂ (Analytic.scalarSection ℂ).toAlgHom
    (Analytic.scalarSection ℂ).continuous

omit [Fintype Y] in
theorem continuous_postScalar : Continuous (postScalar α μ (Y := Y)) :=
  ContinuousMap.continuous_postcomp ⟨_, (Analytic.scalarQuotient ℂ).continuous⟩

omit [Fintype Y] in
theorem continuous_postSection : Continuous (postSection α μ (Y := Y)) :=
  ContinuousMap.continuous_postcomp ⟨_, (Analytic.scalarSection ℂ).continuous⟩

def ambientQuotient : ambient α μ z τ θ →A[ℂ] scalarAmbient G z τ θ where
  toAlgHom := ((postScalar α μ).mapMatrix.comp (ambient α μ z τ θ).val).codRestrict _
    fun F x i i' h => ((F.property x).1 i i').1 h
  cont := by
    apply continuous_induced_rng.2
    exact (continuous_subtype_val.matrix_map (continuous_postScalar α μ))

def ambientSection : scalarAmbient G z τ θ →A[ℂ] ambient α μ z τ θ where
  toAlgHom := ((postSection α μ).mapMatrix.comp (scalarAmbient G z τ θ).val).codRestrict _
    fun F x => ⟨fun i i' => ⟨fun h => F.property x i i' h, LocallyCompact.HaarCrossedProduct.supported_zero _⟩,
      fun _ => Matrix.ext fun _ _ => rfl⟩
  cont := by
    apply continuous_induced_rng.2
    exact (continuous_subtype_val.matrix_map (continuous_postSection α μ))

omit [Fintype Y] in
theorem ambientQuotient_section :
    (ambientQuotient α μ z τ θ).comp (ambientSection α μ z τ θ) = ContinuousAlgHom.id ℂ _ := by
  ext F i i' x
  rfl

def scalarUnit : ℂ →A[ℂ] scalarAmbient G z τ θ where
  toAlgHom := Algebra.ofId ℂ _
  cont := continuous_algebraMap ℂ _

end Maps

section Ideal

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {Y κ : Type} [Fintype Y] [Fintype κ] [DecidableEq κ]
  {n : ℕ} (z : κ → EFin X) (τ : Fin n → Y) (θ : ℝ)

local notation "𝔏" => LocallyCompact.HaarCrossedProduct α μ
local notation "𝔅" => Analytic.BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

def includeMap : C(𝔏, 𝔅) :=
  ⟨Analytic.includeIdeal ℂ,
    (AddMonoidHomClass.isometry_of_norm (Analytic.includeIdeal ℂ («I» := 𝔏))
      (Analytic.includeIdeal_norm ℂ)).continuous⟩

def sndMap : C(𝔅, 𝔏) := ⟨fun a => (ofLp a).snd, continuous_unitizationSnd⟩

def includeIdealAmbient : SupportIdeal α μ z τ θ →ₙₐ[ℂ] ambient α μ z τ θ where
  toFun M := ⟨M.val.map ((includeMap α μ).comp ·), fun x =>
    ⟨fun i i' => ⟨fun h => absurd rfl h, M.property.2 x i i'⟩, fun hx => by
      refine Matrix.ext fun i i' => ?_
      have h0 : evalAt x M.val i i' = 0 := by rw [M.property.1 x hx]; rfl
      change Analytic.scalarSection ℂ (Analytic.scalarQuotient ℂ (Analytic.includeIdeal ℂ
        (evalAt x M.val i i'))) =
        Analytic.includeIdeal ℂ (evalAt x M.val i i')
      rw [h0, map_zero, map_zero, map_zero]⟩⟩
  map_smul' c M := Subtype.ext (Matrix.ext fun i i' => ContinuousMap.ext fun y =>
    map_smul (Analytic.includeIdeal ℂ) c _)
  map_zero' := Subtype.ext (Matrix.ext fun i i' => ContinuousMap.ext fun y =>
    map_zero (Analytic.includeIdeal ℂ))
  map_add' M N := Subtype.ext (Matrix.ext fun i i' => ContinuousMap.ext fun y =>
    map_add (Analytic.includeIdeal ℂ) _ _)
  map_mul' M N := Subtype.ext (Matrix.ext fun i i' => ContinuousMap.ext fun y => by
    change Analytic.includeIdeal ℂ ((∑ k, M.val i k *
      N.val k i') y) = (∑ k, (includeMap α μ).comp
        (M.val i k) * (includeMap α μ).comp
        (N.val k i')) y
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply,
      ContinuousMap.comp_apply, _root_.map_sum, map_mul]
    rfl)

omit [Fintype Y] in
theorem continuous_includeIdealAmbient : Continuous (includeIdealAmbient α μ z τ θ) := by
  apply continuous_induced_rng.2
  exact (show Continuous (fun M : SupportIdeal α μ z τ θ => M.val) from
    (continuous_subtype_val (p := fun M => M ∈ supportIdeal α μ z τ θ))).matrix_map
      (ContinuousMap.continuous_postcomp (includeMap α μ))

def idealAmbient : Analytic.BanachUnitization ℂ (SupportIdeal α μ z τ θ) →A[ℂ]
    ambient α μ z τ θ where
  toAlgHom := (Unitization.lift (includeIdealAmbient α μ z τ θ)).comp
    (unitizationAlgEquiv ℂ).toAlgHom
  cont := by
    change Continuous fun a : Analytic.BanachUnitization ℂ (SupportIdeal α μ z τ θ) =>
      algebraMap ℂ (ambient α μ z τ θ) (Analytic.scalarQuotient ℂ a) +
        includeIdealAmbient α μ z τ θ (ofLp a).snd
    exact ((continuous_algebraMap ℂ _).comp (Analytic.scalarQuotient ℂ).continuous).add
      ((continuous_includeIdealAmbient α μ z τ θ).comp continuous_unitizationSnd)

def idealPart (F : ambient α μ z τ θ) : SupportIdeal α μ z τ θ :=
  ⟨(F : Matrix κ κ C(Y → I, 𝔅)).map ((sndMap α μ).comp ·), fun x hx => by
      refine Matrix.ext fun i i' => ?_
      have h := congrArg (fun M => (ofLp (M i i')).snd) ((F.property x).2 hx)
      exact h.symm, fun x i i' => ((F.property x).1 i i').2⟩

omit [Fintype Y] in
theorem continuous_idealPart : Continuous (idealPart α μ z τ θ) := by
  apply continuous_induced_rng.2
  exact (continuous_subtype_val.matrix_map (ContinuousMap.continuous_postcomp (sndMap α μ)))

omit [Fintype Y] in
theorem idealPart_idealAmbient (a : Analytic.BanachUnitization ℂ (SupportIdeal α μ z τ θ)) :
    idealPart α μ z τ θ (idealAmbient α μ z τ θ a) = (ofLp a).snd := by
  apply Subtype.ext
  refine Matrix.ext fun i i' => ContinuousMap.ext fun y => ?_
  change (ofLp (((algebraMap ℂ (Matrix κ κ C(Y → I, 𝔅)) (ofLp a).fst) i i' y) +
    Analytic.includeIdeal ℂ ((ofLp a).snd.val i i' y))).snd = _
  rw [Matrix.algebraMap_matrix_apply]
  split_ifs
  · exact zero_add _
  · exact zero_add _

def idealRetract (i₀ : κ) (F : ambient α μ z τ θ) :
    Analytic.BanachUnitization ℂ (SupportIdeal α μ z τ θ) :=
  Analytic.scalarSection ℂ (ofLp ((F : Matrix κ κ C(Y → I, 𝔅)) i₀ i₀ (fun _ => 0))).fst +
    Analytic.includeIdeal ℂ (idealPart α μ z τ θ F)

omit [Fintype Y] in
theorem continuous_idealRetract (i₀ : κ) : Continuous (idealRetract α μ z τ θ i₀) :=
  by
    have h0 : Continuous (fun F : ambient α μ z τ θ =>
        (F : Matrix κ κ C(Y → I, 𝔅)) i₀ i₀ (fun _ => 0)) :=
      (continuous_eval_const (fun _ : Y => (0 : I))).comp
        (continuous_subtype_val.matrix_elem i₀ i₀)
    have h1 := (Analytic.scalarQuotient ℂ («I» := 𝔏)).continuous.comp h0
    have h2 := (Analytic.scalarSection ℂ («I» := SupportIdeal α μ z τ θ)).continuous.comp h1
    have h3 := AddMonoidHomClass.isometry_of_norm
      (Analytic.includeIdeal ℂ («I» := SupportIdeal α μ z τ θ)) (Analytic.includeIdeal_norm ℂ)
    exact h2.add (h3.continuous.comp (continuous_idealPart α μ z τ θ))

omit [Fintype Y] in
theorem idealRetract_leftInverse (i₀ : κ) :
    Function.LeftInverse (idealRetract α μ z τ θ i₀) (idealAmbient α μ z τ θ) := by
  intro a
  apply ofLp_injective 1
  refine Unitization.ext ?_ ?_
  · change (ofLp (((algebraMap ℂ (Matrix κ κ C(Y → I, 𝔅)) (ofLp a).fst) i₀ i₀ (fun _ => 0)) +
      Analytic.includeIdeal ℂ ((ofLp a).snd.val i₀ i₀ (fun _ => 0)))).fst
      + 0 = (ofLp a).fst
    rw [Matrix.algebraMap_matrix_apply, ite_eq_left rfl]
    change (ofLp a).fst + 0 + 0 = (ofLp a).fst
    rw [add_zero, add_zero]
  · change 0 + idealPart α μ z τ θ (idealAmbient α μ z τ θ a) = (ofLp a).snd
    rw [idealPart_idealAmbient, zero_add]

omit [Fintype Y] in
theorem isEmbedding_idealAmbient (i₀ : κ) : Topology.IsEmbedding (idealAmbient α μ z τ θ) :=
  (idealRetract_leftInverse α μ z τ θ i₀).isEmbedding (continuous_idealRetract α μ z τ θ i₀)
    (idealAmbient α μ z τ θ).continuous

omit [Fintype Y] in
theorem idealAmbient_square :
    (ambientQuotient α μ z τ θ).comp (idealAmbient α μ z τ θ) =
      (scalarUnit z τ θ).comp (Analytic.scalarQuotient ℂ) := by
  ext a i i' y
  change Analytic.scalarQuotient ℂ (((algebraMap ℂ (Matrix κ κ C(Y → I, 𝔅)) (ofLp a).fst) i i' y) +
    Analytic.includeIdeal ℂ ((ofLp a).snd.val i i' y)) =
    (algebraMap ℂ (Matrix κ κ C(Y → I, ℂ)) (ofLp a).fst) i i' y
  rw [map_add, Analytic.scalarQuotient_includeIdeal, add_zero, Matrix.algebraMap_matrix_apply,
    Matrix.algebraMap_matrix_apply]
  split_ifs
  · rfl
  · rfl

omit [Fintype Y] in
theorem idealAmbient_liftZero (F : ambient α μ z τ θ) (hF : ambientQuotient α μ z τ θ F = 0) :
    ∃ a, Analytic.scalarQuotient ℂ a = 0 ∧ idealAmbient α μ z τ θ a = F := by
  refine ⟨Analytic.includeIdeal ℂ (idealPart α μ z τ θ F), rfl, ?_⟩
  apply Subtype.ext
  refine Matrix.ext fun i i' => ContinuousMap.ext fun y => ?_
  have h0 : (ofLp ((F : Matrix κ κ C(Y → I, 𝔅)) i i' y)).fst = 0 := by
    have := congrArg (fun G : scalarAmbient G z τ θ =>
      (G : Matrix κ κ C(Y → I, ℂ)) i i' y) hF
    exact this
  change (algebraMap ℂ (Matrix κ κ C(Y → I, 𝔅)) 0) i i' y +
    Analytic.includeIdeal ℂ (ofLp ((F : Matrix κ κ C(Y → I, 𝔅)) i i' y)).snd =
    (F : Matrix κ κ C(Y → I, 𝔅)) i i' y
  rw [map_zero, Matrix.zero_apply, ContinuousMap.zero_apply, zero_add]
  apply ofLp_injective 1
  exact Unitization.ext h0.symm rfl

end Ideal

end Bost.Graph
