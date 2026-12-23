module

public import Bost.Graph.Gaps
public import Bost.LocallyCompact.HaarTransportSupport
public import Bost.Analytic.Unitization
public import Bost.CoefficientAssembly.PairBott

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure WithLp

namespace Bost.Graph

section Labels

variable {G X : Type*} [Group G] [MulAction G X]

def uniformOn (s : Finset X) (hs : s.Nonempty) : EFin X :=
  ⟨fun x => if x ∈ s then (s.card : ℝ)⁻¹ else 0, by
    refine ⟨fun x => by positivity, ?_, ?_⟩
    · exact (s.finite_toSet.subset fun x hx => by
        by_contra h
        exact hx (ite_eq_right h))
    · rw [finsum_eq_sum_of_support_subset (s := s) _ (fun x hx => by
        by_contra h
        exact hx (ite_eq_right h))]
      rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, Finset.sum_const, nsmul_eq_mul]
      have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
      field_simp⟩

theorem uniformOn_apply (s : Finset X) (hs : s.Nonempty) (x : X) :
    (uniformOn s hs).val x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := rfl

def top (z : EFin X) (j : ℕ) : EFin X :=
  if h : 0 < gap z j ∧ (heavySet z j).Nonempty then uniformOn _ h.2 else z

theorem translate_uniformOn (g : G) (s : Finset X) (hs : s.Nonempty) :
    translate g (uniformOn s hs) =
      uniformOn (s.map (MulAction.toPerm g).toEmbedding) (hs.map) := by
  apply Subtype.ext
  funext x
  rw [translate_apply, uniformOn_apply, uniformOn_apply, Finset.card_map]
  congr 1
  apply propext
  rw [Finset.mem_map_equiv]
  rfl

theorem uniformOn_congr {s t : Finset X} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    uniformOn s hs = uniformOn t ht := by
  subst h
  rfl

theorem top_translate (g : G) (z : EFin X) (j : ℕ) :
    top (translate g z) j = translate g (top z j) := by
  unfold top
  have hg := gap_translate g z j
  have hh := heavySet_translate g z j
  by_cases h : 0 < gap z j ∧ (heavySet z j).Nonempty
  · have h' : 0 < gap (translate g z) j ∧ (heavySet (translate g z) j).Nonempty := by
      rw [hg, hh]
      exact ⟨h.1, h.2.map⟩
    rw [dite_eq_left h', dite_eq_left h, translate_uniformOn]
    exact uniformOn_congr hh _ _
  · have h' : ¬ (0 < gap (translate g z) j ∧ (heavySet (translate g z) j).Nonempty) := by
      rw [hg, hh]
      exact fun h' => h ⟨h'.1, Finset.map_nonempty.mp h'.2⟩
    rw [dite_eq_right h', dite_eq_right h]

end Labels

section Parameters

variable {Q : Type*} {n : ℕ}

def active (τ : Fin n → Q) (θ : ℝ) (x : Q → I) : Finset (Fin n) :=
  Finset.univ.filter fun k => θ ≤ (x (τ k) : ℝ)

def ZeroRegion (τ : Fin n → Q) (θ : ℝ) : Set (Q → I) :=
  {x | ∀ k, (x (τ k) : ℝ) ≤ θ}

def Outside (τ : Fin n → Q) (θ : ℝ) : Set (Q → I) :=
  Cube.boundary Q ∪ ZeroRegion τ θ

variable {G X ι : Type*} [Group G] [MulAction G X]

def matchSet (z : ι → EFin X) (τ : Fin n → Q) (θ : ℝ) (x : Q → I) (i i' : ι) : Set G :=
  {g | ∀ k ∈ active τ θ x, top (z i) (k + 1) = translate g (top (z i') (k + 1))}

theorem one_mem_matchSet_self (z : ι → EFin X) (τ : Fin n → Q) (θ : ℝ) (x : Q → I) (i : ι) :
    (1 : G) ∈ matchSet z τ θ x i i := fun _ _ => (translate_one _).symm

theorem mul_mem_matchSet {z : ι → EFin X} {τ : Fin n → Q} {θ : ℝ} {x : Q → I} {i k i' : ι}
    {g h : G} (hg : g ∈ matchSet z τ θ x i k) (hh : h ∈ matchSet z τ θ x k i') :
    g * h ∈ matchSet z τ θ x i i' := fun m hm => by
  rw [hg m hm, hh m hm, translate_mul]

end Parameters

section Algebras

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {Q ι : Type*} [Fintype ι] {n : ℕ}

local notation "L" => LocallyCompact.HaarCrossedProduct α μ
local notation "B" => Analytic.BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

open LocallyCompact.HaarCrossedProduct in
def AllowedIdeal (z : ι → EFin X) (τ : Fin n → Q) (θ : ℝ) (x : Q → I) (M : Matrix ι ι L) : Prop :=
  ∀ i i', Supported (matchSet z τ θ x i i') (M i i')

open LocallyCompact.HaarCrossedProduct in
def Allowed (z : ι → EFin X) (τ : Fin n → Q) (θ : ℝ) (x : Q → I) (M : Matrix ι ι B) : Prop :=
  ∀ i i', ((ofLp (M i i')).fst ≠ 0 → (1 : G) ∈ matchSet z τ θ x i i') ∧
    Supported (matchSet z τ θ x i i') (ofLp (M i i')).snd

variable {α μ}

open LocallyCompact.HaarCrossedProduct in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℝ ℂ A] in
theorem allowedIdeal_mul [DecidableEq ι] {z : ι → EFin X} {τ : Fin n → Q} {θ : ℝ} {x : Q → I}
    {M N : Matrix ι ι L} (hM : AllowedIdeal α μ z τ θ x M) (hN : AllowedIdeal α μ z τ θ x N) :
    AllowedIdeal α μ z τ θ x (M * N) := by
  intro i i'
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (Supported (matchSet z τ θ x i i')) (fun _ _ => supported_add)
    (supported_zero _) fun k _ => ?_
  exact supported_mul (hM i k) (hN k i') fun _ hg _ hh => mul_mem_matchSet hg hh

open LocallyCompact.HaarCrossedProduct in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι] [IsScalarTower ℝ ℂ A] in
theorem allowedIdeal_add {z : ι → EFin X} {τ : Fin n → Q} {θ : ℝ} {x : Q → I}
    {M N : Matrix ι ι L} (hM : AllowedIdeal α μ z τ θ x M) (hN : AllowedIdeal α μ z τ θ x N) :
    AllowedIdeal α μ z τ θ x (M + N) := fun i i' => supported_add (hM i i') (hN i i')

open LocallyCompact.HaarCrossedProduct in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι] [IsScalarTower ℝ ℂ A] in
theorem allowedIdeal_zero (z : ι → EFin X) (τ : Fin n → Q) (θ : ℝ) (x : Q → I) :
    AllowedIdeal α μ z τ θ x 0 := fun _ _ => supported_zero _

open LocallyCompact.HaarCrossedProduct in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι] [IsScalarTower ℝ ℂ A] in
theorem allowedIdeal_smul {z : ι → EFin X} {τ : Fin n → Q} {θ : ℝ} {x : Q → I}
    (c : ℂ) {M : Matrix ι ι L} (hM : AllowedIdeal α μ z τ θ x M) :
    AllowedIdeal α μ z τ θ x (c • M) := fun i i' => supported_smul c (hM i i')



def evalAt (x : Q → I) (M : Matrix ι ι C(Q → I, L)) : Matrix ι ι L := M.map fun f => f x

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℝ ℂ A] in
theorem evalAt_mul (x : Q → I) (M N : Matrix ι ι C(Q → I, L)) :
    evalAt x (M * N) = evalAt x M * evalAt x N := by
  refine Matrix.ext fun i i' => ?_
  simp only [evalAt, Matrix.map_apply, Matrix.mul_apply, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.mul_apply]

variable (α μ) in
def supportIdeal [DecidableEq ι] (z : ι → EFin X) (τ : Fin n → Q) (θ : ℝ) :
    NonUnitalSubalgebra ℂ (Matrix ι ι C(Q → I, L)) where
  carrier := {M | (∀ x ∈ Outside τ θ, evalAt x M = 0) ∧ ∀ x, AllowedIdeal α μ z τ θ x (evalAt x M)}
  add_mem' {M N} hM hN := by
    have he : ∀ x, evalAt x (M + N) = evalAt x M + evalAt x N := fun x => by
      exact Matrix.ext fun i i' => rfl
    exact ⟨fun x hx => by rw [he, hM.1 x hx, hN.1 x hx, add_zero],
      fun x => by rw [he]; exact allowedIdeal_add (hM.2 x) (hN.2 x)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun x => allowedIdeal_zero z τ θ x⟩
  mul_mem' {M N} hM hN := ⟨fun x hx => by rw [evalAt_mul, hM.1 x hx, zero_mul],
    fun x => by rw [evalAt_mul]; exact allowedIdeal_mul (hM.2 x) (hN.2 x)⟩
  smul_mem' c M hM := by
    have he : ∀ x, evalAt x (c • M) = c • evalAt x M := fun x => by
      exact Matrix.ext fun i i' => rfl
    exact ⟨fun x hx => by rw [he, hM.1 x hx, smul_zero],
      fun x => by rw [he]; exact allowedIdeal_smul c (hM.2 x)⟩

end Algebras

section Closed

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]

theorem isOpen_translate_eq (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    (m m' : EFin X) : IsOpen {g : G | translate g m' = m} := by
  rw [isOpen_iff_forall_mem_open]
  intro g₀ hg₀
  let U : Set G := ⋂ y ∈ m'.property.2.1.toFinset, (MulAction.stabilizer G y : Set G)
  have hU : IsOpen U := isOpen_biInter_finset fun y _ => hX y
  have hfix : ∀ u ∈ U, translate u m' = m' := by
    intro u hu
    apply Subtype.ext
    funext x
    rw [translate_apply]
    have hmem : ∀ y, m'.val y ≠ 0 → u • y = y := fun y hy =>
      Set.mem_iInter₂.mp hu y (by simpa using hy)
    by_cases hx : m'.val x = 0
    · by_contra hne
      have hy : m'.val (u⁻¹ • x) ≠ 0 := fun h => hne (h.trans hx.symm)
      have := hmem _ hy
      rw [smul_inv_smul] at this
      exact hy (by rw [← this]; exact hx)
    · have := hmem x hx
      rw [inv_smul_eq_iff.mpr this.symm]
  refine ⟨(fun u => g₀ * u) '' U, ?_, isOpenMap_mul_left g₀ U hU, ⟨1, ?_, mul_one g₀⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    change translate (g₀ * u) m' = m
    rw [translate_mul, hfix u hu]
    exact hg₀
  · exact Set.mem_iInter₂.mpr fun y _ => (MulAction.stabilizer G y).one_mem

end Closed

section Instances

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {Q ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

def SupportIdeal (z : ι → EFin X) (τ : Fin n → Q) (θ : ℝ) : Type _ := supportIdeal α μ z τ θ

variable (z : ι → EFin X) (τ : Fin n → Q) (θ : ℝ)

instance : NonUnitalNormedRing (SupportIdeal α μ z τ θ) := NonUnitalSubalgebra.nonUnitalNormedRing _
instance : NormedSpace ℂ (SupportIdeal α μ z τ θ) :=
  inferInstanceAs (NormedSpace ℂ (supportIdeal α μ z τ θ))
instance : IsScalarTower ℂ (SupportIdeal α μ z τ θ) (SupportIdeal α μ z τ θ) :=
  inferInstanceAs (IsScalarTower ℂ (supportIdeal α μ z τ θ) (supportIdeal α μ z τ θ))
instance : SMulCommClass ℂ (SupportIdeal α μ z τ θ) (SupportIdeal α μ z τ θ) :=
  inferInstanceAs (SMulCommClass ℂ (supportIdeal α μ z τ θ) (supportIdeal α μ z τ θ))

end Instances

section Stabilizers

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))

def measureStabilizer (m : EFin X) : OpenSubgroup G where
  carrier := {g | translate g m = m}
  mul_mem' {g h} hg hh := by
    change translate (g * h) m = m
    rw [translate_mul]
    rw [show translate h m = m from hh, show translate g m = m from hg]
  one_mem' := translate_one m
  inv_mem' {g} hg := by
    change translate g⁻¹ m = m
    have hg' : translate g m = m := hg
    conv_lhs => rw [← hg']
    rw [← translate_mul, inv_mul_cancel, translate_one]
  isOpen' := isOpen_translate_eq hX m m

def labelStabilizer (S : Finset (EFin X)) : OpenSubgroup G :=
  S.inf (measureStabilizer hX)

end Stabilizers

section Scalar

variable {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L] [IsScalarTower ℂ L L]
  [SMulCommClass ℂ L L] {κ : Type} [Fintype κ]

def scalarHom : Analytic.BanachUnitization ℂ L →+* Analytic.BanachUnitization ℂ L :=
  ((Analytic.scalarSection ℂ : ℂ →A[ℂ] Analytic.BanachUnitization ℂ L).comp
    (Analytic.scalarQuotient ℂ)).toRingHom

def scalarPart (M : Matrix κ κ (Analytic.BanachUnitization ℂ L)) : Matrix κ κ (Analytic.BanachUnitization ℂ L) := M.map scalarHom

theorem scalarPart_mul (M N : Matrix κ κ (Analytic.BanachUnitization ℂ L)) : scalarPart (M * N) = scalarPart M * scalarPart N :=
  Matrix.map_mul

theorem scalarPart_idem {M : Matrix κ κ (Analytic.BanachUnitization ℂ L)} (hM : M * M = M) : scalarPart M * scalarPart M = scalarPart M := by
  rw [← scalarPart_mul, hM]

omit [Fintype κ] in
theorem continuous_scalarPart : Continuous (fun M : Matrix κ κ (Analytic.BanachUnitization ℂ L) => scalarPart M) :=
  continuous_pi fun i => continuous_pi fun j =>
    ((Analytic.scalarSection ℂ : ℂ →A[ℂ] Analytic.BanachUnitization ℂ L).continuous.comp
      (Analytic.scalarQuotient ℂ).continuous).comp
      (continuous_apply_apply i j)

def scalarFamily {Y : Type*} [TopologicalSpace Y] (P : C(Y, TopK.Idempotent (Analytic.BanachUnitization ℂ L) κ)) :
    C(Y, TopK.Idempotent (Analytic.BanachUnitization ℂ L) κ) :=
  ⟨fun x => ⟨scalarPart (P x).val, scalarPart_idem (P x).property⟩,
    (continuous_scalarPart.comp P.continuous.subtype_val).subtype_mk _⟩

end Scalar

end Bost.Graph
