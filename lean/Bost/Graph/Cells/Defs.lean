module

public import Bost.Graph.Support
public import Bost.Analytic.RelativeK
public import Bost.Statement.Subgroup

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval
open MeasureTheory MeasureTheory.Measure

namespace Bost.Graph.Cells

universe u v w

section Allowed

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {ι : Type*} [Fintype ι] {n : ℕ}

def matchSetOn (z : ι → EFin X) (T : Finset (Fin n)) (i i' : ι) : Set G :=
  {g | ∀ k ∈ T, top (z i) (k + 1) = translate g (top (z i') (k + 1))}

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype ι] in
theorem mul_mem_matchSetOn {z : ι → EFin X} {T : Finset (Fin n)} {i k i' : ι} {g h : G}
    (hg : g ∈ matchSetOn z T i k) (hh : h ∈ matchSetOn z T k i') :
    g * h ∈ matchSetOn z T i i' := fun m hm => by
  rw [hg m hm, hh m hm, translate_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype ι] in
theorem matchSetOn_anti (z : ι → EFin X) {T T' : Finset (Fin n)} (h : T ⊆ T') (i i' : ι) :
    matchSetOn (G := G) z T' i i' ⊆ matchSetOn z T i i' := fun _ hg k hk => hg k (h hk)

open LocallyCompact.HaarCrossedProduct in
def allowedAlgebra [DecidableEq ι] (z : ι → EFin X) (T : Finset (Fin n)) :
    NonUnitalSubalgebra ℂ (Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ)) where
  carrier := {M | ∀ i i', Supported (matchSetOn z T i i') (M i i')}
  zero_mem' := fun _ _ => supported_zero _
  add_mem' hM hN i i' := supported_add (hM i i') (hN i i')
  smul_mem' c _ hM i i' := supported_smul c (hM i i')
  mul_mem' {M N} hM hN i i' := by
    rw [Matrix.mul_apply]
    exact Finset.sum_induction _ (Supported (matchSetOn z T i i')) (fun _ _ => supported_add)
      (supported_zero _) fun k _ =>
        supported_mul (hM i k) (hN k i') fun _ hg _ hh => mul_mem_matchSetOn hg hh

open LocallyCompact.HaarCrossedProduct in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℝ ℂ A] in
theorem mem_allowedAlgebra [DecidableEq ι] {z : ι → EFin X} {T : Finset (Fin n)}
    {M : Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ)} :
    M ∈ allowedAlgebra α μ z T ↔ ∀ i i', Supported (matchSetOn z T i i') (M i i') := Iff.rfl

open LocallyCompact.HaarCrossedProduct in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℝ ℂ A] in
theorem allowedAlgebra_anti [DecidableEq ι] (z : ι → EFin X) {T T' : Finset (Fin n)} (h : T ⊆ T') :
    allowedAlgebra α μ z T' ≤ allowedAlgebra α μ z T := fun M hM i i' => by
  filter_upwards [hM i i'] with g hg hn
  exact hg fun hm => hn (matchSetOn_anti z h i i' hm)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype ι] in
theorem isOpen_matchSetOn
    (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) (z : ι → EFin X)
    (T : Finset (Fin n)) (i i' : ι) : IsOpen (matchSetOn (G := G) z T i i') := by
  have : matchSetOn (G := G) z T i i' =
      ⋂ k ∈ T, {g : G | translate g (top (z i') (k + 1)) = top (z i) (k + 1)} := by
    ext g
    simp only [matchSetOn, Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall₂_congr fun _ _ => eq_comm
  rw [this]
  exact isOpen_biInter_finset fun k _ => isOpen_translate_eq hX _ _

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℝ ℂ A] in
theorem isClosed_allowedAlgebra [DecidableEq ι]
    (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) (z : ι → EFin X)
    (T : Finset (Fin n)) :
    IsClosed (allowedAlgebra α μ z T : Set (Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ))) := by
  have h : (allowedAlgebra α μ z T : Set (Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ))) =
      ⋂ i, ⋂ i', (fun M : Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ) => M i i') ⁻¹'
        {a | LocallyCompact.HaarCrossedProduct.Supported (matchSetOn z T i i') a} := by
    ext M
    simp only [SetLike.mem_coe, mem_allowedAlgebra, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun i' =>
    (LocallyCompact.HaarCrossedProduct.isClosed_supported
      (isOpen_matchSetOn hX z T i i').measurableSet).preimage (continuous_apply_apply i i')

end Allowed

def MatrixStable : Prop :=
  ∀ {B : Type v} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
    [SMulCommClass ℂ B B] [CompleteSpace B] {κ : Type} [Fintype κ] [DecidableEq κ],
    (∀ j : ℤ, Subsingleton (Analytic.NonUnitalK ℂ («I» := B) j)) →
    ∀ j : ℤ, Subsingleton (Analytic.NonUnitalK ℂ («I» := Matrix κ κ B) j)

def BlocksVanishing : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {X : Type u} [MulAction G X]
    (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    {A : Type w} [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous],
    (∀ S : Finset (EFin X), S.Nonempty → ∀ j : ℤ, Subsingleton (Analytic.NonUnitalK ℂ
      («I» := LocallyCompact.HaarCrossedProduct (Statement.subgroupAction α (labelStabilizer hX S))
        (Statement.subgroupMeasure μ (labelStabilizer hX S))) j)) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (z : ι → EFin X) (T : Finset (Fin n)),
      T.Nonempty → ∀ j : ℤ, Subsingleton (Analytic.NonUnitalK ℂ («I» := allowedAlgebra α μ z T) j)

end Bost.Graph.Cells
