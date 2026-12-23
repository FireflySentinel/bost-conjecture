module

public import Bost.Graph.Cells.Defs
public import Bost.LocallyCompact.HaarTransportFrames
public import Bost.LocallyCompact.HaarSubgroupAlgebra
public import Bost.Analytic.NonUnitalComparison

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure

namespace Bost.Graph.Cells.Blocks

section Match

variable {G X : Type*} [Group G] [MulAction G X] {ι : Type*} {n : ℕ}

theorem one_mem_matchSetOn (z : ι → EFin X) (T : Finset (Fin n)) (i : ι) :
    (1 : G) ∈ matchSetOn z T i i := fun _ _ => (translate_one _).symm

theorem inv_mem_matchSetOn {z : ι → EFin X} {T : Finset (Fin n)} {i i' : ι} {g : G}
    (hg : g ∈ matchSetOn z T i i') : g⁻¹ ∈ matchSetOn z T i' i := fun k hk => by
  rw [hg k hk, ← translate_mul, inv_mul_cancel, translate_one]

end Match

section Stabilizer

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))

theorem mem_labelStabilizer {S : Finset (EFin X)} {g : G} :
    g ∈ labelStabilizer hX S ↔ ∀ m ∈ S, translate g m = m := by
  constructor
  · intro hg m hm
    exact (Finset.inf_le (f := measureStabilizer hX) hm) hg
  · intro h
    exact Finset.inf_induction (p := fun H : OpenSubgroup G => g ∈ H) (OpenSubgroup.mem_top g)
      (fun H₁ h₁ H₂ h₂ => OpenSubgroup.mem_inf.mpr ⟨h₁, h₂⟩) (fun m hm => h m hm)

theorem coe_labelStabilizer {κ : Type*} {n : ℕ} (w : κ → EFin X) (T : Finset (Fin n)) (r : κ) :
    (labelStabilizer hX (T.image fun k : Fin n => top (w r) (k + 1)) : Set G) = matchSetOn w T r r := by
  ext g
  rw [SetLike.mem_coe, mem_labelStabilizer]
  constructor
  · intro h k hk
    exact (h _ (Finset.mem_image_of_mem _ hk)).symm
  · intro h m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    exact (h k hk).symm

end Stabilizer

section Orbit

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [μ.IsHaarMeasure]
  {X : Type*} [MulAction G X]

open LocallyCompact LocallyCompact.HaarCrossedProduct

abbrev Sub (H : OpenSubgroup G) : Type _ :=
  HaarCrossedProduct (Statement.subgroupAction α H) (Statement.subgroupMeasure μ H)

def extendHom (H : OpenSubgroup G) : Sub α μ H →ₙₐ[ℂ] HaarCrossedProduct α μ :=
  openSubgroupEmbedding H α

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [T2Space G] [IsScalarTower ℝ ℂ A] in
theorem norm_extendHom (H : OpenSubgroup G) (a : Sub α μ H) : ‖extendHom α μ H a‖ = ‖a‖ :=
  openSubgroupEmbedding_norm H α a

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [T2Space G] [IsScalarTower ℝ ℂ A] in
theorem supported_extendHom (H : OpenSubgroup G) (a : Sub α μ H) :
    Supported (H : Set G) (extendHom α μ H a) :=
  (mem_range_openSubgroupEmbedding_iff H α (extendHom α μ H a)).mp ⟨a, rfl⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [T2Space G] [IsScalarTower ℝ ℂ A] in
theorem exists_extendHom (H : OpenSubgroup G) {a : HaarCrossedProduct α μ}
    (ha : Supported (H : Set G) a) : ∃ b : Sub α μ H, extendHom α μ H b = a :=
  (mem_range_openSubgroupEmbedding_iff H α a).mpr ha

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] [α.StronglyContinuous] [μ.IsHaarMeasure] in
theorem supported_mono {s t : Set G} {a : HaarCrossedProduct α μ} (ha : Supported s a)
    (h : s ⊆ t) : Supported t a :=
  ha.mono fun _ hg hgt => hg fun hgs => hgt (h hgs)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → G)

def frameMatrix (H : OpenSubgroup G) (N : Matrix κ κ (Sub α μ H)) :
    Matrix κ κ (HaarCrossedProduct α μ) :=
  matrixChangeFrame α μ s (N.map (extendHom α μ H))

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype κ] [DecidableEq κ] in
theorem frameMatrix_apply (H : OpenSubgroup G) (N : Matrix κ κ (Sub α μ H)) (i i' : κ) :
    frameMatrix α μ s H N i i' = changeFrame α μ (s i) (s i') (extendHom α μ H (N i i')) := rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [DecidableEq κ] in
theorem frameMatrix_mul (H : OpenSubgroup G) (N N' : Matrix κ κ (Sub α μ H)) :
    frameMatrix α μ s H (N * N') = frameMatrix α μ s H N * frameMatrix α μ s H N' := by
  rw [frameMatrix, frameMatrix, frameMatrix, ← matrixChangeFrame_mul]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, _root_.map_sum, map_mul]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype κ] [DecidableEq κ] in
theorem frameMatrix_add (H : OpenSubgroup G) (N N' : Matrix κ κ (Sub α μ H)) :
    frameMatrix α μ s H (N + N') = frameMatrix α μ s H N + frameMatrix α μ s H N' := by
  refine Matrix.ext fun i j => ?_
  simp only [frameMatrix_apply, Matrix.add_apply, map_add, changeFrame_add]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype κ] [DecidableEq κ] in
theorem frameMatrix_smul (H : OpenSubgroup G) (c : ℂ) (N : Matrix κ κ (Sub α μ H)) :
    frameMatrix α μ s H (c • N) = c • frameMatrix α μ s H N := by
  refine Matrix.ext fun i j => ?_
  simp only [frameMatrix_apply, Matrix.smul_apply, map_smul, changeFrame_smul]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype κ] [DecidableEq κ] in
theorem frameMatrix_zero (H : OpenSubgroup G) :
    frameMatrix α μ s H (0 : Matrix κ κ (Sub α μ H)) = 0 := by
  have h := frameMatrix_add α μ s H (0 : Matrix κ κ (Sub α μ H)) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [DecidableEq κ] in
theorem norm_frameMatrix (H : OpenSubgroup G) (N : Matrix κ κ (Sub α μ H)) :
    ‖frameMatrix α μ s H N‖ = ‖N‖ := by
  rw [frameMatrix, matrixChangeFrame_norm]
  have h (i j : κ) : ‖N.map (extendHom α μ H) i j‖₊ = ‖N i j‖₊ :=
    Subtype.ext (norm_extendHom α μ H (N i j))
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  simp only [h]

variable {n : ℕ} (w : κ → EFin X) (T : Finset (Fin n)) (r : κ)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype κ] in
omit [DecidableEq κ] in
theorem supported_frameMatrix (H : OpenSubgroup G) (hH : (H : Set G) = matchSetOn w T r r)
    (hs : ∀ i, s i ∈ matchSetOn w T i r) (N : Matrix κ κ (Sub α μ H)) (i i' : κ) :
    Supported (matchSetOn w T i i') (frameMatrix α μ s H N i i') := by
  refine supported_mono α μ (supported_changeFrame α μ (s i) (s i')
    (supported_extendHom α μ H (N i i'))) fun g hg => ?_
  rw [Set.mem_preimage, cornerTranslate_symm_apply, hH] at hg
  have h := mul_mem_matchSetOn (mul_mem_matchSetOn (hs i) hg) (inv_mem_matchSetOn (hs i'))
  rwa [show s i * ((s i)⁻¹ * g * s i') * (s i')⁻¹ = g by group] at h

def orbitHom (H : OpenSubgroup G) (hH : (H : Set G) = matchSetOn w T r r)
    (hs : ∀ i, s i ∈ matchSetOn w T i r) :
    Matrix κ κ (Sub α μ H) →ₙₐ[ℂ] allowedAlgebra α μ w T where
  toFun N := ⟨frameMatrix α μ s H N, supported_frameMatrix α μ s w T r H hH hs N⟩
  map_smul' c N := Subtype.ext (frameMatrix_smul α μ s H c N)
  map_zero' := Subtype.ext (frameMatrix_zero α μ s H)
  map_add' N N' := Subtype.ext (frameMatrix_add α μ s H N N')
  map_mul' N N' := Subtype.ext (frameMatrix_mul α μ s H N N')

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem isometry_orbitHom (H : OpenSubgroup G) (hH : (H : Set G) = matchSetOn w T r r)
    (hs : ∀ i, s i ∈ matchSetOn w T i r) : Isometry (orbitHom α μ s w T r H hH hs) :=
  AddMonoidHomClass.isometry_of_norm _ fun N => norm_frameMatrix α μ s H N

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem surjective_orbitHom (H : OpenSubgroup G) (hH : (H : Set G) = matchSetOn w T r r)
    (hs : ∀ i, s i ∈ matchSetOn w T i r) : Function.Surjective (orbitHom α μ s w T r H hH hs) := by
  intro M
  have hsup (i i' : κ) : Supported (H : Set G)
      (changeFrame α μ (s i)⁻¹ (s i')⁻¹ ((M : Matrix κ κ (HaarCrossedProduct α μ)) i i')) := by
    refine supported_mono α μ (supported_changeFrame α μ (s i)⁻¹ (s i')⁻¹ (M.2 i i'))
      fun g hg => ?_
    rw [Set.mem_preimage, cornerTranslate_symm_apply, inv_inv] at hg
    rw [hH]
    have h := mul_mem_matchSetOn (mul_mem_matchSetOn (inv_mem_matchSetOn (hs i)) hg) (hs i')
    rwa [show (s i)⁻¹ * (s i * g * (s i')⁻¹) * s i' = g by group] at h
  choose N hN using fun i i' => exists_extendHom α μ H (hsup i i')
  refine ⟨N, Subtype.ext (Matrix.ext fun i i' => ?_)⟩
  change changeFrame α μ (s i) (s i') (extendHom α μ H (N i i')) = _
  rw [hN, changeFrame_comp, mul_inv_cancel, mul_inv_cancel, changeFrame_one]

end Orbit

end Bost.Graph.Cells.Blocks
