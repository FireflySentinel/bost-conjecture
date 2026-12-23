module

public import Bost.Analytic.NonUnitalKFunctoriality
public import Mathlib.Analysis.Matrix.Normed
public import Bost.Graph.Flatten
public import Mathlib.Data.Matrix.Basis
public import Bost.Analytic.RelativeIdealK
public import Bost.Analytic.IdempotentKZero
public import Bost.Finite.Classes

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Bost.KTheory

open Bost.Analytic Bost.TopK Bost.Spec Bost.Telescope Bost.Graph GenLoop WithLp Topology
open scoped Classical Topology.Homotopy unitInterval Matrix.Norms.Operator


section Flatten

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  [NeZero (BottData.c 𝕜)] {B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B]
  {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {j : ℤ}

private theorem place_const {D : Type*} [NormedRing D] {ι α τ N : Type}
    [Fintype ι] [Fintype α] [Fintype τ] [DecidableEq ι] [DecidableEq α] [DecidableEq τ]
    (e : ι ⊕ α ≃ τ) :
    Cubes.place e (GenLoop.const : Cubes D ι N) = GenLoop.const := by
  apply GenLoop.ext
  intro x
  change relabel e (blockSum (reference D ι) (reference D α)) = reference D τ
  rw [blockSum_ref, relabel_ref]

private theorem coords_const {D : Type*} [NormedRing D] {ι τ N : Type}
    [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ] (e : ι ≃ τ) :
    Cubes.inCoords e (GenLoop.const : Cubes D ι N) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => relabel_ref e

private theorem expands_coords {D : Type*} [NormedRing D] {ι τ N : Type}
    [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
    (e : ι ≃ τ) (p : Cubes D ι N) : Cubes.Expands p (Cubes.inCoords e p) := by
  refine ⟨(Equiv.sumEmpty ι Empty).trans e, ?_⟩
  change Cubes.inCoords ((Equiv.sumEmpty ι Empty).trans e) (Cubes.right Empty p) = _
  rw [← Cubes.inCoords_trans]
  exact congrArg (Cubes.inCoords e) (Cubes.place_empty p)

private theorem flatten_expanded_null {ι β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] (a : ℕ)
    (p : Cubes (Matrix κ κ B) ι (axis 𝕜 j (a + 1)))
    (q : Cubes B β (axis 𝕜 j (a + 1)))
    (he : Cubes.Expands (flattenCube p) q) (hq : GenLoop.Homotopic q GenLoop.const) :
    classAt a p = 0 := by
  have hsize : Fintype.card β ≤ Fintype.card ((ι ⊕ β) × κ) := by
    rw [Fintype.card_prod, Fintype.card_sum]
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  let e := fit hsize
  let r := Cubes.place (Equiv.refl (ι ⊕ β)) p
  let s := Cubes.place e q
  have h₁ : Cubes.Expands (flattenCube p) s := he.trans ⟨e, rfl⟩
  have h₂ : Cubes.Expands (flattenCube p) (flattenCube r) := by
    change Cubes.Expands (flattenCube p) (flattenCube (Cubes.place (Equiv.refl (ι ⊕ β)) p))
    rw [flattenCube_place]
    exact ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := h₁.permute h₂
  have hs : GenLoop.Homotopic s GenLoop.const := by
    exact (place_const (D := B) (N := axis 𝕜 j (a + 1)) e) ▸ Cubes.place_hom e hq
  have hr : GenLoop.Homotopic (flattenCube r) GenLoop.const := by
    rw [← hg]
    exact (coords_const (D := B) (N := axis 𝕜 j (a + 1)) g) ▸ Cubes.inCoords_hom g hs
  have hLift : GenLoop.Homotopic r GenLoop.const := by
    let f : Proj B ((ι ⊕ β) × κ) ≃ₜ Proj (Matrix κ κ B) (ι ⊕ β) :=
      flattenProjHomeomorph.symm
    have hf : f (reference B ((ι ⊕ β) × κ)) = reference (Matrix κ κ B) (ι ⊕ β) :=
      flattenProj.symm_apply_eq.mpr flattenProj_reference.symm
    have h := post_congr f f.continuous hf hr
    have hleft : post f f.continuous hf (flattenCube r) = r :=
      GenLoop.ext _ _ fun x => flattenProj.symm_apply_apply (r x)
    have hright : post f f.continuous hf
        (GenLoop.const : Cubes B ((ι ⊕ β) × κ) (axis 𝕜 j (a+1))) = GenLoop.const :=
      GenLoop.ext _ _ fun _ => hf
    rw [hleft, hright] at h
    exact h
  rw [← classAt_place a (Equiv.refl (ι ⊕ β)) p]
  exact (classAt_hom a hLift).trans (classAt_const a)

omit [NeZero (BottData.d 𝕜)] in
omit [NeZero (BottData.c 𝕜)] in
private theorem later_from_succ {a b : ℕ} (h : a + 1 ≤ b) (q : Family 𝕜 B j a) :
    laterFamily (Nat.le_of_succ_le h) q = laterFamily h (advance q) := by
  induction b, h using Nat.le_induction with
  | base =>
    change laterFamily (Nat.le.step (le_rfl : a ≤ a)) q = laterFamily le_rfl (advance q)
    rw [laterFamily_succ (le_rfl : a ≤ a) q, laterFamily_self, laterFamily_self]
  | succ b h ih =>
    change laterFamily (Nat.le.step (Nat.le_of_succ_le h)) q =
      laterFamily (Nat.le.step h) (advance q)
    rw [laterFamily_succ (Nat.le_of_succ_le h) q, laterFamily_succ h (advance q), ih]

private theorem flatten_expanded_later {ι : Type} [Fintype ι] [DecidableEq ι]
    {a b : ℕ} (h : a ≤ b)
    (p : Cubes (Matrix κ κ B) ι (axis 𝕜 j (a + 1)))
    (q : Family 𝕜 B j a) (he : Cubes.Expands (flattenCube p) q)
    (hq : GenLoop.Homotopic (laterFamily h q) GenLoop.const) : classAt a p = 0 := by
  by_cases hab : a = b
  · subst b
    rw [laterFamily_self] at hq
    exact flatten_expanded_null a p q he hq
  · have hn : a + 1 ≤ b := by omega
    have hq' : GenLoop.Homotopic (laterFamily hn (advance q)) GenLoop.const := by
      rw [← later_from_succ hn]
      exact hq
    have hs := he.suspend (𝕜 := 𝕜)
    rw [← flattenCube_susp p] at hs
    have hp' : Cubes.Expands (flattenCube (Cubes.susp (𝕜 := 𝕜) p)) (advance q) :=
      ((expands_coords _ _).trans hs).trans
        (Cubes.Expands.right_block (κ := Next 𝕜 (Width 𝕜 a)) (Cubes.susp q))
    rw [← classAt_susp a p]
    exact flatten_expanded_later hn (Cubes.susp p) (advance q) hp' hq'
termination_by b - a
decreasing_by omega

private theorem flatten_classAt_inj {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℕ)
    (p : Cubes (Matrix κ κ B) ι (axis 𝕜 j (a + 1)))
    (hp : classAt a (flattenCube p) = 0) : classAt a p = 0 := by
  suffices ∀ k : ℕ, Fintype.card (ι × κ) ≤ (k+1) * Fintype.card (Width 𝕜 a) →
      classAt a (flattenCube p) = 0 → classAt a p = 0 from
    this _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a))) hp
  intro k hk
  clear hp
  induction k generalizing a ι with
  | zero =>
    intro hp
    have hsize : Fintype.card (ι × κ) ≤ Fintype.card (Width 𝕜 a) := by simpa using hk
    rw [classAt_now a _ hsize] at hp
    obtain ⟨b, hab, hq⟩ := laterFamily_null _ hp
    exact flatten_expanded_later hab p (Cubes.place (fit hsize) (flattenCube p)) ⟨_, rfl⟩ hq
  | succ k ih =>
    intro hp
    rw [← classAt_flattenCube_susp a p] at hp
    rw [← classAt_susp a p]
    apply ih (a+1) (Cubes.susp p) ?_ hp
    rw [Fintype.card_congr (nextFlat 𝕜 ι κ)]
    exact bound_step hk

private def flatStage (a : ℕ) : Stage 𝕜 (Matrix κ κ B) j a →+ K 𝕜 B j :=
  AddMonoidHom.mk'
    (fun x => Quotient.lift (fun p : Family 𝕜 (Matrix κ κ B) j a => classAt a (flattenCube p))
      (fun _ _ h => classAt_hom a (flattenCube_homotopic h)) x.toMul) (by
      intro x y
      obtain ⟨p, rfl⟩ := represents x
      obtain ⟨q, rfl⟩ := represents y
      let i := Classical.arbitrary (axis 𝕜 j (a+1))
      rw [← element_add i p q]
      change classAt a (flattenCube (transAt i p q)) =
        classAt a (flattenCube p) + classAt a (flattenCube q)
      have h : flattenCube (transAt i p q) = transAt i (flattenCube p) (flattenCube q) := by
        apply GenLoop.ext
        intro x
        change flattenProj (transAt i p q x) = transAt i (flattenCube p) (flattenCube q) x
        simp only [transAt, GenLoop.coe_copy]
        split <;> rfl
      rw [h, classAt_trans])

omit [Nonempty κ] in
private theorem flatStage_element (a : ℕ) (p : Family 𝕜 (Matrix κ κ B) j a) :
    flatStage a (element p) = classAt a (flattenCube p) := rfl

private def flattenMap : K 𝕜 (Matrix κ κ B) j →+ K 𝕜 B j := by
  letI : ∀ a : ℕ, AddCommMonoid (Stage 𝕜 (Matrix κ κ B) j a) := fun _ => inferInstance
  refine AddCommGroup.DirectLimit.lift (Stage 𝕜 (Matrix κ κ B) j)
    (transition 𝕜 (Matrix κ κ B) j) (K 𝕜 B j)
    (flatStage (𝕜 := 𝕜) (κ := κ) (B := B) (j := j)) ?_
  intro a b h x
  obtain ⟨p, rfl⟩ := represents x
  rw [transition_element_later, flatStage_element, flatStage_element, classAt_flattenCube_later]

omit [Nonempty κ] in
private theorem flattenMap_family {a : ℕ} (p : Family 𝕜 (Matrix κ κ B) j a) :
    flattenMap (classOf p) = classAt a (flattenCube p) := by
  let : ∀ a : ℕ, AddCommMonoid (Stage 𝕜 (Matrix κ κ B) j a) := fun _ => inferInstance
  unfold flattenMap classOf
  rw [AddCommGroup.DirectLimit.lift_of, flatStage_element]

private theorem flattenMap_injective : Function.Injective (flattenMap (𝕜 := 𝕜) (κ := κ) (B := B) (j := j)) := by
  let : ∀ a : ℕ, AddCommGroup (Stage 𝕜 (Matrix κ κ B) j a) := fun _ => inferInstance
  let : AddCommGroup (K 𝕜 (Matrix κ κ B) j) :=
    AddCommGroup.DirectLimit.addCommGroup (Stage 𝕜 (Matrix κ κ B) j) (transition 𝕜 (Matrix κ κ B) j)
  apply (injective_iff_map_eq_zero (flattenMap (𝕜 := 𝕜) (κ := κ) (B := B) (j := j))).mpr
  intro x hx
  obtain ⟨a, p, rfl⟩ := exists_family x
  rw [flattenMap_family] at hx
  exact (classAt_family a p).symm.trans (flatten_classAt_inj a p hx)

omit [Nonempty κ] in
private theorem flattenMap_classAt {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ℕ) (p : Cubes (Matrix κ κ B) ι (axis 𝕜 j (a+1))) :
    flattenMap (classAt a p) = classAt a (flattenCube p) := by
  refine size_induction j a (fun a {ι} _ _ p => flattenMap (classAt a p) = classAt a (flattenCube p))
    ?_ ?_ p
  · intro a ι _ _ p hp
    rw [classAt_now a p hp, flattenMap_family, classAt_flattenCube_place]
  · intro a ι _ _ p ih
    rw [← classAt_susp a p, ih, classAt_flattenCube_susp]

omit [Nonempty κ] in
theorem classAt_flattenCube_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ℕ) {p q : Cubes (Matrix κ κ B) ι (axis 𝕜 j (a+1))}
    (h : classAt a p = classAt a q) :
    classAt a (flattenCube p) = classAt a (flattenCube q) := by
  rw [← flattenMap_classAt, ← flattenMap_classAt, h]

end Flatten

variable {𝕜 : Type} [RCLike 𝕜]
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A]

def corner (n : ℕ) [NeZero n] : A →ₙₐ[𝕜] Matrix (Fin n) (Fin n) A where
  toFun a := Matrix.single 0 0 a
  map_smul' c a := (Matrix.smul_single c 0 0 a).symm
  map_zero' := Matrix.single_zero 0 0
  map_add' a b := Matrix.single_add 0 0 a b
  map_mul' a b := (Matrix.single_mul_single_same a 0 0 0 b).symm

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_corner (n : ℕ) [NeZero n] : Continuous (corner (𝕜 := 𝕜) (A := A) n) := by
  apply continuous_matrix
  intro r s
  change Continuous fun a : A => if 0 = r ∧ 0 = s then a else 0
  exact continuous_if_const _ (fun _ => continuous_id) (fun _ => continuous_const)

section Unit

variable {κ : Type} [Fintype κ] [DecidableEq κ] (r₀ : κ)

private def entryHom : Matrix κ κ A →ₙₐ[𝕜] Matrix κ κ (BanachUnitization 𝕜 A) where
  toFun m := m.map (includeIdeal 𝕜)
  map_smul' c m := Matrix.ext fun i j => map_smul (includeIdeal 𝕜) c (m i j)
  map_zero' := Matrix.ext fun _ _ => map_zero (includeIdeal 𝕜)
  map_add' m m' := Matrix.ext fun i j => map_add (includeIdeal 𝕜) (m i j) (m' i j)
  map_mul' _ _ := Matrix.map_mul

private def flatUnitAlg : BanachUnitization 𝕜 (Matrix κ κ A) →ₐ[𝕜] Matrix κ κ (BanachUnitization 𝕜 A) :=
  (Unitization.lift entryHom).comp (unitizationAlgEquiv 𝕜).toAlgHom

private theorem flatUnitAlg_apply (z : BanachUnitization 𝕜 (Matrix κ κ A)) (r s : κ) :
    flatUnitAlg z r s =
      (if r = s then algebraMap 𝕜 (BanachUnitization 𝕜 A) (ofLp z).fst else 0) +
        includeIdeal 𝕜 ((ofLp z).snd r s) := rfl

private theorem flatUnitAlg_fst (z : BanachUnitization 𝕜 (Matrix κ κ A)) (r s : κ) :
    (ofLp (flatUnitAlg z r s)).fst = if r = s then (ofLp z).fst else 0 := by
  rw [flatUnitAlg_apply]
  split_ifs
  · exact add_zero _
  · exact add_zero _

private theorem flatUnitAlg_snd (z : BanachUnitization 𝕜 (Matrix κ κ A)) (r s : κ) :
    (ofLp (flatUnitAlg z r s)).snd = (ofLp z).snd r s := by
  rw [flatUnitAlg_apply]
  split_ifs
  · exact zero_add _
  · exact zero_add _

private theorem continuous_flatUnitAlg : Continuous (flatUnitAlg (𝕜 := 𝕜) (A := A) (κ := κ)) := by
  apply continuous_matrix
  intro r s
  simp only [flatUnitAlg_apply]
  apply Continuous.add
  · exact continuous_if_const _ (fun _ => (continuous_algebraMap 𝕜 (BanachUnitization 𝕜 A)).comp
      (scalarQuotient 𝕜 («I» := Matrix κ κ A)).continuous) (fun _ => continuous_const)
  · exact (AddMonoidHomClass.isometry_of_norm (includeIdeal 𝕜 («I» := A))
      (includeIdeal_norm 𝕜 («I» := A))).continuous.comp
      ((continuous_unitizedIdealCoordinate (𝕜 := 𝕜) (E := Matrix κ κ A)).matrix_elem r s)

private def flatUnit : BanachUnitization 𝕜 (Matrix κ κ A) →A[𝕜] Matrix κ κ (BanachUnitization 𝕜 A) :=
  ⟨flatUnitAlg, continuous_flatUnitAlg⟩

private def matrixAlgMap {B D : Type*} [NormedRing B] [NormedRing D]
    [NormedAlgebra 𝕜 B] [NormedAlgebra 𝕜 D] (f : B →A[𝕜] D) :
    Matrix κ κ B →A[𝕜] Matrix κ κ D :=
  ⟨f.toAlgHom.mapMatrix, continuous_matrix fun i j => f.continuous.comp (continuous_apply_apply i j)⟩

private def scalarMatrix : 𝕜 →A[𝕜] Matrix κ κ 𝕜 :=
  ⟨Algebra.ofId 𝕜 _, continuous_algebraMap 𝕜 _⟩

private theorem flatUnit_square :
    (matrixAlgMap (scalarQuotient 𝕜 («I» := A)) : Matrix κ κ (BanachUnitization 𝕜 A) →A[𝕜] Matrix κ κ 𝕜).comp
      flatUnit = (scalarMatrix (𝕜 := 𝕜) (κ := κ)).comp
        (scalarQuotient 𝕜 («I» := Matrix κ κ A)) := by
  apply ContinuousAlgHom.ext
  intro a
  apply Matrix.ext
  intro r s
  change (ofLp (flatUnitAlg a r s)).fst =
    (algebraMap 𝕜 (Matrix κ κ 𝕜) (ofLp a).fst) r s
  rw [flatUnitAlg_fst]
  simp [Matrix.algebraMap_matrix_apply]

private def recoverUnit (m : Matrix κ κ (BanachUnitization 𝕜 A)) :
    BanachUnitization 𝕜 (Matrix κ κ A) :=
  (unitizationCoordinates (𝕜 := 𝕜) (Matrix κ κ A)).symm
    ((ofLp (m r₀ r₀)).fst, Matrix.of fun r s => (ofLp (m r s)).snd)

omit [DecidableEq κ] in
private theorem continuous_recoverUnit (r₀ : κ) :
    Continuous (recoverUnit (𝕜 := 𝕜) (A := A) r₀) := by
  apply (unitizationCoordinates (𝕜 := 𝕜) (Matrix κ κ A)).symm.continuous.comp
  exact ((scalarQuotient 𝕜 («I» := A)).continuous.comp (continuous_apply_apply r₀ r₀)).prodMk
    (continuous_matrix fun r s =>
      (continuous_unitizedIdealCoordinate (𝕜 := 𝕜) (E := A)).comp (continuous_apply_apply r s))

private theorem flatUnit_embedding (r₀ : κ) : IsEmbedding (flatUnit (𝕜 := 𝕜) (A := A) (κ := κ)) := by
  apply Function.LeftInverse.isEmbedding (f := recoverUnit r₀)
  · intro z
    apply (unitizationCoordinates (𝕜 := 𝕜) (Matrix κ κ A)).injective
    change (unitizationCoordinates _)
      ((unitizationCoordinates _).symm ((ofLp (flatUnitAlg z r₀ r₀)).fst,
        Matrix.of fun r s => (ofLp (flatUnitAlg z r s)).snd)) = _
    rw [Homeomorph.apply_symm_apply]
    apply Prod.ext
    · rw [flatUnitAlg_fst, ite_eq_left rfl]
      rfl
    · exact Matrix.ext fun r s => flatUnitAlg_snd z r s
  · exact continuous_recoverUnit r₀
  · exact continuous_flatUnitAlg

private theorem flatUnit_liftZero (m : Matrix κ κ (BanachUnitization 𝕜 A))
    (hm : matrixAlgMap (scalarQuotient 𝕜 («I» := A)) m = 0) :
    ∃ a : BanachUnitization 𝕜 (Matrix κ κ A), scalarQuotient 𝕜 a = 0 ∧ flatUnit a = m := by
  refine ⟨toLp 1 ⟨0, Matrix.of fun r s => (ofLp (m r s)).snd⟩, rfl, ?_⟩
  apply Matrix.ext
  intro r s
  apply ofLp_injective 1
  apply Unitization.ext
  · change (ofLp (flatUnitAlg (toLp 1 ⟨0, Matrix.of fun r s => (ofLp (m r s)).snd⟩) r s)).fst = _
    rw [flatUnitAlg_fst]
    simp only [ite_self]
    exact (congrArg (fun x : Matrix κ κ 𝕜 => x r s) hm).symm
  · exact flatUnitAlg_snd _ r s

private theorem matrixAlgMap_section :
    (matrixAlgMap (scalarQuotient 𝕜 («I» := A)) : Matrix κ κ (BanachUnitization 𝕜 A) →A[𝕜] Matrix κ κ 𝕜).comp
      (matrixAlgMap (scalarSection 𝕜 («I» := A))) = ContinuousAlgHom.id 𝕜 _ := by
  apply ContinuousAlgHom.ext
  intro x
  exact Matrix.ext fun _ _ => rfl

private theorem flatUnit_normalized {N W : Type} [Fintype W] [DecidableEq W]
    (p : Cubes (BanachUnitization 𝕜 (Matrix κ κ A)) W N) (hp : IsNormalized (scalarQuotient 𝕜) p) :
    IsNormalized (scalarQuotient 𝕜) (flattenCube (onCubes (flatUnit (κ := κ) (A := A)) p)) := by
  intro x
  have hf : ∀ u v, (ofLp ((p x).val u v)).fst = base W 𝕜 u v :=
    fun u v => congrArg (fun Q : Proj 𝕜 W => Q.val u v) (hp x)
  apply Subtype.ext
  apply Matrix.ext
  rintro (⟨i, r⟩ | ⟨i, r⟩) (⟨k, s⟩ | ⟨k, s⟩)
  all_goals
    change (ofLp (flatUnitAlg ((p x).val _ _) r s)).fst = _
    rw [flatUnitAlg_fst, hf]
  · change (if r = s then (1 : Matrix W W 𝕜) i k else 0) = (1 : Matrix (W × κ) (W × κ) 𝕜) (i, r) (k, s)
    by_cases hik : i = k <;> by_cases hrs : r = s <;> simp [Matrix.one_apply, hik, hrs]
  · change (if r = s then (0 : 𝕜) else 0) = 0
    exact ite_self 0
  · change (if r = s then (0 : 𝕜) else 0) = 0
    exact ite_self 0
  · change (if r = s then (0 : 𝕜) else 0) = 0
    exact ite_self 0

end Unit

section Corner

variable (n : ℕ) [NeZero n]
local notation "κ" => Fin n

private def peel (W : Type) : W × κ ≃ W ⊕ W × {r : κ // r ≠ 0} where
  toFun x := if h : x.2 = 0 then Sum.inl x.1 else Sum.inr (x.1, ⟨x.2, h⟩)
  invFun := Sum.elim (fun i => (i, 0)) (fun x => (x.1, x.2.1))
  left_inv := by
    rintro ⟨i, r⟩
    by_cases h : r = 0 <;> simp [h]
  right_inv := by
    rintro (i | ⟨i, r, h⟩) <;> simp [*]

private def cornerUnit : BanachUnitization 𝕜 A →A[𝕜] BanachUnitization 𝕜 (Matrix κ κ A) :=
  unitizedComparisonContinuous (corner n) (continuous_corner n)

private theorem flatCorner_fst (a : BanachUnitization 𝕜 A) (r s : κ) :
    (ofLp (flatUnitAlg (cornerUnit n a) r s)).fst = if r = s then (ofLp a).fst else 0 := by
  rw [flatUnitAlg_fst]
  have h := unitizedComparison_apply (corner (𝕜 := 𝕜) (A := A) n) a
  change ofLp (cornerUnit n a) = _ at h
  rw [h]

private theorem flatCorner_snd (a : BanachUnitization 𝕜 A) (r s : κ) :
    (ofLp (flatUnitAlg (cornerUnit n a) r s)).snd =
      if (0 : κ) = r ∧ (0 : κ) = s then (ofLp a).snd else 0 := by
  rw [flatUnitAlg_snd]
  have h := unitizedComparison_apply (corner (𝕜 := 𝕜) (A := A) n) a
  change ofLp (cornerUnit n a) = _ at h
  rw [h]
  rfl

private theorem flatCorner_apply (a : BanachUnitization 𝕜 A) (r s : κ) :
    flatUnitAlg (cornerUnit n a) r s =
      if r = 0 ∧ s = 0 then a
      else if r = s then scalarSection 𝕜 («I» := A) (ofLp a).fst else 0 := by
  apply ofLp_injective 1
  by_cases h : r = 0 ∧ s = 0
  · rw [ite_eq_left h, h.1, h.2]
    exact Unitization.ext (by rw [flatCorner_fst, ite_eq_left rfl])
      (by rw [flatCorner_snd, ite_eq_left ⟨rfl, rfl⟩])
  · have h' : ¬ ((0 : κ) = r ∧ (0 : κ) = s) := fun e => h ⟨e.1.symm, e.2.symm⟩
    rw [ite_eq_right h]
    by_cases he : r = s
    · rw [ite_eq_left he]
      exact Unitization.ext (by rw [flatCorner_fst, ite_eq_left he]; rfl)
        (by rw [flatCorner_snd, ite_eq_right h']; rfl)
    · rw [ite_eq_right he]
      exact Unitization.ext (by rw [flatCorner_fst, ite_eq_right he]; rfl)
        (by rw [flatCorner_snd, ite_eq_right h']; rfl)

private theorem flatCorner_entry_inl_inl {W : Type} [Fintype W] [DecidableEq W]
    (P : Proj (BanachUnitization 𝕜 A) W)
    (hP : onProj (scalarQuotient 𝕜) P = reference 𝕜 W)
    (i k : W) (r s : κ) :
    flatUnitAlg (cornerUnit n (P.val (.inl i) (.inl k))) r s =
      (TopK.relabel (peel n W).symm (blockSum P (reference _ _))).val
        (.inl (i,r)) (.inl (k,s)) := by
  have hf : ∀ u v, (ofLp (P.val u v)).fst = base W 𝕜 u v :=
    fun u v => congrArg (fun Q : Proj 𝕜 W => Q.val u v) hP
  rw [flatCorner_apply]
  by_cases hr : r = 0 <;> by_cases hs : s = 0
  all_goals
    by_cases hik : i = k <;> by_cases hrs : r = s <;>
      simp_all [TopK.relabel, peel, pair, blockSum, interleave, reference, base, Matrix.one_apply]

private theorem flatCorner_entry_inl_inr {W : Type} [Fintype W] [DecidableEq W]
    (P : Proj (BanachUnitization 𝕜 A) W)
    (hP : onProj (scalarQuotient 𝕜) P = reference 𝕜 W)
    (i k : W) (r s : κ) :
    flatUnitAlg (cornerUnit n (P.val (.inl i) (.inr k))) r s =
      (TopK.relabel (peel n W).symm (blockSum P (reference _ _))).val
        (.inl (i,r)) (.inr (k,s)) := by
  have hf : ∀ u v, (ofLp (P.val u v)).fst = base W 𝕜 u v :=
    fun u v => congrArg (fun Q : Proj 𝕜 W => Q.val u v) hP
  rw [flatCorner_apply]
  by_cases hr : r = 0 <;> by_cases hs : s = 0
  all_goals
    by_cases hik : i = k <;> by_cases hrs : r = s <;>
      simp_all [TopK.relabel, peel, pair, blockSum, interleave, reference, base, Matrix.one_apply]

private theorem flatCorner_entry_inr_inl {W : Type} [Fintype W] [DecidableEq W]
    (P : Proj (BanachUnitization 𝕜 A) W)
    (hP : onProj (scalarQuotient 𝕜) P = reference 𝕜 W)
    (i k : W) (r s : κ) :
    flatUnitAlg (cornerUnit n (P.val (.inr i) (.inl k))) r s =
      (TopK.relabel (peel n W).symm (blockSum P (reference _ _))).val
        (.inr (i,r)) (.inl (k,s)) := by
  have hf : ∀ u v, (ofLp (P.val u v)).fst = base W 𝕜 u v :=
    fun u v => congrArg (fun Q : Proj 𝕜 W => Q.val u v) hP
  rw [flatCorner_apply]
  by_cases hr : r = 0 <;> by_cases hs : s = 0
  all_goals
    by_cases hik : i = k <;> by_cases hrs : r = s <;>
      simp_all [TopK.relabel, peel, pair, blockSum, interleave, reference, base, Matrix.one_apply]

private theorem flatCorner_entry_inr_inr {W : Type} [Fintype W] [DecidableEq W]
    (P : Proj (BanachUnitization 𝕜 A) W)
    (hP : onProj (scalarQuotient 𝕜) P = reference 𝕜 W)
    (i k : W) (r s : κ) :
    flatUnitAlg (cornerUnit n (P.val (.inr i) (.inr k))) r s =
      (TopK.relabel (peel n W).symm (blockSum P (reference _ _))).val
        (.inr (i,r)) (.inr (k,s)) := by
  have hf : ∀ u v, (ofLp (P.val u v)).fst = base W 𝕜 u v :=
    fun u v => congrArg (fun Q : Proj 𝕜 W => Q.val u v) hP
  rw [flatCorner_apply]
  by_cases hr : r = 0 <;> by_cases hs : s = 0
  all_goals
    by_cases hik : i = k <;> by_cases hrs : r = s <;>
      simp_all [TopK.relabel, peel, pair, blockSum, interleave, reference, base, Matrix.one_apply]

private theorem flatten_corner {N W : Type} [Fintype W] [DecidableEq W]
    (p : Cubes (BanachUnitization 𝕜 A) W N) (hp : IsNormalized (scalarQuotient 𝕜) p) :
    flattenCube (onCubes (flatUnit.comp (cornerUnit n)) p) =
      Cubes.place (peel n W).symm p := by
  apply GenLoop.ext
  intro x
  apply Subtype.ext
  apply Matrix.ext
  rintro (⟨i,r⟩|⟨i,r⟩) (⟨k,s⟩|⟨k,s⟩)
  all_goals
    change flatUnitAlg (cornerUnit n ((p x).val _ _)) r s =
      (TopK.relabel (peel n W).symm (blockSum (p x) (reference _ _))).val _ _
  · exact flatCorner_entry_inl_inl n (p x) (hp x) i k r s
  · exact flatCorner_entry_inl_inr n (p x) (hp x) i k r s
  · exact flatCorner_entry_inr_inl n (p x) (hp x) i k r s
  · exact flatCorner_entry_inr_inr n (p x) (hp x) i k r s

end Corner

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

private theorem topK_subsingleton_of_c_zero {B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B]
    (hc : BottData.c 𝕜 = 0) (j : ℤ) : Subsingleton (K 𝕜 B j) := by
  have hz : ∀ x : K 𝕜 B j, x = 0 := by
    intro x
    obtain ⟨a, p, rfl⟩ := exists_family x
    let : IsEmpty (Fin (BottData.c 𝕜)) := by rw [hc]; infer_instance
    let : IsEmpty (Width 𝕜 (a+1)) := inferInstanceAs (IsEmpty (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a)))
    have h : advance p = GenLoop.const := GenLoop.ext _ _ fun _ =>
      Subtype.ext (Matrix.ext fun i _ => isEmptyElim i)
    rw [← classOf_advance p, h, classOf_const]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private theorem matrix_corner_flatten (n : ℕ) [NeZero n] [NeZero (BottData.c 𝕜)] (j : ℤ)
    (x : NonUnitalK 𝕜 («I» := A) j) :
    flattenMap (𝕜 := 𝕜) (κ := Fin n) (B := BanachUnitization 𝕜 A) (j := j)
      (TopK.map (flatUnit (𝕜 := 𝕜) (κ := Fin n) (A := A)) j
        (TopK.map (cornerUnit n) j x.val)) = x.val := by
  have hx : TopK.map (scalarQuotient 𝕜 («I» := A)) j x.val = 0 := x.property
  obtain ⟨a, p, hp, he⟩ := relativeK_normalized_family (j := j)
    (scalarQuotient 𝕜 («I» := A)) (scalarSection 𝕜 («I» := A))
    (scalarQuotient_section 𝕜 («I» := A)) x.val hx
  rw [← he, ← classAt_family a p]
  let g := flatUnit (𝕜 := 𝕜) (κ := Fin n) (A := A)
  let f := cornerUnit (𝕜 := 𝕜) (A := A) n
  have hm : TopK.map g j (TopK.map f j (classAt a p)) = TopK.map (g.comp f) j (classAt a p) :=
    DFunLike.congr_fun (TopK.map_comp (j := j) f g).symm (classAt a p)
  rw [hm, map_classAt, flattenMap_classAt]
  exact (congrArg (classAt a) (flatten_corner n p hp)).trans (classAt_place a _ p)

private theorem cornerComparison_val (n : ℕ) [NeZero n] (j : ℤ)
    (x : NonUnitalK 𝕜 («I» := A) j) :
    (nonUnitalKComparisonMap (corner n) (continuous_corner n) j x).val =
      TopK.map (cornerUnit n) j x.val := rfl

private theorem matrix_flatten_preimage (n : ℕ) [NeZero n] [NeZero (BottData.c 𝕜)] (j : ℤ)
    (z : NonUnitalK 𝕜 («I» := Matrix (Fin n) (Fin n) A) j) :
    ∃ y : NonUnitalK 𝕜 («I» := A) j, y.val =
      flattenMap (𝕜 := 𝕜) (B := BanachUnitization 𝕜 A) (κ := Fin n) (j := j)
        (TopK.map (flatUnit (𝕜 := 𝕜) (κ := Fin n) (A := A)) j z.val) := by
  have hz : TopK.map (scalarQuotient 𝕜 («I» := Matrix (Fin n) (Fin n) A)) j z.val = 0 := z.property
  obtain ⟨a, p, hp, he⟩ := relativeK_normalized_family (j := j)
    (scalarQuotient 𝕜 («I» := Matrix (Fin n) (Fin n) A))
    (scalarSection 𝕜 («I» := Matrix (Fin n) (Fin n) A))
    (scalarQuotient_section 𝕜 («I» := Matrix (Fin n) (Fin n) A)) z.val hz
  let q := flattenCube (onCubes (flatUnit (κ := Fin n) (A := A)) p)
  have hq : IsNormalized (scalarQuotient 𝕜) q := flatUnit_normalized p hp
  have hq₀ : TopK.map (scalarQuotient 𝕜) j (classAt a q) = 0 := by
    rw [map_classAt, onCubes_eq_const_of_normalized _ hq, classAt_const]
  refine ⟨⟨classAt a q, hq₀⟩, ?_⟩
  change classAt a q = _
  rw [← he, ← classAt_family a p, map_classAt]
  exact (flattenMap_classAt (𝕜 := 𝕜) (κ := Fin n)
    (B := BanachUnitization 𝕜 A) (j := j) a
    (onCubes (flatUnit (𝕜 := 𝕜) (κ := Fin n) (A := A)) p)).symm

private theorem bijective_of_composed_embedding {U V W : Type*}
    (f : U → V) (r : V → W) (i : U → W) (hr : Function.Injective r)
    (hi : Function.Injective i) (h : ∀ x, r (f x) = i x)
    (hs : ∀ z, ∃ x, i x = r z) : Function.Bijective f := by
  constructor
  · intro x y he
    exact hi ((h x).symm.trans ((congrArg r he).trans (h y)))
  · intro z
    obtain ⟨x,hx⟩ := hs z
    exact ⟨x, hr ((h x).trans hx)⟩

private def matrixRelativeMap (n : ℕ) [NeZero n] (j : ℤ) :=
  relativeKMap (scalarQuotient 𝕜 («I» := Matrix (Fin n) (Fin n) A))
    (matrixAlgMap (scalarQuotient 𝕜 («I» := A))) flatUnit
    (scalarMatrix (𝕜 := 𝕜) (κ := Fin n)) flatUnit_square j

private theorem matrixRelativeMap_injective (n : ℕ) [NeZero n] [NeZero (BottData.c 𝕜)] (j : ℤ) :
    Function.Injective (matrixRelativeMap (𝕜 := 𝕜) (A := A) n j) := by
  let Q := scalarQuotient 𝕜 («I» := A)
  let S := scalarSection 𝕜 («I» := A)
  let P := scalarQuotient 𝕜 («I» := Matrix (Fin n) (Fin n) A)
  let T := scalarSection 𝕜 («I» := Matrix (Fin n) (Fin n) A)
  let M := flatUnit (𝕜 := 𝕜) (κ := Fin n) (A := A)
  let K := scalarMatrix (𝕜 := 𝕜) (κ := Fin n)
  let Qm := matrixAlgMap (κ := Fin n) Q
  let Sm := matrixAlgMap (κ := Fin n) S
  have he : Qm.comp M = K.comp P := flatUnit_square
  have hm : IsEmbedding M := flatUnit_embedding (0 : Fin n)
  have hn := flatUnit_liftZero (𝕜 := 𝕜) (κ := Fin n) (A := A)
  have hs : Qm.comp Sm = ContinuousAlgHom.id 𝕜 (Matrix (Fin n) (Fin n) 𝕜) :=
    matrixAlgMap_section
  have ht : P.comp T = ContinuousAlgHom.id 𝕜 𝕜 := scalarQuotient_section 𝕜
  have hb := relativeKMap_bijective P Qm M K he hm hn Sm hs T ht j
  exact hb.injective

private theorem matrix_stability_nonzero (n : ℕ) [NeZero n] [NeZero (BottData.c 𝕜)] (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (corner (𝕜 := 𝕜) (A := A) n)
      (continuous_corner n) j) := by
  let F := nonUnitalKComparisonMap (corner (𝕜 := 𝕜) (A := A) n) (continuous_corner n) j
  let C := matrixRelativeMap (𝕜 := 𝕜) (A := A) n j
  let L := flattenMap (𝕜 := 𝕜) (B := BanachUnitization 𝕜 A) (κ := Fin n) (j := j)
  let r := fun (z : NonUnitalK 𝕜 («I» := Matrix (Fin n) (Fin n) A) j) => L (C z).val
  let i := fun (x : NonUnitalK 𝕜 («I» := A) j) => x.val
  have hC := matrixRelativeMap_injective (𝕜 := 𝕜) (A := A) n j
  have hL := flattenMap_injective (𝕜 := 𝕜) (B := BanachUnitization 𝕜 A) (κ := Fin n) (j := j)
  have hr : Function.Injective r := fun _ _ he => hC (Subtype.ext (hL he))
  have hi : Function.Injective i := Subtype.val_injective
  have hLF (x : NonUnitalK 𝕜 («I» := A) j) : r (F x) = i x := by
    change L (TopK.map (flatUnit (𝕜 := 𝕜) (κ := Fin n) (A := A)) j (F x).val) = x.val
    rw [cornerComparison_val]
    exact matrix_corner_flatten n j x
  have hs (z : NonUnitalK 𝕜 («I» := Matrix (Fin n) (Fin n) A) j) :
      ∃ x, i x = r z := matrix_flatten_preimage n j z
  exact bijective_of_composed_embedding F r i hr hi hLF hs

theorem matrix_stability (n : ℕ) [NeZero n] (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (corner (𝕜 := 𝕜) (A := A) n)
      (continuous_corner n) j) := by
  by_cases hc : BottData.c 𝕜 = 0
  · let : Subsingleton (K 𝕜 (BanachUnitization 𝕜 A) j) := topK_subsingleton_of_c_zero hc j
    let : Subsingleton (K 𝕜 (BanachUnitization 𝕜 (Matrix (Fin n) (Fin n) A)) j) :=
      topK_subsingleton_of_c_zero hc j
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  let : NeZero (BottData.c 𝕜) := ⟨hc⟩
  exact matrix_stability_nonzero (𝕜 := 𝕜) (A := A) n j

section MatrixKZero

variable [NeZero (BottData.c 𝕜)]
variable {D : Type*} [NormedRing D] [NormedAlgebra 𝕜 D]
variable {κ : Type} [Fintype κ] [DecidableEq κ]

private def matrixLift (f : A →ₙₐ[𝕜] Matrix κ κ D) (hf : Continuous f) :
    BanachUnitization 𝕜 A →A[𝕜] Matrix κ κ D where
  toAlgHom := (Unitization.lift f).comp (unitizationAlgEquiv 𝕜).toAlgHom
  cont := by
    change Continuous fun z : BanachUnitization 𝕜 A => algebraMap 𝕜 (Matrix κ κ D) (ofLp z).fst + f (ofLp z).snd
    exact ((continuous_algebraMap 𝕜 (Matrix κ κ D)).comp
      (unitizationCoordinates A).continuous.fst).add
      (hf.comp (unitizationCoordinates A).continuous.snd)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
private theorem matrixLift_ideal (f : A →ₙₐ[𝕜] Matrix κ κ D) (hf : Continuous f) (a : A) :
    matrixLift f hf (includeIdeal 𝕜 a) = f a := by
  change algebraMap 𝕜 (Matrix κ κ D) 0 + f a = f a
  rw [map_zero, zero_add]

private def matrixKZeroMap (f : A →ₙₐ[𝕜] Matrix κ κ D) (hf : Continuous f) :
    NonUnitalK 𝕜 («I» := A) 0 →+ K 𝕜 D 0 where
  toFun x := flattenMap (TopK.map (matrixLift f hf) 0 x.val)
  map_zero' := by change flattenMap (TopK.map (matrixLift f hf) 0 0) = 0; rw [map_zero, map_zero]
  map_add' x y := by
    change flattenMap (TopK.map (matrixLift f hf) 0 (x.val + y.val)) =
      flattenMap (TopK.map (matrixLift f hf) 0 x.val) + flattenMap (TopK.map (matrixLift f hf) 0 y.val)
    rw [map_add, map_add]

private theorem matrixKZeroMap_idempotent (f : A →ₙₐ[𝕜] Matrix κ κ D) (hf : Continuous f)
    (p : A) (hp : p * p = p) (h : f p * f p = f p) :
    matrixKZeroMap f hf (idealIdempotentKZero p hp) = Bost.Finite.idemClass 𝕜 (f p) h := by
  let g := matrixLift f hf
  let v := idealIdempotentCube (𝕜 := 𝕜) p hp
  change flattenMap (TopK.map g 0 (classAt 0 (Cubes.susp v))) = _
  rw [map_classAt, onCubes_susp, flattenMap_classAt]
  have hs := classAt_inCoords (𝕜 := 𝕜) (j := 0) 0 (nextFlat 𝕜 (Fin 1) κ)
    (flattenCube (Cubes.susp (onCubes g v)))
  rw [flattenCube_susp] at hs
  rw [← hs]
  let e := Equiv.uniqueProd κ (Fin 1)
  let P : Proj D κ := ⟨Matrix.fromBlocks 1 0 0 (f p), by simp [Matrix.fromBlocks_multiply, h]⟩
  have he : Cubes.inCoords e (flattenCube (onCubes g v)) = Bost.Finite.constCube 𝕜 P := by
    apply GenLoop.ext
    intro z
    apply Subtype.ext
    apply Matrix.ext
    rintro (i | i) (j | j)
    · change g 1 i j = (1 : Matrix κ κ D) i j
      rw [map_one]
    · change g 0 i j = 0
      simp only [map_zero, Matrix.zero_apply]
    · change g 0 i j = 0
      simp only [map_zero, Matrix.zero_apply]
    · change g (includeIdeal 𝕜 p) i j = f p i j
      rw [matrixLift_ideal]
  rw [← classAt_inCoords (𝕜 := 𝕜) (j := 0) 0 (nextEquiv 𝕜 e)
      (Cubes.susp (flattenCube (onCubes g v))), ← Cubes.susp_inCoords, he]
  all_goals rfl

variable {E : Type*} [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 E E]
  [SMulCommClass 𝕜 E E]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
private theorem matrixLift_comparison_corner (n : ℕ) [NeZero n]
    (f : E →ₙₐ[𝕜] Matrix (Fin n) (Fin n) (BanachUnitization 𝕜 A))
    (hf : Continuous f) (k : A →ₙₐ[𝕜] E) (hk : Continuous k)
    (he : ∀ a, f (k a) = (corner (𝕜 := 𝕜) n a).map (includeIdeal 𝕜)) :
    (matrixLift f hf).comp (unitizedComparisonContinuous k hk) = flatUnit.comp (cornerUnit n) := by
  let C := unitizedComparisonContinuous k hk
  let J := cornerUnit (𝕜 := 𝕜) (A := A) n
  let L := algebraMap 𝕜 (Matrix (Fin n) (Fin n) (BanachUnitization 𝕜 A))
  apply ContinuousAlgHom.ext
  intro z
  have hC : ofLp (C z) = ⟨(ofLp z).fst, k (ofLp z).snd⟩ := unitizedComparison_apply k z
  have hJ : ofLp (J z) = ⟨(ofLp z).fst, corner (𝕜 := 𝕜) n (ofLp z).snd⟩ :=
    unitizedComparison_apply (corner (𝕜 := 𝕜) (A := A) n) z
  change L (ofLp (C z)).fst + f (ofLp (C z)).snd = L (ofLp (J z)).fst + entryHom (ofLp (J z)).snd
  rw [hC,hJ]
  exact congrArg (fun q => L (ofLp z).fst + q) (he (ofLp z).snd)

private theorem matrixKZeroMap_corner (n : ℕ) [NeZero n] (f : E →ₙₐ[𝕜] Matrix (Fin n) (Fin n) (BanachUnitization 𝕜 A))
    (hf : Continuous f) (k : A →ₙₐ[𝕜] E) (hk : Continuous k)
    (he : ∀ a, f (k a) = (corner (𝕜 := 𝕜) n a).map (includeIdeal 𝕜))
    (x : NonUnitalK 𝕜 («I» := A) 0) :
    matrixKZeroMap f hf (nonUnitalKComparisonMap k hk 0 x) = x.val := by
  let g := matrixLift f hf
  let C := unitizedComparisonContinuous k hk
  let F := flatUnit (𝕜 := 𝕜) (κ := Fin n) (A := A)
  let J := cornerUnit (𝕜 := 𝕜) (A := A) n
  have hl : g.comp C = F.comp J := matrixLift_comparison_corner n f hf k hk he
  have hm := DFunLike.congr_fun (TopK.map_comp (j := 0) C g) x.val
  have hn := DFunLike.congr_fun (TopK.map_comp (j := 0) J F) x.val
  change TopK.map (g.comp C) 0 x.val = TopK.map g 0 (TopK.map C 0 x.val) at hm
  change TopK.map (F.comp J) 0 x.val = TopK.map F 0 (TopK.map J 0 x.val) at hn
  change flattenMap (TopK.map g 0 (TopK.map C 0 x.val)) = x.val
  rw [← hm, hl, hn]
  exact matrix_corner_flatten n 0 x

theorem exists_matrixKZeroMap_corner (n : ℕ) [NeZero n]
    (f : E →ₙₐ[𝕜] Matrix (Fin n) (Fin n) (BanachUnitization 𝕜 A))
    (hf : Continuous f) (k : A →ₙₐ[𝕜] E) (hk : Continuous k)
    (he : ∀ a, f (k a) = (corner (𝕜 := 𝕜) n a).map (includeIdeal 𝕜)) :
    ∃ L : NonUnitalK 𝕜 («I» := E) 0 →+ K 𝕜 (BanachUnitization 𝕜 A) 0,
      (∀ (p : E) (hp : p*p=p) (h : f p*f p=f p),
        L (idealIdempotentKZero p hp) = Bost.Finite.idemClass 𝕜 (f p) h) ∧
      (∀ x : NonUnitalK 𝕜 («I» := A) 0, L (nonUnitalKComparisonMap k hk 0 x) = x.val) :=
  ⟨matrixKZeroMap f hf, matrixKZeroMap_idempotent f hf, matrixKZeroMap_corner n f hf k hk he⟩

end MatrixKZero

end Bost.KTheory
