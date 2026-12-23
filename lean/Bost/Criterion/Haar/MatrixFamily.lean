module

public import Bost.KTheory.Matrix
public import Bost.Analytic.NonUnitalKDirectedLimit

@[expose] public noncomputable section
open CategoryTheory
open scoped Classical

namespace Bost.Criterion.Haar

open Analytic

universe u v w

open scoped Matrix.Norms.Operator
open Topology

variable {𝕜 : Type} [RCLike 𝕜] {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]


structure MatrixFamily (𝕜 : Type) [RCLike 𝕜] (A B : Type*) [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B] (ι : Type*) where
  includeEntry : ι → ι → A →L[𝕜] B
  extract : ι → ι → B →L[𝕜] A
  mul : ∀ i j l (a b : A), includeEntry i j a * includeEntry j l b = includeEntry i l (a*b)
  orthogonal : ∀ i j k l (a b : A), j ≠ k → includeEntry i j a * includeEntry k l b = 0
  extract_entry : ∀ i j (a : A), extract i j (includeEntry i j a) = a
  extract_other : ∀ i j k l (a : A), (i,j) ≠ (k,l) → extract i j (includeEntry k l a) = 0

namespace MatrixFamily

variable {ι : Type*} (F : MatrixFamily 𝕜 A B ι) {n : ℕ} (e : Fin n ↪ ι)

def assemble (a : Matrix (Fin n) (Fin n) A) : B :=
  ∑ i, ∑ j, F.includeEntry (e i) (e j) (a i j)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem assemble_mul (a b : Matrix (Fin n) (Fin n) A) :
    F.assemble e (a*b) = F.assemble e a * F.assemble e b := by
  simp only [assemble, Matrix.mul_apply, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  symm
  rw [Finset.sum_eq_single j]
  · simp_rw [F.mul]
  · intro k _ h
    exact Finset.sum_eq_zero fun l _ => F.orthogonal _ _ _ _ _ _ (e.injective.ne h.symm)
  · simp

def matrixHom : Matrix (Fin n) (Fin n) A →ₙₐ[𝕜] B where
  toFun := F.assemble e
  map_add' a b := by simp only [assemble,Matrix.add_apply,map_add,Finset.sum_add_distrib]
  map_zero' := by simp [assemble]
  map_smul' r a := by simp [assemble,Finset.smul_sum]
  map_mul' := F.assemble_mul e

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem continuous_matrixHom : Continuous (F.matrixHom e) := by
  change Continuous fun a : Matrix (Fin n) (Fin n) A => F.assemble e a
  unfold assemble
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (F.includeEntry _ _).continuous.comp (continuous_apply_apply i j)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem extract_matrixHom (i j : Fin n) (a : Matrix (Fin n) (Fin n) A) :
    F.extract (e i) (e j) (F.matrixHom e a) = a i j := by
  change F.extract _ _ (F.assemble e a) = _
  simp only [assemble,map_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · exact F.extract_entry _ _ _
    · intro l _ h
      exact F.extract_other _ _ _ _ _ fun he => h (e.injective (congrArg Prod.snd he).symm)
    · simp
  · intro k _ h
    exact Finset.sum_eq_zero fun l _ => F.extract_other _ _ _ _ _ fun he =>
      h (e.injective (congrArg Prod.fst he).symm)
  · simp

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem closed_matrixHom : IsClosedEmbedding (F.matrixHom e) := by
  let D : B → Matrix (Fin n) (Fin n) A := fun b i j => F.extract (e i) (e j) b
  have hD : Continuous D := continuous_matrix (fun _ _ => (F.extract _ _).continuous)
  have h : Function.LeftInverse D (F.matrixHom e) := fun a => Matrix.ext fun i j =>
    F.extract_matrixHom e i j a
  exact h.isClosedEmbedding hD (F.continuous_matrixHom e)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem matrixHom_single (i j : Fin n) (a : A) :
    F.matrixHom e (Matrix.single i j a) = F.includeEntry (e i) (e j) a := by
  change F.assemble e (Matrix.single i j a) = _
  unfold assemble
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ h
      simp [h.symm]
    · simp
  · intro k _ h
    simp [h.symm]
  · simp

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem range_mono {m : ℕ} (f : Fin m ↪ ι) (hef : Set.range e ⊆ Set.range f) :
    (F.matrixHom e).range ≤ (F.matrixHom f).range := by
  rintro _ ⟨a,rfl⟩
  change F.assemble e a ∈ (F.matrixHom f).range
  apply sum_mem
  intro i _
  apply sum_mem
  intro j _
  obtain ⟨k,hk⟩ := hef ⟨i,rfl⟩
  obtain ⟨l,hl⟩ := hef ⟨j,rfl⟩
  exact ⟨_,(F.matrixHom_single f k l (a i j)).trans (by rw [hk,hl])⟩

def coordinates : Set B := {x | ∃ i j a, F.includeEntry i j a = x}

def Spans : Prop := Dense (Submodule.span 𝕜 F.coordinates : Set B)

variable (p : ι) (s : Finset ι)

abbrev size := (insert p s).card

instance size_neZero : NeZero (size p s) := ⟨Finset.card_ne_zero.mpr ⟨p,Finset.mem_insert_self _ _⟩⟩

def enumerate : Fin (size p s) ≃ ↥(insert p s : Finset ι) :=
  let e := (insert p s).equivFin
  (Equiv.swap 0 (e ⟨p,Finset.mem_insert_self _ _⟩)).trans e.symm

def index : Fin (size p s) ↪ ι :=
  (enumerate p s).toEmbedding.trans (Function.Embedding.subtype _)

theorem index_zero : index p s 0 = p := by
  change ((enumerate p s) 0).val = p
  simp [enumerate]

theorem range_index : Set.range (index p s) = (insert p s : Finset ι) := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact (enumerate p s j).property
  · intro h
    obtain ⟨j,hj⟩ := (enumerate p s).surjective ⟨i,h⟩
    exact ⟨j,congrArg Subtype.val hj⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem range_index_mono : Monotone fun s => (F.matrixHom (index p s)).range := by
  intro s t h
  apply F.range_mono
  rw [range_index,range_index]
  exact Finset.coe_subset.mpr (Finset.insert_subset_insert p h)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem dense_matrixHom (hd : F.Spans) :
    Dense (⋃ s, ((F.matrixHom (index p s)).range : Set B)) := by
  apply Dense.mono _ hd
  intro x hx
  simp only [Set.mem_iUnion,SetLike.mem_coe]
  change x ∈ Submodule.span 𝕜 F.coordinates at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,a,rfl⟩ := hx
    let s : Finset ι := {i,j}
    have h (z : ι) (hz : z ∈ s) : z ∈ Set.range (index p s) := by
      rw [range_index]
      exact Finset.mem_insert_of_mem hz
    obtain ⟨k,hk⟩ := h i (by simp [s])
    obtain ⟨l,hl⟩ := h j (by simp [s])
    exact ⟨s,_,(F.matrixHom_single (index p s) k l a).trans (by rw [hk,hl])⟩
  | zero => exact ⟨∅,zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s ⊔ t,add_mem (F.range_index_mono p le_sup_left hs)
      (F.range_index_mono p le_sup_right ht)⟩
  | smul c x _ hx =>
    obtain ⟨s,hs⟩ := hx
    exact ⟨s, (F.matrixHom (index p s)).range.smul_mem c hs⟩

def exhaustion (hd : F.Spans) : NonUnitalKExhaustion 𝕜 (Finset ι) B
    (fun s => Matrix (Fin (size p s)) (Fin (size p s)) A) where
  embed s := F.matrixHom (index p s)
  isEmbedding s := (F.closed_matrixHom (index p s)).isEmbedding
  range_mono := F.range_index_mono p
  isClosed_range s := (F.closed_matrixHom (index p s)).isClosed_range
  dense_iUnion := F.dense_matrixHom p hd

def atCorner : A →ₙₐ[𝕜] B where
  toFun := F.includeEntry p p
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' a b := (F.mul _ _ _ a b).symm

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem continuous_atCorner : Continuous (F.atCorner p) := (F.includeEntry p p).continuous

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem matrixHom_comp_corner :
    (F.matrixHom (index p s)).comp (KTheory.corner (size p s)) = F.atCorner p := by
  apply NonUnitalAlgHom.ext
  intro a
  exact (F.matrixHom_single (index p s) 0 0 a).trans (by rw [index_zero]; rfl)

variable [CompleteSpace A] [CompleteSpace B] [BottData 𝕜] [NeZero (BottData.d 𝕜)] (hd : F.Spans)

local instance matrixComplete (n : ℕ) :
    @CompleteSpace (Matrix (Fin n) (Fin n) A)
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddGroup.toPseudoMetricSpace _
        ((@NonUnitalNormedRing.toNormedAddCommGroup _ Matrix.linftyOpNonUnitalNormedRing).toSeminormedAddCommGroup.toSeminormedAddGroup))) :=
  inferInstanceAs (@CompleteSpace (Matrix (Fin n) (Fin n) A) (Matrix.instUniformSpace _ _ _))

omit [CompleteSpace A] in
private theorem bijective_of_exhaustion {X : Type*} [SemilatticeSup X] [OrderBot X]
    {E : X → Type*} [∀ i, NonUnitalNormedRing (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, IsScalarTower 𝕜 (E i) (E i)] [∀ i, SMulCommClass 𝕜 (E i) (E i)]
    [∀ i, CompleteSpace (E i)]
    (D : NonUnitalKExhaustion 𝕜 X B E) (f : A →ₙₐ[𝕜] B) (hf : Continuous f)
    (c : ∀ i, A →ₙₐ[𝕜] E i) (hc : ∀ i, Continuous (c i))
    (he : ∀ i, (D.embed i).comp (c i) = f) (j : ℤ)
    (hb : ∀ i, Function.Bijective (nonUnitalKComparisonMap (c i) (hc i) j)) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) := by
  let k (s : X) := nonUnitalKComparisonMap (c s) (hc s) j
  have h (s : X) (x : NonUnitalK 𝕜 (I := A) j) :
      D.toAmbient j s (k s x) = nonUnitalKComparisonMap f hf j x :=
    by
      have h' := DFunLike.congr_fun ((nonUnitalKComparisonMap_comp j (c s) (D.embed s) (hc s)
        (D.isEmbedding s).continuous ((D.isEmbedding s).continuous.comp (hc s))).symm.trans
        (nonUnitalKComparisonMap_congr j (he s) ((D.isEmbedding s).continuous.comp (hc s)) hf)) x
      exact h'
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨s,hs,hz⟩ := D.exists_transitionK_eq_zero j ⊥ (k ⊥ x) ((h ⊥ x).trans hx)
    have e : (D.transition hs).comp (c ⊥) = c s := by
      apply NonUnitalAlgHom.ext
      intro a
      apply (D.isEmbedding s).injective
      exact (DFunLike.congr_fun (D.embed_comp_transition hs) (c ⊥ a)).trans
        (DFunLike.congr_fun ((he ⊥).trans (he s).symm) a)
    have hk : D.transitionK j ⊥ s hs (k ⊥ x) = k s x :=
      by
        have h' := DFunLike.congr_fun ((nonUnitalKComparisonMap_comp j (c ⊥) (D.transition hs) (hc ⊥)
          (D.continuous_transition hs) ((D.continuous_transition hs).comp (hc ⊥))).symm.trans
          (nonUnitalKComparisonMap_congr j e ((D.continuous_transition hs).comp (hc ⊥)) (hc s))) x
        exact h'
    exact (hb s).1
      ((hk.symm.trans hz).trans (map_zero (k s)).symm)
  · intro y
    obtain ⟨s,z,hz⟩ := D.exists_toAmbient_eq j y
    obtain ⟨x,hx⟩ := (hb s).2 z
    exact ⟨x,(h s x).symm.trans ((congrArg (D.toAmbient j s) hx).trans hz)⟩

include hd in
theorem atCorner_bijective (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (F.atCorner p) (F.continuous_atCorner p) j) := by
  exact bijective_of_exhaustion (F.exhaustion p hd) (F.atCorner p) (F.continuous_atCorner p)
    (fun s => KTheory.corner (𝕜 := 𝕜) (A := A) (size p s))
    (fun s => KTheory.continuous_corner (size p s)) (F.matrixHom_comp_corner p) j
    (fun s => KTheory.matrix_stability (𝕜 := 𝕜) (A := A) (size p s) j)

end MatrixFamily
end Bost.Criterion.Haar
