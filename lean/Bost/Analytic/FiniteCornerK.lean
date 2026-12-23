module

public import Bost.Analytic.FiniteCornerApproximation
public import Bost.TopK.Cubes
public import Bost.TopK.Map

@[expose] public section

noncomputable section

open scoped Classical Matrix.Norms.Operator unitInterval Topology Topology.Homotopy
open Set Bost.TopK Bost.Spec GenLoop

namespace Bost.Analytic

variable {𝕜 : Type} {Y A B : Type*} [RCLike 𝕜]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]
  {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]
  (S : Finset Y → Subalgebra 𝕜 A) (hS : Monotone S)

omit [CompleteSpace A] in
include hS in
theorem dense_matrixCorners {n : Type*} [Fintype n] [DecidableEq n]
    (hDense : Dense (⋃ D : Finset Y, (S D : Set A))) :
    Dense (⋃ D : Finset Y, ↑((S D).matrix (n := n)) : Set (Matrix n n A)) := by
  have hd : Dense (Set.pi univ (fun _ : n => Set.pi univ (fun _ : n =>
      ⋃ D : Finset Y, (S D : Set A)))) := dense_pi univ (fun _ _ => dense_pi univ (fun _ _ => hDense))
  apply hd.mono
  intro m hm
  have hs (i j : n) : ∃ D, m i j ∈ S D := mem_iUnion.mp
    ((mem_pi.mp ((mem_pi.mp hm) i (mem_univ _))) j (mem_univ _))
  choose L hL using hs
  let D := Finset.univ.biUnion (fun i : n => Finset.univ.biUnion (L i))
  exact mem_iUnion.mpr ⟨D, fun i j => hS (fun x hx => Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩⟩) (hL i j)⟩

omit [CompleteSpace A] in
private theorem isClosed_matrixCorner (S₀ : Subalgebra 𝕜 A) (h₀ : IsClosed (S₀ : Set A))
    (n : Type*) [Fintype n] [DecidableEq n] : IsClosed (↑(S₀.matrix (n := n)) : Set (Matrix n n A)) := by
  rw [show (↑(S₀.matrix (n := n)) : Set (Matrix n n A)) =
      ⋂ i : n, ⋂ j : n, (fun x : Matrix n n A => x i j) ⁻¹' (S₀ : Set A) by
      ext x
      simp only [mem_iInter, mem_preimage]
      rfl]
  exact isClosed_iInter fun i => isClosed_iInter fun j => h₀.preimage (continuous_id.matrix_elem i j)

omit [CompleteSpace A] in
private theorem reference_mem_matrixCorner (S₀ : Subalgebra 𝕜 A) :
    (reference A ι).val ∈ S₀.matrix := by
  intro i j
  rcases i <;> rcases j <;> simp [Bost.TopK.reference, base, Matrix.one_apply]
  split <;> simp

private theorem closed_cubeBoundary : IsClosed (Cube.boundary N) := by
  have h : Cube.boundary N = ⋃ i : N, (fun u : N → I => u i) ⁻¹' ({0, 1} : Set I) := by
    ext u
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

include hS in
private theorem exists_cubeInCorner (hClosed : ∀ D, IsClosed (S D : Set A))
    (hDense : Dense (⋃ D : Finset Y, (S D : Set A))) (p : Cubes A ι N) :
    ∃ (D : Finset Y) (q : Cubes A ι N), GenLoop.Homotopic p q ∧
      ∀ x, (q x).val ∈ (S D).matrix := by
  let ref := (reference A ι).val
  obtain ⟨D, q, H, _, hq, hqD, hqI, hH, hHI, h₀, h₁, hE⟩ :=
    exists_finiteCornerIdempotentApproximation (fun D => (S D).matrix (n := ι ⊕ ι))
      (fun _ _ h p hp i j => hS h (show p i j ∈ _ from hp i j))
      (fun D => isClosed_matrixCorner (S D) (hClosed D) _)
      (dense_matrixCorners S hS hDense) p.val.continuous.subtype_val
      (q₀ := fun _ => ref) continuous_const (fun x => (p x).property)
      closed_cubeBoundary ∅ (fun _ => reference_mem_matrixCorner _)
      (fun x hx => (congrArg Subtype.val (p.property x hx)).symm)
  let q' : Cubes A ι N := ⟨⟨fun x => ⟨q x, hqI x⟩, hq.subtype_mk _⟩, fun x hx =>
    Subtype.ext ((h₁ x).symm.trans ((hE 1 x hx).trans (congrArg Subtype.val (p.property x hx))))⟩
  exact ⟨D, q', post_hom (fun w => ⟨H w, hHI w⟩) (hH.subtype_mk _)
    (fun x => Subtype.ext (h₀ x)) (fun x => Subtype.ext (h₁ x))
    (fun t x hx => Subtype.ext ((hE t x hx).trans (congrArg Subtype.val (p.property x hx)))), hqD⟩

include hS in
theorem exists_homotopyInFiniteCorner (hClosed : ∀ D, IsClosed (S D : Set A))
    (hDense : Dense (⋃ D : Finset Y, (S D : Set A))) (p q : Cubes A ι N)
    (h : GenLoop.Homotopic p q) (D₀ : Finset Y)
    (hpD : ∀ x, (p x).val ∈ (S D₀).matrix) (hqD : ∀ x, (q x).val ∈ (S D₀).matrix) :
    ∃ (D : Finset Y) (H : p.val.HomotopyRel q.val (Cube.boundary N)), D₀ ⊆ D ∧
      ∀ w, (H w).val ∈ (S D).matrix := by
  obtain ⟨H⟩ := h
  let U := (S D₀).matrix (n := ι ⊕ ι)
  let V (w : I × (N → I)) : Matrix (ι ⊕ ι) (ι ⊕ ι) A :=
    (p w.2).val + algebraMap ℝ 𝕜 (w.1 : ℝ) • ((q w.2).val - (p w.2).val)
  let E : Set (I × (N → I)) := Prod.fst ⁻¹' ({0, 1} : Set I) ∪ Prod.snd ⁻¹' Cube.boundary N
  have hE : IsClosed E := ((isClosed_singleton.union isClosed_singleton).preimage continuous_fst).union
    (closed_cubeBoundary.preimage continuous_snd)
  have hV : Continuous V :=
    (p.val.continuous.subtype_val.comp continuous_snd).add
      (((algebraMap_isometry ℝ 𝕜).continuous.comp continuous_subtype_val).comp continuous_fst |>.smul
        ((q.val.continuous.subtype_val.sub p.val.continuous.subtype_val).comp continuous_snd))
  have hVD (w : I × (N → I)) : V w ∈ U :=
    U.add_mem (hpD w.2) (U.smul_mem (U.sub_mem (hqD w.2) (hpD w.2)) _)
  have hVE : EqOn V (fun w => (H w).val) E := by
    rintro ⟨t, x⟩ (ht | hx)
    · rcases (show t = 0 ∨ t = 1 from by simpa using ht) with rfl | rfl
      · change V (0, x) = (H (0, x)).val
        rw [H.apply_zero]
        simp [V]
      · change V (1, x) = (H (1, x)).val
        rw [H.apply_one]
        simp [V]
    · change x ∈ Cube.boundary N at hx
      have hqₚ : (q x).val = (p x).val :=
        congrArg Subtype.val ((q.property x hx).trans (p.property x hx).symm)
      have hH : H (t, x) = p x := H.prop' t x hx
      change (p x).val + algebraMap ℝ 𝕜 (t : ℝ) • ((q x).val - (p x).val) = (H (t,x)).val
      rw [hH, hqₚ, sub_self, smul_zero, add_zero]
  obtain ⟨D, H', _, hD, hH', hH'D, hHi, _, _, _, h₁, hfix⟩ :=
    exists_finiteCornerIdempotentApproximation (fun D => (S D).matrix (n := ι ⊕ ι))
      (fun _ _ h a ha i j => hS h (ha i j))
      (fun D => isClosed_matrixCorner (S D) (hClosed D) _)
      (dense_matrixCorners S hS hDense) H.continuous.subtype_val hV (fun w => (H w).property) hE D₀ hVD hVE
  have hend (w : I × (N → I)) (hw : w ∈ E) : H' w = (H w).val :=
    (h₁ w).symm.trans (hfix 1 w hw)
  refine ⟨D, ⟨⟨⟨fun w => ⟨H' w, hHi w⟩, hH'.subtype_mk _⟩, ?_, ?_⟩, ?_⟩, hD, hH'D⟩
  · intro x
    exact Subtype.ext ((hend (0, x) (Or.inl (by simp))).trans (congrArg Subtype.val (H.apply_zero x)))
  · intro x
    exact Subtype.ext ((hend (1, x) (Or.inl (by simp))).trans (congrArg Subtype.val (H.apply_one x)))
  · intro t x hx
    exact Subtype.ext ((hend (t, x) (Or.inr hx)).trans (congrArg Subtype.val (H.prop' t x hx)))

variable (f : A →A[𝕜] B) (hf : Function.Injective f)
  (hCorner : ∀ D, Topology.IsEmbedding (fun a : S D => f a.val))

private def mapCube (p : Cubes A ι N) : Cubes B ι N :=
  Bost.Spec.post (onProj f) (onProj_continuous f) (onProj_ref f) p

omit [CompleteSpace A] [CompleteSpace B] in
include hCorner in
private theorem exists_liftCornerFamily {X : Type*} [TopologicalSpace X]
    {n : Type*} {D : Finset Y} {p : X → Matrix n n B} (hp : Continuous p)
    (hD : ∀ x i j, p x i j ∈ (S D).map f.toAlgHom) :
    ∃ q : X → Matrix n n A, Continuous q ∧ ∀ x, (q x).map f = p x := by
  have he (x : X) (i j : n) : ∃ a : S D, f a.val = p x i j := by
    obtain ⟨a, ha, hm⟩ := hD x i j
    exact ⟨⟨a, ha⟩, hm⟩
  choose q hq using he
  have hqC (i j : n) : Continuous fun x => q x i j :=
    (hCorner D).continuous_iff.mpr (by simpa only [Function.comp_def, hq] using hp.matrix_elem i j)
  exact ⟨fun x i j => (q x i j).val, continuous_matrix fun i j =>
    continuous_subtype_val.comp (hqC i j), fun x => Matrix.ext fun i j => hq x i j⟩

omit [CompleteSpace A] [CompleteSpace B] in
include hf in
private theorem map_cornerIdempotent {n : Type*} [Fintype n] [DecidableEq n]
    {p : Matrix n n A} {q : Matrix n n B} (h : p.map f = q) (hq : q * q = q) : p * p = p := by
  apply Matrix.ext
  intro i j
  apply hf
  have e : (p * p).map f = p.map f :=
    (map_mul (f.toAlgHom.toRingHom.mapMatrix) p p).trans (by
      change p.map f * p.map f = p.map f
      rw [h, hq])
  exact congrFun (congrFun e i) j

omit [CompleteSpace A] [CompleteSpace B] in
include hf in
private theorem map_cornerMatrix_injective {n : Type*} :
    Function.Injective (fun p : Matrix n n A => p.map f) := by
  intro p q h
  exact Matrix.ext fun i j => hf (congrFun (congrFun h i) j)

variable (hClosed : ∀ D, IsClosed (S D : Set A))
  (hDense : Dense (⋃ D : Finset Y, (S D : Set A)))
  (hClosed' : ∀ D, IsClosed ((S D).map f.toAlgHom : Set B))
  (hDense' : Dense (⋃ D : Finset Y, ((S D).map f.toAlgHom : Set B)))

omit [CompleteSpace A] [CompleteSpace B] in
include hS in
private theorem monotone_mapped_corners : Monotone (fun D => (S D).map f.toAlgHom) := by
  intro D E h b hb
  obtain ⟨a, ha, hab⟩ := hb
  exact ⟨a, hS h ha, hab⟩

omit [CompleteSpace A] in
include hS hf hCorner hClosed' hDense' in
private theorem mapCube_surjective_up_to_homotopy (p : Cubes B ι N) :
    ∃ q : Cubes A ι N, GenLoop.Homotopic (mapCube f q) p := by
  obtain ⟨D, p', hHom, hp'D⟩ := exists_cubeInCorner (fun D => (S D).map f.toAlgHom)
    (monotone_mapped_corners S hS f) hClosed' hDense' p
  obtain ⟨q, hq, hqP⟩ := exists_liftCornerFamily S f hCorner p'.val.continuous.subtype_val hp'D
  have hqI (x : N → I) : q x * q x = q x := map_cornerIdempotent f hf (hqP x) (p' x).property
  let q' : Cubes A ι N := ⟨⟨fun x => ⟨q x, hqI x⟩, hq.subtype_mk _⟩, fun x hx => by
    apply Subtype.ext
    apply map_cornerMatrix_injective f hf
    exact (hqP x).trans ((congrArg Subtype.val (p'.property x hx)).trans (onBase f).symm)⟩
  have hEq : mapCube f q' = p' := GenLoop.ext _ _ fun x => Subtype.ext (hqP x)
  refine ⟨q', ?_⟩
  rw [hEq]
  exact ⟨hHom.some.symm⟩

include hS hf hCorner hClosed hDense hClosed' hDense' in
private theorem mapCube_homotopic_imp {p q : Cubes A ι N}
    (h : GenLoop.Homotopic (mapCube f p) (mapCube f q)) : GenLoop.Homotopic p q := by
  obtain ⟨D₁, p', hp, hpD⟩ := exists_cubeInCorner S hS hClosed hDense p
  obtain ⟨D₂, q', hq, hqD⟩ := exists_cubeInCorner S hS hClosed hDense q
  have push {l r : Cubes A ι N} (h : GenLoop.Homotopic l r) :
      GenLoop.Homotopic (mapCube f l) (mapCube f r) :=
    post_congr (onProj f) (onProj_continuous f) (onProj_ref f) h
  let P := mapCube f p'
  let Q := mapCube f q'
  let H := (((push hp).some.symm.trans h.some).trans (push hq).some)
  let V (w : I × (N → I)) : Matrix (ι ⊕ ι) (ι ⊕ ι) B :=
    (P w.2).val + algebraMap ℝ 𝕜 (w.1 : ℝ) • ((Q w.2).val - (P w.2).val)
  let E : Set (I × (N → I)) :=
    Prod.fst ⁻¹' ({0, 1} : Set I) ∪ Prod.snd ⁻¹' Cube.boundary N
  have hE : IsClosed E := ((isClosed_singleton.union isClosed_singleton).preimage continuous_fst).union
    (closed_cubeBoundary.preimage continuous_snd)
  have hV : Continuous V :=
    (P.val.continuous.subtype_val.comp continuous_snd).add
      (((algebraMap_isometry ℝ 𝕜).continuous.comp continuous_subtype_val).comp continuous_fst |>.smul
        ((Q.val.continuous.subtype_val.sub P.val.continuous.subtype_val).comp continuous_snd))
  have hVmem (w : I × (N → I)) : V w ∈ ((S (D₁ ∪ D₂)).map f.toAlgHom).matrix := by
    let U := ((S (D₁ ∪ D₂)).map f.toAlgHom).matrix (n := ι ⊕ ι)
    have hP : (P w.2).val ∈ U := fun i j => ⟨(p' w.2).val i j,
      hS Finset.subset_union_left (hpD w.2 i j), rfl⟩
    have hQ : (Q w.2).val ∈ U := fun i j => ⟨(q' w.2).val i j,
      hS Finset.subset_union_right (hqD w.2 i j), rfl⟩
    exact U.add_mem hP (U.smul_mem (U.sub_mem hQ hP) _)
  have hVE : EqOn V (fun w => (H w).val) E := by
    rintro ⟨t,x⟩ (ht | hx)
    · rcases (show t = 0 ∨ t = 1 from by simpa using ht) with rfl | rfl
      · change V (0, x) = (H (0, x)).val
        rw [H.apply_zero]
        simp [V, P]
      · change V (1, x) = (H (1, x)).val
        rw [H.apply_one]
        simp [V, Q]
    · change x ∈ Cube.boundary N at hx
      have he : H (t, x) = P x := H.prop' t x hx
      have hQP : (Q x).val = (P x).val :=
        congrArg Subtype.val ((Q.property x hx).trans (P.property x hx).symm)
      change (P x).val + algebraMap ℝ 𝕜 (t : ℝ) • ((Q x).val - (P x).val) = (H (t, x)).val
      rw [he, hQP, sub_self, smul_zero, add_zero]
  obtain ⟨D, Q', _, _, hQ', hQ'D, hQ'I, _, _, _, h₁, hfix⟩ :=
    exists_finiteCornerIdempotentApproximation (fun D => ((S D).map f.toAlgHom).matrix (n := ι ⊕ ι))
      (fun _ _ h a ha i j => monotone_mapped_corners S hS f h (ha i j))
      (fun D => isClosed_matrixCorner ((S D).map f.toAlgHom) (hClosed' D) _)
      (dense_matrixCorners (fun D => (S D).map f.toAlgHom) (monotone_mapped_corners S hS f) hDense')
      H.continuous.subtype_val hV (fun w => (H w).property) hE (D₁ ∪ D₂) hVmem hVE
  have hEnds (w : I × (N → I)) (hw : w ∈ E) : Q' w = (H w).val :=
    (h₁ w).symm.trans (hfix 1 w hw)
  obtain ⟨K, hK, hKQ⟩ := exists_liftCornerFamily S f hCorner hQ' hQ'D
  have hKi (w : I × (N → I)) : K w * K w = K w := map_cornerIdempotent f hf (hKQ w) (hQ'I w)
  have hMiddle : GenLoop.Homotopic p' q' := by
    refine post_hom (fun w => ⟨K w, hKi w⟩) (hK.subtype_mk _) ?_ ?_ ?_
    · intro x
      apply Subtype.ext
      apply map_cornerMatrix_injective f hf
      exact (hKQ (0, x)).trans ((hEnds (0, x) (Or.inl (by simp))).trans
        (congrArg Subtype.val (H.apply_zero x)))
    · intro x
      apply Subtype.ext
      apply map_cornerMatrix_injective f hf
      exact (hKQ (1, x)).trans ((hEnds (1, x) (Or.inl (by simp))).trans
        (congrArg Subtype.val (H.apply_one x)))
    · intro t x hx
      apply Subtype.ext
      apply map_cornerMatrix_injective f hf
      have he : H (t, x) = P x := H.prop' t x hx
      exact (hKQ (t, x)).trans ((hEnds (t, x) (Or.inr hx)).trans
        ((congrArg Subtype.val (he.trans (P.property x hx))).trans (onBase f).symm))
  exact ⟨(hp.some.trans hMiddle.some).trans hq.some.symm⟩

section Periodic

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

omit [NeZero (BottData.d 𝕜)] in
include hS hf hCorner hClosed hDense hClosed' hDense' in
theorem onStage_bijective_of_finiteCorners (j : ℤ) (a : ℕ) :
    Function.Bijective (onStage f j a) := by
  constructor
  · intro x y h
    obtain ⟨p, rfl⟩ := represents x
    obtain ⟨q, rfl⟩ := represents y
    rw [onStage_element, onStage_element] at h
    exact (element_eq _ _).mpr (mapCube_homotopic_imp S hS f hf hCorner hClosed hDense hClosed' hDense'
      ((element_eq _ _).mp h))
  · intro y
    obtain ⟨p, rfl⟩ := represents y
    obtain ⟨q, hq⟩ := mapCube_surjective_up_to_homotopy S hS f hf hCorner hClosed' hDense' p
    exact ⟨element q, (onStage_element f q).trans ((element_eq _ _).mpr hq)⟩

include hS hf hCorner hClosed hDense hClosed' hDense' in
theorem map_bijective_of_finiteCorners (j : ℤ) : Function.Bijective (TopK.map f j) := by
  let e (a : ℕ) : Stage 𝕜 A j a ≃+ Stage 𝕜 B j a := AddEquiv.ofBijective (onStage f j a)
    (onStage_bijective_of_finiteCorners S hS f hf hCorner hClosed hDense hClosed' hDense' j a)
  have he (a : ℕ) (x : Stage 𝕜 A j a) : e a x = onStage f j a x := rfl
  have hc (a b : ℕ) (hab : a ≤ b) (x : Stage 𝕜 B j a) :
      (e b).symm (transition 𝕜 B j a b hab x) = transition 𝕜 A j a b hab ((e a).symm x) := by
    apply (e b).injective
    rw [AddEquiv.apply_symm_apply, he, onStage_transition, ← he, AddEquiv.apply_symm_apply]
  let g : K 𝕜 B j →+ K 𝕜 A j := AddCommGroup.DirectLimit.map (fun a => (e a).symm.toAddMonoidHom)
    (fun a b hab => AddMonoidHom.ext (hc a b hab))
  have hg (a : ℕ) (x : Stage 𝕜 B j a) :
      g (AddCommGroup.DirectLimit.of _ _ a x) = AddCommGroup.DirectLimit.of _ _ a ((e a).symm x) :=
    AddCommGroup.DirectLimit.map_apply_of _ _ x
  have hgf : Function.LeftInverse g (TopK.map f j) := by
    intro x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih a y =>
      change g ((TopK.map f j) (AddCommGroup.DirectLimit.of _ _ a y)) = _
      unfold TopK.map
      rw [AddCommGroup.DirectLimit.map_apply_of, hg, ← he, AddEquiv.symm_apply_apply]
  have hfg : Function.RightInverse g (TopK.map f j) := by
    intro x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih a y =>
      change (TopK.map f j) (g (AddCommGroup.DirectLimit.of _ _ a y)) = _
      unfold TopK.map
      rw [hg, AddCommGroup.DirectLimit.map_apply_of, ← he, AddEquiv.apply_symm_apply]
  exact ⟨hgf.injective, hfg.surjective⟩

end Periodic

section DenseFamily

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

omit [CompleteSpace A] [CompleteSpace B] in
omit [NeZero (BottData.d 𝕜)] in
theorem exists_liftFamily_of_mem_range {j : ℤ} {a : ℕ} (f : A →A[𝕜] B)
    (hf : Topology.IsEmbedding f) (p : Family 𝕜 B j a)
    (hp : ∀ z i k, (p z).val i k ∈ range f) :
    ∃ q : Family 𝕜 A j a, onFamily f q = p := by
  let T : Finset Unit → Subalgebra 𝕜 A := fun _ => ⊤
  have hT (z : axis 𝕜 j (a + 1) → I) (i k) :
      (p z).val i k ∈ (T ∅).map f.toAlgHom := by
    obtain ⟨v,hv⟩ := hp z i k
    exact ⟨v,show v ∈ (⊤ : Subalgebra 𝕜 A) from Set.mem_univ v,hv⟩
  obtain ⟨q,hq,hqp⟩ := exists_liftCornerFamily T f (D := ∅)
    (fun _ => hf.comp Topology.IsEmbedding.subtypeVal) p.val.continuous.subtype_val hT
  let q' : Family 𝕜 A j a :=
    ⟨⟨fun z => ⟨q z,map_cornerIdempotent f hf.injective (hqp z) (p z).property⟩,hq.subtype_mk _⟩,
      fun z hz => by
        apply Subtype.ext
        apply map_cornerMatrix_injective f hf.injective
        exact (hqp z).trans ((congrArg Subtype.val (p.property z hz)).trans (onBase f).symm)⟩
  exact ⟨q', GenLoop.ext _ _ fun z => Subtype.ext (hqp z)⟩

include hS in
theorem exists_map_eq_of_finiteCorners
    (E : Finset Y → Type*) [∀ D, NormedRing (E D)] [∀ D, NormedAlgebra 𝕜 (E D)]
    [∀ D, CompleteSpace (E D)] (φ : ∀ D, E D →A[𝕜] A) (hφ : ∀ D, Topology.IsEmbedding (φ D))
    (hImage : ∀ D, (S D : Set A) ⊆ range (φ D))
    (hClosed : ∀ D, IsClosed (S D : Set A)) (hDense : Dense (⋃ D : Finset Y, (S D : Set A)))
    (j : ℤ) (x : K 𝕜 A j) : ∃ (D : Finset Y) (y : K 𝕜 (E D) j), TopK.map (φ D) j y = x := by
  obtain ⟨a, p, rfl⟩ := exists_family x
  obtain ⟨D, p', hp', hS'⟩ := exists_cubeInCorner S hS hClosed hDense p
  obtain ⟨q',he⟩ := exists_liftFamily_of_mem_range (φ D) (hφ D) p'
    (fun z i k => hImage D (hS' z i k))
  refine ⟨D, classOf q', ?_⟩
  rw [map_classOf, he]
  exact congrArg (AddCommGroup.DirectLimit.of _ _ a) ((element_eq _ _).mpr ⟨hp'.some.symm⟩)

end DenseFamily

end Bost.Analytic
