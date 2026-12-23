module

public import Bost.Analytic.NonUnitalKProduct

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open Topology

namespace Bost.Analytic

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def finConsHomeomorph {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (A i)] :
    (∀ i, A i) ≃ₜ A 0 × (∀ i : Fin n, A i.succ) where
  toFun x := (x 0, Fin.tail x)
  invFun x := Fin.cons x.1 x.2
  left_inv := Fin.cons_self_tail
  right_inv x := Prod.ext (Fin.cons_zero x.1 x.2) (Fin.tail_cons x.1 x.2)
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
  continuous_invFun := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · change Continuous fun x : A 0 × (∀ i : Fin n, A i.succ) => x.1
      exact continuous_fst
    · change Continuous fun x : A 0 × (∀ i : Fin n, A i.succ) => x.2 k
      exact (continuous_apply k).comp continuous_snd

def finConsNonUnitalAlgHom {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, NonUnitalNormedRing (A i)]
    [∀ i, NormedSpace 𝕜 (A i)] : (∀ i, A i) →ₙₐ[𝕜] A 0 × (∀ i : Fin n, A i.succ) where
  toFun x := (x 0, Fin.tail x)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem continuous_finConsNonUnitalAlgHom {n : ℕ} (A : Fin (n + 1) → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] :
    Continuous (finConsNonUnitalAlgHom (𝕜 := 𝕜) A) :=
  (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem isEmbedding_finConsNonUnitalAlgHom {n : ℕ} (A : Fin (n + 1) → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] :
    IsEmbedding (finConsNonUnitalAlgHom (𝕜 := 𝕜) A) :=
  Function.LeftInverse.isEmbedding
    (f := fun x : A 0 × (∀ i : Fin n, A i.succ) => (Fin.cons x.1 x.2 : ∀ i, A i))
    (fun x => Fin.cons_self_tail x) (finConsHomeomorph A).symm.continuous
    (continuous_finConsNonUnitalAlgHom A)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem surjective_finConsNonUnitalAlgHom {n : ℕ} (A : Fin (n + 1) → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] :
    Function.Surjective (finConsNonUnitalAlgHom (𝕜 := 𝕜) A) :=
  fun x => ⟨Fin.cons x.1 x.2, Prod.ext (Fin.cons_zero x.1 x.2) (Fin.tail_cons x.1 x.2)⟩

def finConsAddEquiv {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, AddCommGroup (A i)] :
    A 0 × (∀ i : Fin n, A i.succ) ≃+ (∀ i, A i) where
  toFun x := Fin.cons x.1 x.2
  invFun x := (x 0, Fin.tail x)
  left_inv x := Prod.ext (Fin.cons_zero x.1 x.2) (Fin.tail_cons x.1 x.2)
  right_inv := Fin.cons_self_tail
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Pi.add_apply, Prod.fst_add, Fin.cons_zero]
    · simp only [Pi.add_apply, Prod.snd_add, Fin.cons_succ]

theorem finConsAddEquiv_apply {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, AddCommGroup (A i)]
    (x : A 0 × (∀ i : Fin n, A i.succ)) : finConsAddEquiv A x = Fin.cons x.1 x.2 := rfl

theorem finConsAddEquiv_apply_zero {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, AddCommGroup (A i)]
    (x : A 0 × (∀ i : Fin n, A i.succ)) : finConsAddEquiv A x 0 = x.1 := by
  rw [finConsAddEquiv_apply, Fin.cons_zero]

theorem finConsAddEquiv_apply_succ {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, AddCommGroup (A i)]
    (x : A 0 × (∀ i : Fin n, A i.succ)) (k : Fin n) : finConsAddEquiv A x k.succ = x.2 k :=
  by rw [finConsAddEquiv_apply, Fin.cons_succ]

omit [NeZero (BottData.c 𝕜)] in
theorem nonUnitalKComparisonMap_apply_comp {A B D : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] (j : ℤ) (f : A →ₙₐ[𝕜] B) (g : B →ₙₐ[𝕜] D)
    (h : A →ₙₐ[𝕜] D) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hgf : ∀ a, g (f a) = h a) (x : NonUnitalK 𝕜 (I := A) j) :
    nonUnitalKComparisonMap g hg j (nonUnitalKComparisonMap f hf j x) =
      nonUnitalKComparisonMap h hh j x := by
  have he : g.comp f = h := NonUnitalAlgHom.ext hgf
  have hc := nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)
  have he' := nonUnitalKComparisonMap_congr j he (hg.comp hf) hh
  exact (DFunLike.congr_fun hc x).symm.trans (DFunLike.congr_fun he' x)

def nonUnitalPiEval {ι : Type*} (A : ι → Type*) [∀ i, NonUnitalNormedRing (A i)]
    [∀ i, NormedSpace 𝕜 (A i)] (i : ι) : (∀ i, A i) →ₙₐ[𝕜] A i where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

def nonUnitalKPiCoordinates (j : ℤ) {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)] :=
  AddMonoidHom.pi fun i => nonUnitalKComparisonMap (𝕜 := 𝕜) (nonUnitalPiEval A i)
    (continuous_apply i : Continuous fun p : (∀ i, A i) => p i) j

omit [NeZero (BottData.c 𝕜)] in
theorem nonUnitalKPiCoordinates_apply (j : ℤ) {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)]
    (x : NonUnitalK 𝕜 (I := ∀ i, A i) j) (i : ι) :
    nonUnitalKPiCoordinates (𝕜 := 𝕜) j A x i =
      nonUnitalKComparisonMap (E := ∀ i, A i) (R := A i) (nonUnitalPiEval (𝕜 := 𝕜) A i)
        (continuous_apply i : Continuous fun p : (∀ i, A i) => p i) j x := rfl

omit [NeZero (BottData.c 𝕜)] in
theorem nonUnitalKPiFinCoordinates_bijective (j : ℤ) (n : ℕ) (A : Fin n → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] [∀ i, CompleteSpace (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)] :
    Function.Bijective (nonUnitalKPiCoordinates (𝕜 := 𝕜) j A) := by
  induction n with
  | zero =>
    let : Subsingleton (∀ i, A i) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    let : Subsingleton (NonUnitalK 𝕜 (I := ∀ i, A i) j) := subsingleton_nonUnitalK_of_subsingleton j
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun x => ⟨(0 : NonUnitalK 𝕜 (I := ∀ i : Fin 0, A i) j), funext fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    have hf := continuous_finConsNonUnitalAlgHom (𝕜 := 𝕜) A
    have h1 := nonUnitalKComparisonMap_bijective (E := ∀ i, A i) (R := A 0 × ∀ i : Fin n, A i.succ)
      (finConsNonUnitalAlgHom (𝕜 := 𝕜) A)
      (isEmbedding_finConsNonUnitalAlgHom A) (surjective_finConsNonUnitalAlgHom A) hf j
    have h2 := nonUnitalKProdCoordinates_bijective (𝕜 := 𝕜) (A := A 0) (B := ∀ i : Fin n, A i.succ) j
    have h3 := Function.Bijective.prodMap (Function.bijective_id (α := NonUnitalK 𝕜 (I := A 0) j))
      (ih (fun i : Fin n => A i.succ))
    have h4 := (finConsAddEquiv (fun i => NonUnitalK 𝕜 (I := A i) j)).bijective
    have he : (⇑(finConsAddEquiv (fun i => NonUnitalK 𝕜 (I := A i) j)) ∘
        Prod.map id (nonUnitalKPiCoordinates (𝕜 := 𝕜) j fun i : Fin n => A i.succ) ∘
        nonUnitalKProdCoordinates (𝕜 := 𝕜) (A := A 0) (B := ∀ i : Fin n, A i.succ) j ∘
        nonUnitalKComparisonMap (E := ∀ i, A i) (R := A 0 × ∀ i : Fin n, A i.succ)
          (finConsNonUnitalAlgHom (𝕜 := 𝕜) A) hf j) =
        nonUnitalKPiCoordinates (𝕜 := 𝕜) j A := by
      funext x i
      refine Fin.cases ?_ (fun k => ?_) i
      · have hp : Continuous (nonUnitalProdFst (𝕜 := 𝕜) (A := A 0) (B := ∀ i : Fin n, A i.succ)) :=
          continuous_fst
        simp only [Function.comp_apply]
        rw [finConsAddEquiv_apply_zero, Prod.map_fst, id_eq, nonUnitalKProdCoordinates_fst,
          nonUnitalKPiCoordinates_apply]
        exact nonUnitalKComparisonMap_apply_comp j (finConsNonUnitalAlgHom (𝕜 := 𝕜) A)
          (nonUnitalProdFst (𝕜 := 𝕜) (A := A 0) (B := ∀ i : Fin n, A i.succ))
          (nonUnitalPiEval (𝕜 := 𝕜) A 0) hf hp (continuous_apply 0) (fun _ => rfl) x
      · have hq : Continuous (nonUnitalProdSnd (𝕜 := 𝕜) (A := A 0) (B := ∀ i : Fin n, A i.succ)) :=
          continuous_snd
        have hp : Continuous (nonUnitalPiEval (𝕜 := 𝕜) (fun i : Fin n => A i.succ) k) := continuous_apply k
        simp only [Function.comp_apply]
        rw [finConsAddEquiv_apply_succ, Prod.map_snd, nonUnitalKPiCoordinates_apply,
          nonUnitalKProdCoordinates_snd, nonUnitalKPiCoordinates_apply,
          nonUnitalKComparisonMap_apply_comp j (finConsNonUnitalAlgHom (𝕜 := 𝕜) A)
            (nonUnitalProdSnd (𝕜 := 𝕜) (A := A 0) (B := ∀ i : Fin n, A i.succ))
            ((nonUnitalProdSnd (𝕜 := 𝕜) (A := A 0) (B := ∀ i : Fin n, A i.succ)).comp
              (finConsNonUnitalAlgHom (𝕜 := 𝕜) A)) hf hq (hq.comp hf) (fun _ => rfl) x]
        exact nonUnitalKComparisonMap_apply_comp j
          ((nonUnitalProdSnd (𝕜 := 𝕜) (A := A 0) (B := ∀ i : Fin n, A i.succ)).comp
            (finConsNonUnitalAlgHom (𝕜 := 𝕜) A))
          (nonUnitalPiEval (𝕜 := 𝕜) (fun i : Fin n => A i.succ) k)
          (nonUnitalPiEval (𝕜 := 𝕜) A k.succ) (hq.comp hf) hp (continuous_apply k.succ) (fun _ => rfl) x
    rw [← he]
    exact h4.comp (h3.comp (h2.comp h1))

def piReindexNonUnitalAlgHom {ι κ : Type*} (e : κ ≃ ι) (A : ι → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] :
    (∀ i, A i) →ₙₐ[𝕜] (∀ k, A (e k)) where
  toFun x k := x (e k)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem continuous_piReindexNonUnitalAlgHom {ι κ : Type*} (e : κ ≃ ι) (A : ι → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] :
    Continuous (piReindexNonUnitalAlgHom (𝕜 := 𝕜) e A) :=
  continuous_pi fun k => continuous_apply (e k)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem leftInverse_piReindexNonUnitalAlgHom {ι κ : Type*} (e : κ ≃ ι) (A : ι → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] :
    Function.LeftInverse (Homeomorph.piCongrLeft (Y := A) e) (piReindexNonUnitalAlgHom (𝕜 := 𝕜) e A) :=
  fun x => funext fun i => by
    obtain ⟨k, rfl⟩ := e.surjective i
    exact Equiv.piCongrLeft_apply_apply (P := A) e (fun k => x (e k)) k

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem isEmbedding_piReindexNonUnitalAlgHom {ι κ : Type*} (e : κ ≃ ι) (A : ι → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] :
    IsEmbedding (piReindexNonUnitalAlgHom (𝕜 := 𝕜) e A) :=
  Function.LeftInverse.isEmbedding (leftInverse_piReindexNonUnitalAlgHom e A)
    (Homeomorph.piCongrLeft (Y := A) e).continuous (continuous_piReindexNonUnitalAlgHom e A)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem surjective_piReindexNonUnitalAlgHom {ι κ : Type*} (e : κ ≃ ι) (A : ι → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] :
    Function.Surjective (piReindexNonUnitalAlgHom (𝕜 := 𝕜) e A) :=
  fun y => ⟨Homeomorph.piCongrLeft (Y := A) e y, funext fun k =>
    Equiv.piCongrLeft_apply_apply (P := A) e y k⟩

private theorem bijective_of_reindex {X Y : Type*} {ι κ : Type*} {W : ι → Type*}
    (e : κ ≃ ι) (f : X → Y) (g : Y → ∀ k, W (e k)) (p : X → ∀ i, W i)
    (hf : Function.Bijective f) (hg : Function.Bijective g)
    (he : ∀ x k, g (f x) k = p x (e k)) : Function.Bijective p := by
  have eq : (⇑(Equiv.piCongrLeft W e) ∘ g ∘ f) = p := by
    funext x i
    obtain ⟨k, rfl⟩ := e.surjective i
    simp only [Function.comp_apply, Equiv.piCongrLeft_apply_apply]
    exact he x k
  rw [← eq]
  exact (Equiv.piCongrLeft W e).bijective.comp (hg.comp hf)

omit [NeZero (BottData.c 𝕜)] in
theorem nonUnitalKPiCoordinates_bijective (j : ℤ) {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)] [∀ i, CompleteSpace (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)] :
    Function.Bijective (nonUnitalKPiCoordinates (𝕜 := 𝕜) j A) := by
  have hf := continuous_piReindexNonUnitalAlgHom (𝕜 := 𝕜) (Fintype.equivFin ι).symm A
  have h1 := nonUnitalKComparisonMap_bijective (E := ∀ i, A i)
    (R := ∀ k, A ((Fintype.equivFin ι).symm k))
    (piReindexNonUnitalAlgHom (𝕜 := 𝕜) (Fintype.equivFin ι).symm A)
    (isEmbedding_piReindexNonUnitalAlgHom _ A) (surjective_piReindexNonUnitalAlgHom _ A) hf j
  have h2 := nonUnitalKPiFinCoordinates_bijective (𝕜 := 𝕜) j (Fintype.card ι)
    (fun k => A ((Fintype.equivFin ι).symm k))
  let f := ⇑(nonUnitalKComparisonMap (E := ∀ i, A i)
    (R := ∀ k, A ((Fintype.equivFin ι).symm k))
    (piReindexNonUnitalAlgHom (𝕜 := 𝕜) (Fintype.equivFin ι).symm A) hf j)
  let g := ⇑(nonUnitalKPiCoordinates (𝕜 := 𝕜) j (fun k => A ((Fintype.equivFin ι).symm k)))
  let p := ⇑(nonUnitalKPiCoordinates (𝕜 := 𝕜) j A)
  let e := (Fintype.equivFin ι).symm
  have hKey := @bijective_of_reindex
    (NonUnitalK 𝕜 (I := ∀ i, A i) j)
    (NonUnitalK 𝕜 (I := ∀ k, A ((Fintype.equivFin ι).symm k)) j)
    ι (Fin (Fintype.card ι)) (fun i => NonUnitalK 𝕜 (I := A i) j)
  refine hKey e f g p h1 h2 ?_
  intro x k
  have hp : Continuous (nonUnitalPiEval (𝕜 := 𝕜) (fun k => A ((Fintype.equivFin ι).symm k)) k) :=
    continuous_apply k
  have hEval := nonUnitalKComparisonMap_apply_comp j
    (piReindexNonUnitalAlgHom (𝕜 := 𝕜) (Fintype.equivFin ι).symm A)
    (nonUnitalPiEval (𝕜 := 𝕜) (fun k => A ((Fintype.equivFin ι).symm k)) k)
    (nonUnitalPiEval (𝕜 := 𝕜) A ((Fintype.equivFin ι).symm k)) hf hp
    (continuous_apply ((Fintype.equivFin ι).symm k)) (fun _ => rfl)
  exact hEval x

end Bost.Analytic
