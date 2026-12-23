module

public import Definitions.Analytic.NonUnitalComparison
public import Definitions.TopK.SizedMap

@[expose] public section

noncomputable section

open scoped Classical Topology.Homotopy

open Bost.TopK Bost.Spec Bost.Telescope

namespace Bost.Analytic

universe u

variable {𝕜 : Type} {A : Type u} [RCLike 𝕜] [BottData 𝕜]

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

variable [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

def idealIdempotentProjection (p : A) (hp : p * p = p) : Proj (BanachUnitization 𝕜 A) (Fin 1) :=
  let m : Matrix (Fin 1) (Fin 1) (BanachUnitization 𝕜 A) := Matrix.of (fun _ _ => includeIdeal 𝕜 p)
  have hm : m * m = m := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    change includeIdeal 𝕜 p * includeIdeal 𝕜 p = includeIdeal 𝕜 p
    rw [← map_mul, hp]
  ⟨Matrix.fromBlocks 1 0 0 m, by simp [Matrix.fromBlocks_multiply, hm]⟩

def idealIdempotentCube (p : A) (hp : p * p = p) : Cubes (BanachUnitization 𝕜 A) (Fin 1) (axis 𝕜 0 0) :=
  ⟨ContinuousMap.const _ (idealIdempotentProjection p hp), fun _ ⟨i, _⟩ => Fin.elim0 i⟩

def idealIdempotentKZero (p : A) (hp : p * p = p) : NonUnitalK 𝕜 (I := A) 0 :=
  ⟨classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp (idealIdempotentCube p hp)), by
    have mapCubesPlace {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
        {U : Type u} {V : Type} [NormedRing U] [NormedRing V] [NormedAlgebra 𝕜 U] [NormedAlgebra 𝕜 V]
        {ι α κ N : Type} [Fintype ι] [Fintype α] [Fintype κ]
        [DecidableEq ι] [DecidableEq α] [DecidableEq κ]
        (f : U →A[𝕜] V) (e : ι ⊕ α ≃ κ) (p : Cubes U ι N) :
        onCubes f (Cubes.place e p) = Cubes.place e (onCubes f p) := by
      apply GenLoop.ext
      intro x
      change relabel e (onProj f (blockSum (p x) (reference U α))) =
        relabel e (blockSum (onProj f (p x)) (reference V α))
      apply congrArg (relabel e)
      have hb : onProj f (blockSum (p x) (reference U α)) =
          blockSum (onProj f (p x)) (onProj f (reference U α)) := by
        apply Subtype.ext
        apply Matrix.ext
        rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;>
          first | rfl | exact _root_.map_zero f
      rw [hb]
      exact congrArg (blockSum (onProj f (p x))) (onProjMap (ι := α) f).property.1

    have mapCubesSusp {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
        {U : Type u} {V : Type} [NormedRing U] [NormedRing V] [NormedAlgebra 𝕜 U] [NormedAlgebra 𝕜 V]
        {ι N : Type} [Fintype ι] [DecidableEq ι]
        (f : U →A[𝕜] V) (p : Cubes U ι N) :
        onCubes f (Cubes.susp (𝕜 := 𝕜) p) = Cubes.susp (onCubes f p) :=
      GenLoop.ext _ _ fun x => (onProjMap (ι := ι) f).property.2
        (expand 1 (fun i : B 𝕜 => x (.inr i))) (p (fun i => x (.inl i)))

    have suspConst {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
        {U : Type} [NormedRing U] [NormedAlgebra 𝕜 U] {ι N : Type} [Fintype ι] [DecidableEq ι] :
        Cubes.susp (𝕜 := 𝕜) (GenLoop.const : Cubes U ι N) = GenLoop.const :=
      GenLoop.ext _ _ fun x => (bottMap (𝕜 := 𝕜) (A := U) (ι := ι)).property.1
        (expand 1 (fun i : B 𝕜 => x (.inr i)))

    let f := scalarQuotient 𝕜 (I := A)
    let v := idealIdempotentCube (𝕜 := 𝕜) p hp
    let w : Cubes (BanachUnitization 𝕜 A) (Next 𝕜 (Fin 1)) (axis 𝕜 0 (0+1)) := Cubes.susp v
    change TopK.map f 0 (classAt (𝕜 := 𝕜) (j := 0) 0 w) = 0
    have hz (k a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
        (q : Cubes (BanachUnitization 𝕜 A) ι (axis 𝕜 0 (a+1)))
        (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a))
        (he : onCubes f q = GenLoop.const) :
        TopK.map f 0 (delayedClass (j := 0) k a q h) = 0 := by
      induction k generalizing a ι with
      | zero =>
        have hr : Fintype.card ι ≤ Fintype.card (Width 𝕜 a) := by simpa using h
        change TopK.map f 0 (smallClass (j := 0) a q hr) = 0
        rw [smallClass, classOf, TopK.map, AddCommGroup.DirectLimit.map_apply_of]
        change classOf (onFamily f (Cubes.place (fit hr) q)) = 0
        have hc : onFamily f (Cubes.place (fit hr) q) = (GenLoop.const : Family 𝕜 𝕜 0 a) := by
          change onCubes f (Cubes.place (fit hr) q) = _
          rw [mapCubesPlace, he]
          apply GenLoop.ext
          intro x
          change relabel (fit hr) (blockSum (reference 𝕜 ι) (reference 𝕜 _)) = _
          let α := Fin (Fintype.card (Width 𝕜 a) - Fintype.card ι)
          have hb : blockSum (reference 𝕜 ι) (reference 𝕜 α) = reference 𝕜 (ι ⊕ α) :=
            (blockSumMap (A := 𝕜) (ι := ι) (κ := α)).property
          rw [hb]
          exact (relabelMap (A := 𝕜) (fit hr)).property
        rw [hc]
        exact (AddCommGroup.DirectLimit.of _ _ a).map_zero
      | succ k ih =>
        rw [delayedClass]
        apply ih
        refine (mapCubesSusp f q).trans ?_
        rw [he]
        exact suspConst
    apply hz
    have he : onCubes f v = GenLoop.const :=
      GenLoop.ext _ _ fun _ => by
        change onProj (scalarQuotient 𝕜 (I := A)) (idealIdempotentProjection (𝕜 := 𝕜) p hp) = reference 𝕜 (Fin 1)
        apply Subtype.ext
        apply Matrix.ext
        rintro (i | i) (j | j) <;> simp [onProj, onMatrix, idealIdempotentProjection, reference, base,
          Matrix.one_apply]
        rfl
    unfold w
    refine (mapCubesSusp f v).trans ?_
    rw [he]
    exact suspConst⟩

end Bost.Analytic
