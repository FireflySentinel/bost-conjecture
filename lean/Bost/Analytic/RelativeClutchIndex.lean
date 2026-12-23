module

public import Bost.Analytic.RelativeK
public import Bost.Analytic.NonUnitalComparison
public import Bost.Analytic.RelativeRepresentatives
public import Bost.Analytic.FredholmCornerProjection
public import Bost.TopK.SizedMap

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open Bost.TopK Bost.Spec

namespace Bost.Analytic

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} {A D : Type*} [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    [NormedRing A] [NormedAlgebra 𝕜 A] [NormedRing D] [NormedAlgebra 𝕜 D]

def clutchProjection (a b : A) : Proj A (Fin 1) :=
  ⟨(clutch a b).submatrix finSumFinEquiv finSumFinEquiv, by
    rw [Matrix.submatrix_mul_equiv, clutch_idem]⟩

theorem clutchProjection_inverse {a b : A} (hab : a * b = 1) (hba : b * a = 1) :
    clutchProjection a b = reference A (Fin 1) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change clutch a b (finSumFinEquiv i) (finSumFinEquiv j) = (reference A (Fin 1)).val i j
  rw [clutch_inv hab hba]
  rcases i with i | i <;> rcases j with j | j <;>
    have hi : i = 0 := Subsingleton.elim _ _ <;>
    have hj : j = 0 := Subsingleton.elim _ _ <;> rw [hi, hj] <;> rfl

theorem onProj_clutchProjection (q : A →A[𝕜] D) (a b : A) :
    onProj q (clutchProjection a b) = clutchProjection (q a) (q b) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact congrArg (fun m : Matrix (Fin 2) (Fin 2) D => m (finSumFinEquiv i) (finSumFinEquiv j))
    (clutch_map q.toRingHom a b)

theorem continuous_clutchProjection {Z : Type*} [TopologicalSpace Z] {a b : Z → A}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun z => clutchProjection (a z) (b z) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact ((continuous_apply (finSumFinEquiv j)).comp (continuous_apply (finSumFinEquiv i))).comp (ha.clutch hb)

def constantProjectionCube {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Proj A ι) : Cubes A ι (axis 𝕜 0 0) :=
  ⟨ContinuousMap.const _ p, fun _ ⟨i, _⟩ => Fin.elim0 i⟩

def normalizedProjectionKZero {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : A →A[𝕜] D) (p : Proj A ι) (hp : onProj q p = reference D ι) : RelativeK q 0 := by
  let v := constantProjectionCube (𝕜 := 𝕜) p
  let w : Cubes A (Next 𝕜 ι) (axis 𝕜 0 (0+1)) := Cubes.susp v
  refine ⟨classAt (𝕜 := 𝕜) (j := 0) 0 w, ?_⟩
  change TopK.map q 0 (classAt (𝕜 := 𝕜) (j := 0) 0 w) = 0
  refine (map_classAt (j := 0) q 0 w).trans ?_
  have hw : onCubes q w = Cubes.susp (onCubes q v) := onCubes_susp q v
  rw [hw]
  have hq : onCubes q v = GenLoop.const := GenLoop.ext _ _ (fun _ => hp)
  rw [hq]
  have hs : Cubes.susp (𝕜 := 𝕜) (GenLoop.const : Cubes D ι (axis 𝕜 0 0)) = GenLoop.const :=
    GenLoop.ext _ _ fun _ => bott_ref _
  rw [hs]
  exact classAt_const (𝕜 := 𝕜) (j := 0) (E := D) (ι := Next 𝕜 ι) 0

theorem normalizedProjectionKZero_reference {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : A →A[𝕜] D) (hq : onProj q (reference A ι) = reference D ι) :
    normalizedProjectionKZero q (reference A ι) hq = 0 := by
  apply Subtype.ext
  let v := constantProjectionCube (𝕜 := 𝕜) (reference A ι)
  have hv : v = GenLoop.const := GenLoop.ext _ _ (fun _ => rfl)
  have hs : Cubes.susp (𝕜 := 𝕜) (GenLoop.const : Cubes A ι (axis 𝕜 0 0)) = GenLoop.const :=
    GenLoop.ext _ _ (fun _ => bott_ref _)
  change classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp v) = 0
  rw [hv, hs]
  exact classAt_const (𝕜 := 𝕜) (j := 0) (E := A) (ι := Next 𝕜 ι) 0

theorem normalizedProjectionKZero_eq_of_expansion {ι κ ν : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (q : A →A[𝕜] D) (p : Proj A ι) (p' : Proj A ν)
    (hp : onProj q p = reference D ι) (hp' : onProj q p' = reference D ν)
    (e : ι ⊕ κ ≃ ν) (he : relabel e (blockSum p (reference A κ)) = p') :
    normalizedProjectionKZero q p hp = normalizedProjectionKZero q p' hp' := by
  let v := constantProjectionCube (𝕜 := 𝕜) p
  let v' := constantProjectionCube (𝕜 := 𝕜) p'
  have h : Cubes.Expands v v' := ⟨e, GenLoop.ext _ _ fun _ => he⟩
  apply Subtype.ext
  change classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp v) = classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp v')
  exact classAt_expand 0 h.suspend

theorem normalizedProjectionKZero_map {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Type*} [NormedRing Q] [NormedAlgebra 𝕜 Q]
    (q : A →A[𝕜] Q) (r : D →A[𝕜] Q) (f : A →A[𝕜] D)
    (p : Proj A ι) (p' : Proj D ι) (hp : onProj q p = reference Q ι)
    (hp' : onProj r p' = reference Q ι) (h : onProj f p = p') :
    TopK.map f 0 (normalizedProjectionKZero q p hp).val = (normalizedProjectionKZero r p' hp').val := by
  change TopK.map f 0 (classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp (constantProjectionCube (𝕜 := 𝕜) p))) =
    classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp (constantProjectionCube (𝕜 := 𝕜) p'))
  rw [map_classAt, onCubes_susp]
  have he : onCubes f (constantProjectionCube (𝕜 := 𝕜) p) =
      constantProjectionCube (𝕜 := 𝕜) p' := GenLoop.ext _ _ (fun _ => h)
  rw [he]

set_option backward.isDefEq.respectTransparency true in
def NormalizedIdealProjection.kZeroClass {I : Ideal A} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : NormalizedIdealProjection I (base ι 𝕜)) :=
  normalizedProjectionKZero (𝕜 := 𝕜)
    (A := BanachUnitization 𝕜 ↥(idealAlgebra (𝕜 := 𝕜) I)) (D := 𝕜) (ι := ι)
    (scalarQuotient 𝕜 (I := ↥(idealAlgebra (𝕜 := 𝕜) I))) p.toBanachProjection
    (Subtype.ext p.toBanachProjection_scalar)

set_option backward.isDefEq.respectTransparency true in
theorem NormalizedIdealProjection.kZeroClass_map {I : Ideal A} {J : Ideal D} {ι : Type}
    [Fintype ι] [DecidableEq ι] (p : NormalizedIdealProjection I (base ι 𝕜))
    (p' : NormalizedIdealProjection J (base ι 𝕜))
    (f : ↥(idealAlgebra (𝕜 := 𝕜) I) →ₙₐ[𝕜] ↥(idealAlgebra (𝕜 := 𝕜) J)) (hf : Continuous f)
    (h : onProj (unitizedComparisonContinuous f hf) p.toBanachProjection = p'.toBanachProjection) :
    nonUnitalKComparisonMap f hf 0 p.kZeroClass = p'.kZeroClass := by
  apply Subtype.ext
  exact normalizedProjectionKZero_map (Q := 𝕜)
    (scalarQuotient 𝕜 (I := ↥(idealAlgebra (𝕜 := 𝕜) I)))
    (scalarQuotient 𝕜 (I := ↥(idealAlgebra (𝕜 := 𝕜) J)))
    (unitizedComparisonContinuous f hf) p.toBanachProjection p'.toBanachProjection
    (Subtype.ext p.toBanachProjection_scalar) (Subtype.ext p'.toBanachProjection_scalar) h

set_option backward.isDefEq.respectTransparency true in
theorem NormalizedIdealProjection.kZeroClass_eq_zero {I : Ideal A} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : NormalizedIdealProjection I (base ι 𝕜))
    (hp : p.val = (reference (Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) I)) ι).val) :
    p.kZeroClass = 0 := by
  have href : p.toBanachProjection = reference (BanachUnitization 𝕜 (idealAlgebra (𝕜 := 𝕜) I)) ι := by
    apply Subtype.ext
    show (WithLp.unitizationAlgEquiv 𝕜).symm.toAlgHom.toRingHom.mapMatrix p.val = _
    rw [hp]
    apply Matrix.ext
    rintro (i | i) (j | j) <;> simp [reference, base, Matrix.one_apply]
  apply Subtype.ext
  change classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp (constantProjectionCube (𝕜 := 𝕜) p.toBanachProjection)) = 0
  rw [href]
  let q := scalarQuotient 𝕜 (I := idealAlgebra (𝕜 := 𝕜) I)
  exact congrArg Subtype.val (normalizedProjectionKZero_reference (ι := ι) q (onProj_ref q))

def relativeClutchKZero (q : A →A[𝕜] D) (a b : A) (hab : q a * q b = 1) (hba : q b * q a = 1) :
    RelativeK q 0 :=
  normalizedProjectionKZero q (clutchProjection a b) (by
    rw [onProj_clutchProjection]
    exact clutchProjection_inverse hab hba)

theorem relativeClutchKZero_path (q : A →A[𝕜] D) {a b : Set.Icc (0 : ℝ) 1 → A}
    (ha : Continuous a) (hb : Continuous b) (hab : ∀ t, q (a t) * q (b t) = 1)
    (hba : ∀ t, q (b t) * q (a t) = 1) :
    relativeClutchKZero q (a 0) (b 0) (hab 0) (hba 0) =
      relativeClutchKZero q (a 1) (b 1) (hab 1) (hba 1) := by
  apply Subtype.ext
  apply classAt_hom 0
  apply Cubes.susp_hom
  refine ⟨{
    toFun := fun z => clutchProjection (a z.1) (b z.1)
    continuous_toFun := (continuous_clutchProjection ha hb).comp continuous_fst
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := fun _ _ ⟨i, _⟩ => Fin.elim0 i }⟩

theorem relativeClutchKZero_eq_of_map_eq (q : A →A[𝕜] D) {a a' b b' : A}
    (ha : q a = q a') (hb : q b = q b') (hab : q a * q b = 1) (hba : q b * q a = 1) :
    relativeClutchKZero q a b hab hba =
      relativeClutchKZero q a' b' (by rw [← ha, ← hb, hab]) (by rw [← ha, ← hb, hba]) := by
  let α (t : Set.Icc (0 : ℝ) 1) := a + algebraMap ℝ 𝕜 t.val • (a' - a)
  let β (t : Set.Icc (0 : ℝ) 1) := b + algebraMap ℝ 𝕜 t.val • (b' - b)
  have hc : Continuous (fun t : Set.Icc (0 : ℝ) 1 => algebraMap ℝ 𝕜 t.val) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp continuous_subtype_val
  have hα : Continuous α := continuous_const.add (hc.smul continuous_const)
  have hβ : Continuous β := continuous_const.add (hc.smul continuous_const)
  have hαq (t : Set.Icc (0 : ℝ) 1) : q (α t) = q a := by
    simp only [α, map_add, map_smul, map_sub, ← ha, sub_self, smul_zero, add_zero]
  have hβq (t : Set.Icc (0 : ℝ) 1) : q (β t) = q b := by
    simp only [β, map_add, map_smul, map_sub, ← hb, sub_self, smul_zero, add_zero]
  have h := relativeClutchKZero_path q hα hβ (fun t => by rw [hαq, hβq, hab])
    (fun t => by rw [hαq, hβq, hba])
  have hα₀ : α 0 = a := by simp [α]
  have hβ₀ : β 0 = b := by simp [β]
  have hα₁ : α 1 = a' := by
    change a + algebraMap ℝ 𝕜 1 • (a' - a) = a'
    rw [map_one, one_smul, add_comm, sub_add_cancel]
  have hβ₁ : β 1 = b' := by
    change b + algebraMap ℝ 𝕜 1 • (b' - b) = b'
    rw [map_one, one_smul, add_comm, sub_add_cancel]
  simpa only [hα₀, hβ₀, hα₁, hβ₁] using h

end Bost.Analytic
