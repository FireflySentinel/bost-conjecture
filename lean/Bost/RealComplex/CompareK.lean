module

public import Bost.RealComplex.Compare
public import Bost.TopK.Periodicity
public import Bost.TopK.SizedMap
public import Bost.KTheory.ComplexBottCancellation
public import Bost.KTheory.StableNull

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

set_option synthInstance.maxSize 4096

local instance (priority := high) nextDecidableEq' (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (J : Type) [DecidableEq J] : DecidableEq (Next 𝕜 J) :=
  inferInstanceAs (DecidableEq ((J ⊕ J) × BI 𝕜))

local instance (priority := high) doubleDecidableEq' (J : Type) [DecidableEq J] :
    DecidableEq (J ⊕ J) := instDecidableEqSum

variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [NormedAlgebra ℝ D] [IsScalarTower ℝ ℂ D]
    {ι : Type} [Fintype ι] [DecidableEq ι]

variable {j : ℤ}

def axisZero (j : ℤ) : axis ℝ j 0 ≃ axis ℂ j (3 * j.natAbs) := by
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_congr (axisEnum ℝ j 0), Fintype.card_congr (axisEnum ℂ j (3 * j.natAbs)),
    Fintype.card_fin, Fintype.card_fin]
  have h : axisSize ℂ j (3 * j.natAbs) = axisSize ℂ j 0 + bdim ℂ * (3 * j.natAbs) := by
    have h := axisSize_add (𝕜 := ℂ) (j := j) 0 (3 * j.natAbs)
    rwa [Nat.zero_add] at h
  rw [h]
  change (j + 8 * |j|).toNat = (j + 2 * |j|).toNat + 2 * (3 * j.natAbs)
  rw [Int.abs_eq_natAbs]
  omega

def axisMap (j : ℤ) : (a : ℕ) → axis ℝ j a ≃ axis ℂ j (3 * j.natAbs + 4 * a)
  | 0 => axisZero j
  | a + 1 => (Equiv.sumCongr (axisMap j a) (Equiv.refl (B ℝ))).trans
      (octAxes (axis ℂ j (3 * j.natAbs + 4 * a)))

def toComplex {a : ℕ} (p : Cubes D ι (axis ℝ j (a + 1))) :
    Cubes D ι (axis ℂ j (3 * j.natAbs + 4 * a + 3 + 1)) :=
  Bost.Period.changeAxes (axisMap j (a + 1)) p

theorem class_step {a : ℕ} (p : Cubes D ι (axis ℝ j (a + 1))) :
    classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * (a + 1) + 3)
        (toComplex (a := a + 1) (Cubes.susp (𝕜 := ℝ) p)) =
      classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3) (toComplex p) := by
  have h := Stably.classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3 + 4)
    (bott_four (toComplex p))
  have h4 : classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3 + 4)
      (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ)
        (Cubes.susp (𝕜 := ℂ) (toComplex p))))) =
      classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3) (toComplex p) :=
    (classAt_susp (𝕜 := ℂ) _ _).trans ((classAt_susp (𝕜 := ℂ) _ _).trans
      ((classAt_susp (𝕜 := ℂ) _ _).trans (classAt_susp (𝕜 := ℂ) _ _)))
  exact h.symm.trans h4

def stageMap (j : ℤ) (a : ℕ) : Stage ℝ D j a →+ K ℂ D j :=
  AddMonoidHom.mk'
    (fun x => Quotient.lift
      (fun p => classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3) (toComplex p))
      (fun _ _ h => classAt_hom (𝕜 := ℂ) _ (Bost.Period.preservesHomotopy _ h)) x.toMul)
    (fun x y => by
      obtain ⟨p, rfl⟩ := represents x
      obtain ⟨q, rfl⟩ := represents y
      let i : axis ℝ j (a + 1) := Sum.inr (Sum.inr ())
      rw [← element_add i p q]
      change classAt (𝕜 := ℂ) (j := j) _ (toComplex (transAt i p q)) =
        classAt (𝕜 := ℂ) (j := j) _ (toComplex p) + classAt (𝕜 := ℂ) (j := j) _ (toComplex q)
      unfold toComplex
      rw [Bost.Period.preservesTrans, classAt_trans])

theorem stageMap_step (a : ℕ) (x : Stage ℝ D j a) :
    stageMap j (a + 1) (step ℝ D j a x) = stageMap j a x := by
  obtain ⟨p, rfl⟩ := represents x
  rw [Bost.TopK.step_element]
  change classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * (a + 1) + 3)
      (toComplex (a := a + 1) (advance p)) =
    classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3) (toComplex p)
  have he : Cubes.Expands (toComplex (a := a + 1) (Cubes.susp (𝕜 := ℝ) p))
      (toComplex (a := a + 1) (advance p)) := by
    rw [Bost.TopK.Cubes.advance_eq (𝕜 := ℝ)]
    exact expands_changeAxes (Cubes.Expands.right_block _) _
  exact (classAt_expand (𝕜 := ℂ) _ he).symm.trans (class_step p)

def kMap (j : ℤ) : K ℝ D j →+ K ℂ D j :=
  AddCommGroup.DirectLimit.lift _ _ _ (stageMap j) (fun a b h x => by
    induction b, h using Nat.le_induction with
    | base => rw [Bost.TopK.identity]; rfl
    | succ b h ih =>
      rw [Bost.TopK.successor ℝ D j a b h, AddMonoidHom.comp_apply, stageMap_step, ih])

theorem kMap_family {a : ℕ} (p : Family ℝ D j a) :
    kMap j (classOf p) = classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3) (toComplex p) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

theorem kMap_class (a : ℕ) (p : Cubes D ι (axis ℝ j (a + 1))) :
    kMap j (classAt (𝕜 := ℝ) (j := j) a p) =
      classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3) (toComplex p) := by
  refine size_induction (𝕜 := ℝ) j a
    (fun a {ι} _ _ p => kMap j (classAt (𝕜 := ℝ) (j := j) a p) =
      classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3) (toComplex p)) ?_ ?_ p
  · intro a ι _ _ p h
    rw [classAt_now a p h, kMap_family]
    exact (classAt_expand (𝕜 := ℂ) _ (expands_changeAxes ⟨fit h, rfl⟩ _)).symm
  · intro a ι _ _ p ih
    rw [← classAt_susp (𝕜 := ℝ) a p, ih, class_step]

omit [NormedAlgebra ℝ D] [IsScalarTower ℝ ℂ D] in
theorem exists_later (a k : ℕ) (p : Cubes D ι (axis ℂ j (a + 1))) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (q : Cubes D κ (axis ℂ j (a + k + 1))),
      classAt (𝕜 := ℂ) (j := j) (a + k) q = classAt (𝕜 := ℂ) (j := j) a p := by
  induction k with
  | zero => exact ⟨ι, inferInstance, inferInstance, p, rfl⟩
  | succ k ih =>
    obtain ⟨κ, _, _, q, hq⟩ := ih
    exact ⟨_, inferInstance, inferInstance, Cubes.susp (𝕜 := ℂ) q,
      (classAt_susp (𝕜 := ℂ) _ _).trans hq⟩

theorem kMap_surjective : Function.Surjective (kMap (D := D) j) := by
  intro x
  obtain ⟨b, q, rfl⟩ := exists_family x
  obtain ⟨κ, _, _, q', hq⟩ := exists_later b (3 * j.natAbs + 3 * b + 3) q
  have hb : b + (3 * j.natAbs + 3 * b + 3) = 3 * j.natAbs + 4 * b + 3 := by omega
  rw [← classAt_family b q, ← hq]
  clear hq
  revert q'
  rw [hb]
  intro q'
  refine ⟨classAt (𝕜 := ℝ) (j := j) b (Bost.Period.changeAxes (axisMap j (b + 1)).symm q'), ?_⟩
  rw [kMap_class]
  congr 1
  exact Bost.Period.inverse (axisMap j (b + 1)).symm q'

variable [NormOneClass D] [CompleteSpace D]

omit [NormedAlgebra ℝ D] [IsScalarTower ℝ ℂ D] in
theorem null_of_complex {a : ℕ} (p : Cubes D ι (axis ℝ j (a + 1)))
    (h : classAt (𝕜 := ℂ) (j := j) (3 * j.natAbs + 4 * a + 3) (toComplex p) = 0) :
    Bost.KTheory.StablyNull p := by
  have h₁ := Bost.KTheory.stablyNull_of_classAt_zero (𝕜 := ℂ)
    (fun q hq => Bost.KTheory.complex_stable_bott_cancel q hq) _ (toComplex p) h
  have h₂ := Bost.KTheory.stablyNull_changeAxes (axisMap j (a + 1)).symm _ h₁
  have e : Bost.Period.changeAxes (axisMap j (a + 1)).symm (toComplex p) = p :=
    Bost.Period.inverse _ p
  rwa [e] at h₂

theorem null_of_real {a : ℕ} (p : Cubes D ι (axis ℝ j (a + 1)))
    (h : classAt (𝕜 := ℝ) (j := j) a p = 0) : Bost.KTheory.StablyNull p :=
  null_of_complex p (by rw [← kMap_class, h, map_zero])

theorem kMap_injective : Function.Injective (kMap (D := D) j) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨a, p, rfl⟩ := exists_family x
  rw [kMap_family] at hx
  rw [← classAt_family a p]
  exact Bost.KTheory.classAt_zero_of_stablyNull (𝕜 := ℝ) p (null_of_complex p hx)

def kEquiv (j : ℤ) : K ℝ D j ≃+ K ℂ D j :=
  AddEquiv.ofBijective (kMap j) ⟨kMap_injective, kMap_surjective⟩

theorem kEquiv_apply (x : K ℝ D j) : kEquiv j x = kMap j x := rfl

theorem kEquiv_natural {D' : Type*} [NormedRing D'] [NormedAlgebra ℂ D'] [NormedAlgebra ℝ D']
    [IsScalarTower ℝ ℂ D'] [NormOneClass D'] [CompleteSpace D']
    (f : D →A[ℂ] D') (g : D →A[ℝ] D') (h : ∀ x, g x = f x) (x : K ℝ D j) :
    kEquiv j (map g j x) = map f j (kEquiv j x) := by
  obtain ⟨a, p, rfl⟩ := exists_family x
  rw [kEquiv_apply, kEquiv_apply, map_classOf, kMap_family, kMap_family, map_classAt]
  congr 1
  refine GenLoop.ext _ _ fun y => Subtype.ext ?_
  ext a b
  exact h _

theorem kEquiv_cube (q : Cubes D ι (axis ℝ 0 0)) :
    kEquiv 0 (classAt (𝕜 := ℝ) (j := 0) 0 (Cubes.susp (𝕜 := ℝ) q)) =
      classAt (𝕜 := ℂ) (j := 0) 0
        (Cubes.susp (𝕜 := ℂ) (Bost.Period.changeAxes (axisMap 0 0) q)) := by
  rw [kEquiv_apply]
  refine (kMap_class (j := 0) 0 (Cubes.susp (𝕜 := ℝ) q :
    Cubes D (Next ℝ ι) (axis ℝ 0 (0 + 1)))).trans ?_
  have h := Stably.classAt (𝕜 := ℂ) (j := 0) 3
    (bott_four (Bost.Period.changeAxes (axisMap 0 0) q))
  refine h.symm.trans ?_
  exact (classAt_susp (𝕜 := ℂ) 2 _).trans
    ((classAt_susp (𝕜 := ℂ) 1 _).trans (classAt_susp (𝕜 := ℂ) 0 _))

end Bost.RealComplex
