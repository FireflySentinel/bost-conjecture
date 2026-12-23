module

public import Bost.KK.Proper.Evaluation
public import Bost.KK.Proper.Join
public import Bost.KK.Descent.Factorization.Product

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open unitInterval MeyerNest.Loop MeyerNest.KKCone Factorization

variable {𝕜 : Type} [RCLike 𝕜] {R A B : SubMulAction G Y}

def includeIdeal (h : A ≤ R) : EquivHom (ideal 𝕜 A) (ideal 𝕜 R) where
  toHom := NonUnitalStarSubalgebra.inclusion (S := supported 𝕜 A) (T := supported 𝕜 R)
    fun _ ha y hy => ha y (fun h' => hy (h h'))
  equivariant _ _ := rfl

structure Division (R A B : SubMulAction G Y) where
  left : A ≤ R
  right : B ≤ R
  time : C(Y,I)
  invariant : ∀ (g : G) y, time (g • y) = time y
  lo : ∀ y, y ∈ R → y ∉ A → time y = 0
  hi : ∀ y, y ∈ R → y ∉ B → time y = 1

namespace Division

def common (𝕜 : Type) [RCLike 𝕜] (A B : SubMulAction G Y) :
    EquivHom (ideal 𝕜 (A ⊓ B)) (prodObj (ideal 𝕜 A) (ideal 𝕜 B)) :=
  prodLift _ _ (includeIdeal inf_le_left) (includeIdeal inf_le_right)

theorem cut_value {r : ℝ} (h : 0 ≤ r) (k : r ≤ 1) : (cut r).val = r :=
  congrArg Subtype.val (Set.projIcc_of_mem (zero_le_one : (0:ℝ) ≤ 1)
    (show r ∈ Set.Icc (0:ℝ) 1 from ⟨h,k⟩))

variable (d : Division R A B)

def first (d : Division R A B) :
    EquivHom (prodObj (ideal 𝕜 A) (ideal 𝕜 B)) (ideal 𝕜 R) :=
  (prodFst _ _).comp (includeIdeal d.left)

def second (d : Division R A B) :
    EquivHom (prodObj (ideal 𝕜 A) (ideal 𝕜 B)) (ideal 𝕜 R) :=
  (prodSnd _ _).comp (includeIdeal d.right)

omit [SecondCountableTopology G] in
theorem same : (common 𝕜 A B).comp d.first = (common 𝕜 A B).comp d.second := by
  apply EquivHom.ext
  intro a
  rfl

def fromCone (d : Division R A B) :
    EquivHom (obj (common 𝕜 A B)) (ideal 𝕜 R).susp :=
  joinPaths _ _ _ d.same

def leftTime : C(I,C(I,I)) :=
  (⟨fun p : I × I => cut (p.1.val - 1 + p.2.val), by fun_prop⟩ : C(I × I,I)).curry

def rightTime : C(I,C(I,I)) :=
  (⟨fun p : I × I => cut (1 - p.1.val + p.2.val), by fun_prop⟩ : C(I × I,I)).curry

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem toLeft (t : I) : Lands R A d.time (leftTime t) := by
  intro y hy ha
  rw [d.lo y hy ha]
  left
  change cut (t.val - 1 + 0) = 0
  exact Set.projIcc_of_le_left _ (by linarith [t.prop.2])

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem toRight (t : I) : Lands R B d.time (rightTime t) := by
  intro y hy hb
  rw [d.hi y hy hb]
  right
  change cut (1 - t.val + 1) = 1
  exact Set.projIcc_of_right_le _ (by linarith [t.prop.2])

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem toBoth : Lands R (A ⊓ B) d.time (ContinuousMap.id I) := by
  intro y hy hx
  by_cases ha : y ∈ A
  · exact Or.inr (d.hi y hy (fun hb => hx ⟨ha,hb⟩))
  · exact Or.inl (d.lo y hy ha)

end Division

end Bost.KK.Proper
