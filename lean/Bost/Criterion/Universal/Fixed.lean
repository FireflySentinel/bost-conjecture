module

public import Bost.Criterion.Universal.CompactAlgebra

@[expose] public noncomputable section

open ContinuousLinearMap Set

namespace Bost.Analytic.HilbertModule

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  (M : HilbertModule 𝕜 B) (P : ↥(M.adjointable))

def fixedSubmodule : Submodule 𝕜 M.V := ((P.val-1) : M.V →L[𝕜] M.V).ker

@[simp] theorem mem_fixedSubmodule (x : M.V) : x ∈ M.fixedSubmodule P ↔ P.val x = x := by
  change P.val x-x = 0 ↔ P.val x = x
  exact sub_eq_zero

theorem fixedSubmodule_closed : IsClosed (M.fixedSubmodule P : Set M.V) :=
  (P.val-1).isClosed_ker

theorem right_mem_fixedSubmodule (b : B) (x : M.fixedSubmodule P) :
    M.right b x.val ∈ M.fixedSubmodule P := by
  rw [M.mem_fixedSubmodule,(M.isAdjoint_star P).rightLinear, (M.mem_fixedSubmodule P x.val).mp x.property]

def fixedRightLin : B →ₗ[𝕜] M.fixedSubmodule P →ₗ[𝕜] M.fixedSubmodule P :=
  LinearMap.mk₂ 𝕜 (fun b x => ⟨M.right b x.val,M.right_mem_fixedSubmodule P b x⟩)
    (fun b c x => Subtype.ext ((M.right.flip x.val).map_add b c))
    (fun r b x => Subtype.ext ((M.right.flip x.val).map_smul r b))
    (fun b x y => Subtype.ext ((M.right b).map_add x.val y.val))
    (fun r b x => Subtype.ext ((M.right b).map_smul r x.val))

def fixedModule : HilbertModule 𝕜 B where
  V := M.fixedSubmodule P
  complete := (M.fixedSubmodule_closed P).completeSpace_coe
  right := (M.fixedRightLin P).mkContinuous₂ 1 (fun b x => by
    rw [one_mul]
    exact M.right_bound b x.val)
  right_mul b c x := Subtype.ext (M.right_mul b c x.val)
  right_bound b x := M.right_bound b x.val
  inner x y := M.inner x.val y.val
  inner_add x y z := M.inner_add x.val y.val z.val
  inner_smul r x y := M.inner_smul r x.val y.val
  inner_right x y b := M.inner_right x.val y.val b
  inner_star x y := M.inner_star x.val y.val
  inner_positive x := M.inner_positive x.val
  inner_norm x := M.inner_norm x.val
  inner_bound x y := M.inner_bound x.val y.val

def projectToRange (hIdem : P*P = P) : M.V →L[𝕜] (M.fixedModule P).V :=
  P.val.codRestrict (M.fixedSubmodule P) (fun x => (M.mem_fixedSubmodule P _).mpr
    (congrArg (fun T : M.adjointable => T.val x) hIdem))

@[simp] theorem projectToRange_val (hIdem : P*P = P) (x : M.V) :
    (M.projectToRange P hIdem x).val = P.val x := rfl

theorem projectToRange_surjective (hIdem : P*P = P) : Function.Surjective (M.projectToRange P hIdem) :=
  fun x => ⟨x.val,Subtype.ext ((M.mem_fixedSubmodule P x.val).mp x.property)⟩

theorem projectToRange_inner (hIdem : P*P = P) (hStar : star P = P)
    (x : M.V) (y : (M.fixedModule P).V) :
    (M.fixedModule P).inner (M.projectToRange P hIdem x) y = M.inner x y.val := by
  change M.inner (P.val x) y.val = _
  rw [M.isAdjoint_star P,hStar,(M.mem_fixedSubmodule P y.val).mp y.property]

theorem fixedModule_countablyGenerated (hIdem : P*P=P) (hM : M.CountablyGenerated) :
    (M.fixedModule P).CountablyGenerated := by
  obtain ⟨x,hx⟩ := hM
  let N := M.fixedModule P
  let p := M.projectToRange P hIdem
  let s : Submodule 𝕜 M.V := Submodule.span 𝕜 {v | ∃ n b, M.right b (x n)=v}
  let t : Submodule 𝕜 N.V := Submodule.span 𝕜 {v | ∃ n b, N.right b (p (x n))=v}
  have hR (b : B) (v : M.V) : p (M.right b v)=N.right b (p v) :=
    Subtype.ext ((M.isAdjoint_star P).rightLinear v b)
  have hSpan : (s : Set M.V) ⊆ p ⁻¹' (t : Set N.V) := by
    change s ≤ t.comap p.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨n,b,rfl⟩
    change p (M.right b (x n)) ∈ t
    rw [hR]
    exact Submodule.subset_span ⟨n,b,rfl⟩
  refine ⟨fun n => p (x n),?_⟩
  intro v
  obtain ⟨y,rfl⟩ := M.projectToRange_surjective P hIdem v
  exact closure_minimal (hSpan.trans (Set.preimage_mono subset_closure))
    (isClosed_closure.preimage p.continuous) (hx y)

end Bost.Analytic.HilbertModule

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β) (P : E.hilbert.adjointable)
  (hP : ∀ g, E.translate g P = P)

include hP in
omit [TopologicalSpace G] in
theorem fixed_commutes (g : G) (x : E.hilbert.V) : P.val (E.act g x) = E.act g (P.val x) := by
  have h := congrArg (fun (T : E.hilbert.adjointable) => T.val (E.act g x)) (hP g)
  change E.act g (P.val (E.act g⁻¹ (E.act g x))) = P.val (E.act g x) at h
  rw [← E.act_mul,inv_mul_cancel,E.act_one] at h
  exact h.symm

def fixedAct (g : G) (x : E.hilbert.fixedSubmodule P) : E.hilbert.fixedSubmodule P :=
  ⟨E.act g x.val,(E.hilbert.mem_fixedSubmodule P _).mpr (by
    rw [fixed_commutes E P hP g,(E.hilbert.mem_fixedSubmodule P _).mp x.property])⟩

def fixedEquivariant : EquivariantHilbertModule β where
  hilbert := E.hilbert.fixedModule P
  act g :=
    { toLinearEquiv :=
        { toFun := fixedAct E P hP g
          invFun := fixedAct E P hP g⁻¹
          left_inv x := Subtype.ext (by change E.act g⁻¹ (E.act g x.val) = _; rw [← E.act_mul,inv_mul_cancel,E.act_one])
          right_inv x := Subtype.ext (E.act_inv g x.val)
          map_add' x y := Subtype.ext (map_add (E.act g) x.val y.val)
          map_smul' r x := Subtype.ext (map_smul (E.act g) r x.val) }
      norm_map' x := (E.act g).norm_map x.val }
  act_one x := Subtype.ext (E.act_one x.val)
  act_mul g h x := Subtype.ext (E.act_mul g h x.val)
  act_inner g x y := E.act_inner g x.val y.val
  act_right g x b := Subtype.ext (E.act_right g x.val b)

instance [E.StronglyContinuous] : (fixedEquivariant E P hP).StronglyContinuous :=
  ⟨fun x => (EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) x.val).subtype_mk _⟩

end Bost.Analytic.EquivariantHilbertModule
