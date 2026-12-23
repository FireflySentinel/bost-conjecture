module

public import Bost.KK.Pair
public import Bost.KK.Suspension

@[expose] public section

noncomputable section
open CategoryTheory unitInterval
open scoped ZeroAtInfty

namespace Bost.MeyerNest.Loop

open KK Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)


def atTime (t : I) : EquivHom X.susp X :=
  ⟨evalHom (Cone.diag t), fun g b => by
    change evalAt (Cone.diag t) (suspensionAction X.alg.action 1 g b) =
      X.alg.action g (evalAt (Cone.diag t) b)
    unfold evalAt
    split_ifs
    · rfl
    · exact (map_zero _).symm⟩

theorem atTime_raw (t : I) (b : X.susp.alg.carrier) :
    (atTime X t).toHom b = evalAt (Cone.diag t) (b : Susp 1 X.alg.carrier) := rfl

theorem atTime_apply (t : I) (b : X.susp.alg.carrier) :
    (atTime X t).toHom b = Cone.interior (Y := X.alg) b t := by
  classical
  exact (Cone.interior_apply' (Y := X.alg) b t).symm

@[simp] theorem atTime_zero (b : X.susp.alg.carrier) :
    (atTime X 0).toHom b = 0 := by
  rw [atTime_raw]
  unfold evalAt
  rw [dite_eq_right Cone.diag_zero_notMem]

@[simp] theorem atTime_one (b : X.susp.alg.carrier) :
    (atTime X 1).toHom b = 0 := by
  rw [atTime_raw]
  unfold evalAt
  rw [dite_eq_right Cone.diag_one_notMem]

theorem continuous_atTime (b : X.susp.alg.carrier) :
    Continuous fun t : I => (atTime X t).toHom b := by
  simp_rw [atTime_apply]
  exact (Cone.interior (Y := X.alg) b).continuous

theorem atTime_injective {a b : X.susp.alg.carrier}
    (h : ∀ t, (atTime X t).toHom a = (atTime X t).toHom b) : a = b := by
  apply ZeroAtInftyContinuousMap.ext
  intro y
  have hy := h (y.val 0)
  rw [atTime_raw, atTime_raw, Cone.diag_eq] at hy
  unfold evalAt at hy
  rw [dite_eq_left y.property, dite_eq_left y.property] at hy
  exact hy

theorem exists_loop (f : C(I, X.alg.carrier)) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    ∃ a : X.susp.alg.carrier, ∀ t, (atTime X t).toHom a = f t := by
  let u : Cone.Hom X.alg X.alg := ⟨NonUnitalStarAlgHom.id 𝕜 _, fun _ => le_rfl, fun _ _ => rfl⟩
  let z : Cone.sub u := ⟨(0,f), h₀,h₁⟩
  obtain ⟨b,hb⟩ := Cone.exists_incl u z rfl
  refine ⟨b, fun t => ?_⟩
  exact (atTime_apply X t b).trans (congrArg (fun x : Cone.sub u => x.val.2 t) hb)

def loop (f : C(I, X.alg.carrier)) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :=
  (exists_loop X f h₀ h₁).choose

@[simp] theorem atTime_loop (f : C(I, X.alg.carrier)) (h₀ : f 0 = 0) (h₁ : f 1 = 0) (t : I) :
    (atTime X t).toHom (loop X f h₀ h₁) = f t :=
  (exists_loop X f h₀ h₁).choose_spec t

def toInterval : X.susp.alg.carrier →+ C(I, X.alg.carrier) where
  toFun b := ⟨fun t => (atTime X t).toHom b, continuous_atTime X b⟩
  map_zero' := ContinuousMap.ext fun t => map_zero (atTime X t).toHom
  map_add' a b := ContinuousMap.ext fun t => map_add (atTime X t).toHom a b

theorem isometry_toInterval : Isometry (toInterval X) := by
  apply AddMonoidHomClass.isometry_of_norm _
  intro b
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => (atTime X t).norm_le b
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro y
    have h := (toInterval X b).norm_coe_le_norm (y.val 0)
    change ‖(atTime X (y.val 0)).toHom b‖ ≤ _ at h
    rw [atTime_raw, Cone.diag_eq] at h
    unfold evalAt at h
    rw [dite_eq_left y.property] at h
    exact h

theorem continuous_into {Z : Type*} [TopologicalSpace Z] (f : Z → X.susp.alg.carrier)
    (h : Continuous (fun z : Z × I => (atTime X z.2).toHom (f z.1))) : Continuous f := by
  apply (isometry_toInterval X).isEmbedding.continuous_iff.mpr
  let F : C(Z × I, X.alg.carrier) := ⟨_, h⟩
  exact F.curry.continuous

variable {X} {Y Z : Obj.{u} 𝕜 G}

def pathHom (F : I → EquivHom X Y) (hc : ∀ b, Continuous fun t => (F t).toHom b) :
    EquivHom X Y.path where
  toHom :=
    { toFun := fun b => ⟨fun t => (F t).toHom b, hc b⟩
      map_zero' := ContinuousMap.ext fun t => map_zero (F t).toHom
      map_add' := fun a b => ContinuousMap.ext fun t => map_add (F t).toHom a b
      map_mul' := fun a b => ContinuousMap.ext fun t => map_mul (F t).toHom a b
      map_smul' := fun r a => ContinuousMap.ext fun t => map_smul (F t).toHom r a
      map_star' := fun a => ContinuousMap.ext fun t => map_star (F t).toHom a }
  equivariant g b := ContinuousMap.ext fun t => (F t).equivariant g b

def into (F : I → EquivHom X Y) (hc : ∀ b, Continuous fun t => (F t).toHom b)
    (h₀ : ∀ b, (F 0).toHom b = 0) (h₁ : ∀ b, (F 1).toHom b = 0) :
    EquivHom X Y.susp where
  toHom :=
    { toFun := fun b => loop Y ⟨fun t => (F t).toHom b, hc b⟩ (h₀ b) (h₁ b)
      map_zero' := by
        apply atTime_injective
        intro t
        rw [atTime_loop, map_zero]
        exact map_zero (F t).toHom
      map_add' := fun a b => by
        apply atTime_injective
        intro t
        rw [map_add, atTime_loop, atTime_loop, atTime_loop]
        exact map_add (F t).toHom a b
      map_mul' := fun a b => by
        apply atTime_injective
        intro t
        rw [map_mul, atTime_loop, atTime_loop, atTime_loop]
        exact map_mul (F t).toHom a b
      map_smul' := fun r a => by
        apply atTime_injective
        intro t
        rw [map_smul, atTime_loop, atTime_loop]
        exact map_smul (F t).toHom r a
      map_star' := fun a => by
        apply atTime_injective
        intro t
        rw [map_star, atTime_loop, atTime_loop]
        exact map_star (F t).toHom a }
  equivariant g b := by
    apply atTime_injective
    intro t
    rw [(atTime Y t).equivariant]
    have e (a : X.alg.carrier) := atTime_loop Y ⟨fun u => (F u).toHom a, hc a⟩ (h₀ a) (h₁ a) t
    exact (e _).trans (((F t).equivariant g b).trans (congrArg (Y.alg.action g) (e b).symm))

@[simp] theorem atTime_into (F : I → EquivHom X Y) (hc h₀ h₁) (a : X.alg.carrier) (t : I) :
    (atTime Y t).toHom ((into F hc h₀ h₁).toHom a) = (F t).toHom a :=
  atTime_loop Y ⟨fun u => (F u).toHom a, hc a⟩ (h₀ a) (h₁ a) t

theorem homotopic [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (F : I → EquivHom X Y)
    (hc : ∀ b, Continuous fun t => (F t).toHom b)
    {p q : EquivHom X Y} (h₀ : ∀ a, (F 0).toHom a = p.toHom a)
    (h₁ : ∀ a, (F 1).toHom a = q.toHom a) : ofHom p = ofHom q :=
  ofHom_eq_of_homotopic (pathHom F hc) h₀ h₁

end Bost.MeyerNest.Loop
