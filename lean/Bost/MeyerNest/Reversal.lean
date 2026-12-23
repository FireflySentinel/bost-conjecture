module

public import Bost.MeyerNest.Loop

@[expose] public section

noncomputable section
open CategoryTheory unitInterval Set.Icc

namespace Bost.MeyerNest.Loop

open KK Statement Criterion.Diagonal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)


def reparam (p : C(I, I)) (h₀ : p 0 = 0 ∨ p 0 = 1) (h₁ : p 1 = 0 ∨ p 1 = 1) :
    EquivHom X.susp X.susp :=
  into (fun t => atTime X (p t)) (fun b => (continuous_atTime X b).comp p.continuous)
    (fun b => by rcases h₀ with h|h <;> simp [h])
    (fun b => by rcases h₁ with h|h <;> simp [h])

@[simp] theorem atTime_reparam (p : C(I, I)) (h₀ h₁) (a : X.susp.alg.carrier) (t : I) :
    (atTime X t).toHom ((reparam X p h₀ h₁).toHom a) = (atTime X (p t)).toHom a :=
  atTime_into _ _ _ _ a t

def reverse : EquivHom X.susp X.susp :=
  reparam X ⟨unitInterval.symm, continuous_symm⟩ (Or.inr symm_zero) (Or.inl symm_one)

@[simp] theorem atTime_reverse (a : X.susp.alg.carrier) (t : I) :
    (atTime X t).toHom ((reverse X).toHom a) = (atTime X (unitInterval.symm t)).toHom a := by
  unfold reverse
  rw [atTime_reparam]
  rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem homotopic_reparam (p q : C(I,I)) (h₀ : p 0 = 0 ∨ p 0 = 1)
    (h₁ : p 1 = 0 ∨ p 1 = 1) (e₀ : q 0 = p 0) (e₁ : q 1 = p 1)
    (f g : EquivHom X.susp X.susp)
    (hf : ∀ t a, (atTime X t).toHom (f.toHom a) = (atTime X (p t)).toHom a)
    (hg : ∀ t a, (atTime X t).toHom (g.toHom a) = (atTime X (q t)).toHom a) :
    ofHom f = ofHom g := by
  let r (s : I) : C(I,I) := ⟨fun t => convexComb (p t) (q t) s, by
    unfold convexComb
    fun_prop⟩
  have r₀ (s : I) : r s 0 = p 0 := by simp [r, e₀]
  have r₁ (s : I) : r s 1 = p 1 := by simp [r, e₁]
  let H (s : I) := reparam X (r s) (by rw [r₀]; exact h₀) (by rw [r₁]; exact h₁)
  apply homotopic H
  · intro a
    apply continuous_into X
    simp only [H, atTime_reparam]
    apply (continuous_atTime X a).comp
    change Continuous fun z : I × I => convexComb (p z.2) (q z.2) z.1
    unfold convexComb
    fun_prop
  · intro a
    apply atTime_injective
    intro t
    simp [H, hf, r]
  · intro a
    apply atTime_injective
    intro t
    simp [H, hg, r]

def front (t : I) : I :=
  ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (mul_nonneg (by norm_num) t.2.1), min_le_left _ _⟩

@[fun_prop] theorem continuous_front : Continuous front := by
  unfold front
  fun_prop

@[simp] theorem front_zero : front 0 = 0 := by ext; simp [front]
@[simp] theorem front_one : front 1 = 1 := by ext; norm_num [front]

theorem front_eq_one {t : I} (h : 1 ≤ 2 * (t : ℝ)) : front t = 1 :=
  Subtype.ext (min_eq_left h)

def back (t : I) : I := front (unitInterval.symm t)

@[fun_prop] theorem continuous_back : Continuous back := continuous_front.comp continuous_symm

@[simp] theorem back_zero : back 0 = 1 := by simp [back]
@[simp] theorem back_one : back 1 = 0 := by simp [back]

theorem front_or_back (t : I) : front t = 1 ∨ back t = 1 := by
  by_cases h : 1 ≤ 2 * (t : ℝ)
  · left; exact front_eq_one h
  · right; apply front_eq_one; rw [coe_symm_eq]; linarith

def tent (t : I) : I := min (front t) (back t)

@[fun_prop] theorem continuous_tent : Continuous tent := continuous_front.min continuous_back

@[simp] theorem tent_zero : tent 0 = 0 := by simp [tent]
@[simp] theorem tent_one : tent 1 = 0 := by simp [tent]

abbrev twice (X : Obj.{u} 𝕜 G) : Obj.{u} 𝕜 G := pair X.susp

def joinAt (t : I) : EquivHom (twice X) X :=
  if front t = 1 then EquivHom.comp (Criterion.Diagonal.snd X.susp) (atTime X (back t))
  else EquivHom.comp (Criterion.Diagonal.fst X.susp) (atTime X (front t))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem joinAt_apply (t : I) (a : (twice X).alg.carrier) :
    (joinAt X t).toHom a = (atTime X (front t)).toHom a.1 + (atTime X (back t)).toHom a.2 := by
  unfold joinAt
  split_ifs with h
  · rw [h, atTime_one, zero_add]
    rfl
  · rw [(front_or_back t).resolve_left h, atTime_one, add_zero]
    rfl

def join : EquivHom (twice X) X.susp :=
  into (joinAt X)
    (fun a => by
      simp_rw [joinAt_apply]
      exact ((continuous_atTime X a.1).comp continuous_front).add
        ((continuous_atTime X a.2).comp continuous_back))
    (fun a => by simp [joinAt_apply]) (fun a => by simp [joinAt_apply])

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem atTime_join (a : (twice X).alg.carrier) (t : I) :
    (atTime X t).toHom ((join X).toHom a) =
      (atTime X (front t)).toHom a.1 + (atTime X (back t)).toHom a.2 := by
  rw [join, atTime_into, joinAt_apply]

abbrev firstMap : EquivHom X.susp X.susp :=
  EquivHom.comp (left X.susp) (join X)

abbrev secondMap : EquivHom X.susp X.susp :=
  EquivHom.comp (right X.susp) (join X)

abbrev bothMap : EquivHom X.susp X.susp :=
  EquivHom.comp (Criterion.Diagonal.diag X.susp) (join X)

theorem firstMap_class : ofHom (firstMap X) = 𝟙 X.susp := by
  apply homotopic_reparam X ⟨front, continuous_front⟩ (ContinuousMap.id I)
    (.inl front_zero) (.inr front_one) front_zero.symm front_one.symm
    (firstMap X) (EquivHom.id X.susp)
  · intro t a
    change (atTime X t).toHom ((join X).toHom (a,0)) = (atTime X (front t)).toHom a
    refine (atTime_join X (a,0) t).trans ?_
    exact (congrArg ((atTime X (front t)).toHom a + ·) (map_zero (atTime X (back t)).toHom)).trans
      (add_zero _)
  · exact fun _ _ => rfl

theorem secondMap_class : ofHom (secondMap X) = ofHom (reverse X) := by
  apply homotopic_reparam X ⟨back, continuous_back⟩ ⟨unitInterval.symm, continuous_symm⟩
    (.inr back_zero) (.inl back_one) (symm_zero.trans back_zero.symm) (symm_one.trans back_one.symm)
  · intro t a
    change (atTime X t).toHom ((join X).toHom (0,a)) = (atTime X (back t)).toHom a
    refine (atTime_join X (0,a) t).trans ?_
    exact (congrArg (· + (atTime X (back t)).toHom a) (map_zero (atTime X (front t)).toHom)).trans
      (zero_add _)
  · exact fun t a => atTime_reverse X a t

theorem bothMap_class : ofHom (bothMap X) = 0 := by
  rw [← ofHom_zero]
  apply homotopic_reparam X ⟨tent, continuous_tent⟩ (ContinuousMap.const I 0)
    (.inl tent_zero) (.inl tent_one) tent_zero.symm tent_one.symm
  · intro t a
    change (atTime X t).toHom ((join X).toHom (a,a)) = (atTime X (tent t)).toHom a
    refine (atTime_join X (a,a) t).trans ?_
    change (atTime X (front t)).toHom a + (atTime X (back t)).toHom a = _
    rcases front_or_back t with h|h
    · simp [tent,h,min_eq_right (show back t ≤ (1 : I) from (back t).2.2)]
    · simp [tent,h,min_eq_left (show front t ≤ (1 : I) from (front t).2.2)]
  · intro t a
    change (atTime X t).toHom 0 = (atTime X 0).toHom a
    rw [map_zero, atTime_zero]

theorem reverse_class : ofHom (reverse X) = -𝟙 X.susp := by
  have h : ofHom (bothMap X) = ofHom (firstMap X) + ofHom (secondMap X) :=
    ofHom_pair X.susp X.susp (join X)
  rw [firstMap_class, secondMap_class, bothMap_class] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end Bost.MeyerNest.Loop
