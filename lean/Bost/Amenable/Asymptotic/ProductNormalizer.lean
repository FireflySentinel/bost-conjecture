module

public import Bost.Amenable.Asymptotic.LeftIdealClosure
public import Bost.Amenable.Asymptotic.ContinuousElements
public import Bost.LocallyCompact.InvariantStarSubalgebraAction

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

open Analytic OAI.Pureness

variable {G A D : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [NonUnitalCStarAlgebra A]
  [CStarAlgebra D] (αD : IsometricAction ℂ G D) [αD.PreservesStar] (αA : IsometricAction ℂ G A)
  (φ : A →⋆ₙₐ[ℂ] D) (K : ClosedStarIdeal D)

def productSubalgebra : StarSubalgebra ℂ D := (leftIdealClosure φ K).normalizer ⊓ contElems αD

instance isClosed_productSubalgebra : IsClosed (productSubalgebra αD φ K : Set D) :=
  (leftIdealClosure φ K).isClosed_normalizer.inter (isClosed_contElems αD)

omit [ContinuousMul G] in
theorem productSubalgebra_le :
    productSubalgebra αD φ K ≤ (leftIdealClosure φ K).normalizer := fun _ h => h.1

def productIdeal : ClosedStarIdeal (productSubalgebra αD φ K) where
  ideal := (leftIdealClosure φ K).normalizerIdeal.ideal.comap
    (StarSubalgebra.inclusion (productSubalgebra_le αD φ K))
  star_mem {x} hx := by
    rw [TwoSidedIdeal.mem_comap] at hx ⊢
    have h := ((leftIdealClosure φ K).mem_normalizerIdeal _).mp hx
    refine ((leftIdealClosure φ K).mem_normalizerIdeal _).mpr ⟨h.2, ?_⟩
    change star (star x.val) ∈ (leftIdealClosure φ K).submodule
    rw [star_star]
    exact h.1
  isClosed := by
    have h : (((leftIdealClosure φ K).normalizerIdeal.ideal.comap
        (StarSubalgebra.inclusion (productSubalgebra_le αD φ K))) :
          Set (productSubalgebra αD φ K)) =
        (fun x : productSubalgebra αD φ K => x.val) ⁻¹' ((leftIdealClosure φ K).submodule : Set D) ∩
          (fun x : productSubalgebra αD φ K => star x.val) ⁻¹'
            ((leftIdealClosure φ K).submodule : Set D) := by
      ext x
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
      exact (leftIdealClosure φ K).mem_normalizerIdeal _
    rw [h]
    exact ((leftIdealClosure φ K).isClosed.preimage continuous_subtype_val).inter
      ((leftIdealClosure φ K).isClosed.preimage continuous_subtype_val.star)

omit [ContinuousMul G] in
theorem mem_productIdeal (x : productSubalgebra αD φ K) :
    x ∈ (productIdeal αD φ K).ideal ↔
      x.val ∈ (leftIdealClosure φ K).submodule ∧ star x.val ∈ (leftIdealClosure φ K).submodule := by
  change x ∈ (leftIdealClosure φ K).normalizerIdeal.ideal.comap _ ↔ _
  rw [TwoSidedIdeal.mem_comap]
  exact (leftIdealClosure φ K).mem_normalizerIdeal _

theorem mem_leftIdealClosure_of_mem_range (y : D) (hy : y ∈ range φ) :
    y ∈ (leftIdealClosure φ K).submodule := by
  obtain ⟨c, rfl⟩ := hy
  have h := mul_mem_leftIdealClosure φ K c 1
  rwa [mul_one] at h

variable (hKg : ∀ g, ∀ x ∈ K.ideal, αD g x ∈ K.ideal) (hφg : ∀ g a, αD g (φ a) = φ (αA g a))
include hKg hφg

omit [TopologicalSpace G] [ContinuousMul G] [αD.PreservesStar] in
theorem action_mem_leftIdealClosure (g : G) (y : D) (hy : y ∈ (leftIdealClosure φ K).submodule) :
    αD g y ∈ (leftIdealClosure φ K).submodule := by
  let T : D →L[ℂ] D := LinearMap.mkContinuous
    { toFun := fun x => αD g x
      map_add' := fun x y => map_add (αD g) x y
      map_smul' := fun c x => αD.smul_toMonoidHom g c x } 1 fun x => by
        rw [one_mul]
        exact (αD.norm_toMonoidHom g x).le
  have h : (Submodule.span ℂ (range (fun p : A × D => φ p.1 * p.2) ∪ (K.ideal : Set D))) ≤
      (leftIdealClosure φ K).submodule.comap T.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro z (⟨⟨a, d⟩, rfl⟩ | hz)
    · change αD g (φ a * d) ∈ (leftIdealClosure φ K).submodule
      rw [map_mul (αD g), hφg]
      exact mul_mem_leftIdealClosure φ K _ _
    · exact mem_leftIdealClosure_of_mem φ K (hKg g z hz)
  exact Submodule.topologicalClosure_minimal _ h
    ((leftIdealClosure φ K).isClosed.preimage T.continuous) hy

theorem action_mem_productSubalgebra (g : G) (x : D) (hx : x ∈ productSubalgebra αD φ K) :
    αD g x ∈ productSubalgebra αD φ K := by
  have hn (z : D) (hz : (leftIdealClosure φ K).Normalizes z) :
      (leftIdealClosure φ K).Normalizes (αD g z) := by
    intro y hy
    have e : αD g (αD g⁻¹ y) = y := by
      have h := DFunLike.congr_fun (map_mul αD.toMonoidHom g g⁻¹) y
      rw [mul_inv_cancel, map_one] at h
      exact h.symm
    rw [← e, ← map_mul (αD g)]
    exact action_mem_leftIdealClosure αD αA φ K hKg hφg g _
      (hz _ (action_mem_leftIdealClosure αD αA φ K hKg hφg g⁻¹ y hy))
  refine ⟨⟨hn x hx.1.1, ?_⟩, (contElemsTranslate αD g ⟨x, hx.2⟩).property⟩
  rw [← IsometricAction.PreservesStar.map_star (α := αD)]
  exact hn _ hx.1.2

def productSubalgebraAction : IsometricAction ℂ G (productSubalgebra αD φ K) :=
  αD.onStarSubalgebra (productSubalgebra αD φ K)
    (action_mem_productSubalgebra αD αA φ K hKg hφg)

instance : (productSubalgebraAction αD αA φ K hKg hφg).StronglyContinuous :=
  ⟨fun x => x.property.2.subtype_mk _⟩

instance : (productSubalgebraAction αD αA φ K hKg hφg).PreservesStar :=
  ⟨fun g x => Subtype.ext (IsometricAction.PreservesStar.map_star (α := αD) g x.val)⟩

theorem productSubalgebraAction_mem_productIdeal (g : G) (x : productSubalgebra αD φ K)
    (hx : x ∈ (productIdeal αD φ K).ideal) :
    productSubalgebraAction αD αA φ K hKg hφg g x ∈ (productIdeal αD φ K).ideal := by
  rw [mem_productIdeal] at hx ⊢
  refine ⟨action_mem_leftIdealClosure αD αA φ K hKg hφg g _ hx.1, ?_⟩
  change star (αD g x.val) ∈ (leftIdealClosure φ K).submodule
  rw [← IsometricAction.PreservesStar.map_star (α := αD)]
  exact action_mem_leftIdealClosure αD αA φ K hKg hφg g _ hx.2

omit hKg

omit [ContinuousMul G] in
theorem map_mem_productSubalgebra [αA.StronglyContinuous] (a : A) :
    φ a ∈ productSubalgebra αD φ K := by
  have hn (b : A) : (leftIdealClosure φ K).Normalizes (φ b) :=
    normalizes_leftIdealClosure φ K fun c => by
      rw [← map_mul φ]
      exact mem_leftIdealClosure_of_mem_range φ K _ ⟨_, rfl⟩
  refine ⟨⟨hn a, by rw [← map_star]; exact hn _⟩, ?_⟩
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm
  exact (hc.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := αA) a)).congr
    fun g => (hφg g a).symm

omit hφg

omit [ContinuousMul G] in
theorem mem_productSubalgebra_of_multiplier (P : D) (hP : P ∈ contElems αD)
    (hPl : ∀ a, P * φ a ∈ range φ) (hPs : star P - P ∈ range φ) :
    P ∈ productSubalgebra αD φ K := by
  have hr := mem_leftIdealClosure_of_mem_range φ K
  refine ⟨⟨normalizes_leftIdealClosure φ K fun a => hr _ (hPl a),
    normalizes_leftIdealClosure φ K fun a => ?_⟩, hP⟩
  have e : star P = P + (star P - P) := by abel
  obtain ⟨c, hc⟩ := hPs
  rw [e, add_mul, ← hc, ← map_mul]
  exact (leftIdealClosure φ K).submodule.add_mem (hr _ (hPl a)) (hr _ ⟨_, rfl⟩)

omit [ContinuousMul G] in
theorem mem_productSubalgebra_of_quasicommute (Q : D) (hQ : Q ∈ contElems αD)
    (hQc : ∀ a, Q * φ a - φ a * Q ∈ K.ideal) : Q ∈ productSubalgebra αD φ K := by
  have h (X : D) (hX : ∀ a, X * φ a - φ a * X ∈ K.ideal) :
      (leftIdealClosure φ K).Normalizes X :=
    normalizes_leftIdealClosure φ K fun a => by
      have e : X * φ a = φ a * X + (X * φ a - φ a * X) := by abel
      rw [e]
      exact (leftIdealClosure φ K).submodule.add_mem (mul_mem_leftIdealClosure φ K _ _)
        (mem_leftIdealClosure_of_mem φ K (hX a))
  refine ⟨⟨h Q hQc, h _ fun a => ?_⟩, hQ⟩
  have h1 := K.star_mem (hQc (star a))
  have e : star (Q * φ (star a) - φ (star a) * Q) = -(star Q * φ a - φ a * star Q) := by
    rw [star_sub, star_mul, star_mul, ← map_star, star_star, neg_sub]
  rw [e] at h1
  have h2 := K.ideal.neg_mem h1
  rwa [neg_neg] at h2

end Bost.Asymptotic
