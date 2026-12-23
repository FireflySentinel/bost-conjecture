module

public import Bost.Amenable.HigsonKasparovAverageProperties
public import Bost.Analytic.HilbertModulePositive

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

section Squares

variable {B : Type*} [NonUnitalCStarAlgebra B]

def IsHSq (x : B) : Prop := ∃ b, x = star b * b

theorem isHSq_iff [PartialOrder B] [StarOrderedRing B] (x : B) : IsHSq x ↔ 0 ≤ x := by
  let : NonUnitalContinuousFunctionalCalculus ℝ B IsSelfAdjoint :=
    IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
  let : NonnegSpectrumClass ℝ B := CStarAlgebra.instNonnegSpectrumClass'
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.symm

theorem IsHSq.add {x y : B} (hx : IsHSq x) (hy : IsHSq y) : IsHSq (x + y) := by
  let : PartialOrder B := CStarAlgebra.spectralOrder _
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _
  rw [isHSq_iff] at hx hy ⊢
  exact add_nonneg hx hy

theorem isHSq_of_tendsto {f : ℕ → B} {x : B} (h : ∀ n, IsHSq (f n))
    (ht : Tendsto f atTop (𝓝 x)) : IsHSq x := by
  let : PartialOrder B := CStarAlgebra.spectralOrder _
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _
  rw [isHSq_iff]
  exact ge_of_tendsto' ht fun n => (isHSq_iff _).mp (h n)

theorem IsHSq.smul {x : B} (hx : IsHSq x) {r : ℝ} (hr : 0 ≤ r) : IsHSq ((r : ℂ) • x) := by
  obtain ⟨b, hb⟩ := hx
  refine ⟨((√r : ℝ) : ℂ) • b, ?_⟩
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hr, ← hb]

theorem IsHSq.norm_le {x y : B} (hx : IsHSq x) (hxy : IsHSq (y - x)) : ‖x‖ ≤ ‖y‖ := by
  let : PartialOrder B := CStarAlgebra.spectralOrder _
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _
  rw [isHSq_iff] at hx hxy
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_nonneg.mp hxy) hx

end Squares

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "C" => E.NormContinuousEndomorphismAlgebra
local notation "V" => E.hilbert.V
local notation "α" => P.obj.alg.action
local notation "val" => E.normContinuousEndomorphism

omit [IsTopologicalGroup G] in
theorem inner_nonneg_square {X : E.hilbert.adjointable}
    (h : letI : PartialOrder E.hilbert.adjointable := CStarAlgebra.spectralOrder _; 0 ≤ X)
    (z : V) : IsHSq (E.hilbert.inner z (X.val z)) := by
  let : PartialOrder E.hilbert.adjointable := CStarAlgebra.spectralOrder _
  let : StarOrderedRing E.hilbert.adjointable := CStarAlgebra.spectralOrderedRing _
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  have h1 : E.hilbert.inner z (X.val z) = E.hilbert.inner (Y.val z) (Y.val z) := by
    rw [hY]
    exact (E.hilbert.isAdjoint_star Y z (Y.val z)).symm
  rw [h1]
  exact E.hilbert.inner_positive _

omit [IsTopologicalGroup G] in
theorem inner_bound_square (T : E.hilbert.adjointable) (z : V) :
    IsHSq (((‖T‖ ^ 2 : ℝ) : ℂ) • E.hilbert.inner z z -
      E.hilbert.inner (T.val z) (T.val z)) := by
  let : PartialOrder E.hilbert.adjointable := CStarAlgebra.spectralOrder _
  let : StarOrderedRing E.hilbert.adjointable := CStarAlgebra.spectralOrderedRing _
  let X : E.hilbert.adjointable :=
    ((‖T‖ ^ 2 : ℝ) : ℂ) • 1 - star T * T
  have hX : 0 ≤ X := by
    refine sub_nonneg.mpr ?_
    have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := T)
    rwa [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have h1 : E.hilbert.inner z (X.val z) =
      ((‖T‖ ^ 2 : ℝ) : ℂ) • E.hilbert.inner z z - E.hilbert.inner (T.val z) (T.val z) := by
    have h2 : X.val z = ((‖T‖ ^ 2 : ℝ) : ℂ) • z - (star T).val (T.val z) := rfl
    have h3 : E.hilbert.inner z ((star T).val (T.val z)) =
        E.hilbert.inner (T.val z) (T.val z) := (E.hilbert.isAdjoint_star T z (T.val z)).symm
    rw [h2]
    change E.hilbert.innerLinear z _ = _
    rw [map_sub, map_smul]
    change ((‖T‖ ^ 2 : ℝ) : ℂ) • E.hilbert.inner z z -
      E.hilbert.inner z ((star T).val (T.val z)) = _
    rw [h3]
  rw [← h1]
  exact inner_nonneg_square hX z

omit [IsTopologicalGroup G] in
theorem inner_row_square (p q : E.hilbert.adjointable) (hp : star p = p) (hq : star q = q)
    (hpq : p * p + q * q = 1) (x y : V) :
    IsHSq (E.hilbert.inner x x + E.hilbert.inner y y -
      E.hilbert.inner (p.val x + q.val y) (p.val x + q.val y)) := by
  set z := p.val x + q.val y with hz
  have hpa (a b : V) : E.hilbert.inner (p.val a) b = E.hilbert.inner a (p.val b) := by
    have h := E.hilbert.isAdjoint_star p a b
    rwa [hp] at h
  have hqa (a b : V) : E.hilbert.inner (q.val a) b = E.hilbert.inner a (q.val b) := by
    have h := E.hilbert.isAdjoint_star q a b
    rwa [hq] at h
  have h1 : p.val (p.val z) + q.val (q.val z) = z :=
    congrArg (fun T : E.hilbert.adjointable => T.val z) hpq
  have hsub (a b c d : V) : E.hilbert.inner (a - b) (c - d) =
      E.hilbert.inner a c - E.hilbert.inner a d - E.hilbert.inner b c + E.hilbert.inner b d := by
    have h2 (w : V) : E.hilbert.inner w (c - d) = E.hilbert.inner w c - E.hilbert.inner w d :=
      map_sub (E.hilbert.innerLinear w) c d
    have h3 (w : V) : E.hilbert.inner (a - b) w = E.hilbert.inner a w - E.hilbert.inner b w := by
      rw [← E.hilbert.inner_star, show E.hilbert.inner w (a - b) =
        E.hilbert.inner w a - E.hilbert.inner w b from map_sub (E.hilbert.innerLinear w) a b,
        star_sub, E.hilbert.inner_star, E.hilbert.inner_star]
    rw [h3, h2, h2]
    abel
  have h2 : E.hilbert.inner x x + E.hilbert.inner y y - E.hilbert.inner z z =
      E.hilbert.inner (x - p.val z) (x - p.val z) +
        E.hilbert.inner (y - q.val z) (y - q.val z) := by
    have hzz : E.hilbert.inner (p.val z) (p.val z) + E.hilbert.inner (q.val z) (q.val z) =
        E.hilbert.inner z z := by
      rw [hpa, hqa]
      exact (map_add (E.hilbert.innerLinear z) _ _).symm.trans
        (congrArg (E.hilbert.inner z) h1)
    have hxz : E.hilbert.inner x (p.val z) + E.hilbert.inner y (q.val z) =
        E.hilbert.inner z z := by
      rw [← hpa, ← hqa]
      have h := congrArg star
        (map_add (E.hilbert.innerLinear z) (p.val x) (q.val y)).symm
      change star (E.hilbert.inner z (p.val x) + E.hilbert.inner z (q.val y)) =
        star (E.hilbert.inner z (p.val x + q.val y)) at h
      rw [star_add, E.hilbert.inner_star, E.hilbert.inner_star, E.hilbert.inner_star] at h
      exact h
    have hzx : E.hilbert.inner (p.val z) x + E.hilbert.inner (q.val z) y =
        E.hilbert.inner z z := by
      rw [hpa, hqa]
      exact (map_add (E.hilbert.innerLinear z) _ _).symm
    rw [hsub, hsub]
    have h3 : E.hilbert.inner x x - E.hilbert.inner x (p.val z) - E.hilbert.inner (p.val z) x +
          E.hilbert.inner (p.val z) (p.val z) +
        (E.hilbert.inner y y - E.hilbert.inner y (q.val z) - E.hilbert.inner (q.val z) y +
          E.hilbert.inner (q.val z) (q.val z)) =
        E.hilbert.inner x x + E.hilbert.inner y y -
          (E.hilbert.inner x (p.val z) + E.hilbert.inner y (q.val z)) -
          (E.hilbert.inner (p.val z) x + E.hilbert.inner (q.val z) y) +
          (E.hilbert.inner (p.val z) (p.val z) + E.hilbert.inner (q.val z) (q.val z)) := by
      abel
    rw [h3, hxz, hzx, hzz]
    abel
  rw [h2]
  exact IsHSq.add (E.hilbert.inner_positive _) (E.hilbert.inner_positive _)

def liftCombination (m : G → A →L[ℂ] C) {n : ℕ} (g : Fin n → G) (a : Fin n → A)
    (x : Fin n → V) : V :=
  ∑ k, (val (m (g k) (a k))).val (E.act (g k) (x k))

def liftPairing (m : G → A →L[ℂ] C) {n : ℕ} (g : Fin n → G) (a : Fin n → A)
    (x : Fin n → V) : B :=
  ∑ k, ∑ l, E.hilbert.inner (x k)
    ((val (m ((g k)⁻¹ * g l) (α (g k)⁻¹ (star (a k) * a l)))).val
      (E.act ((g k)⁻¹ * g l) (x l)))

structure CrossedLift (P : ProperSupportedObject.{u,v} G) {D : Bost.KK.Obj.{u} ℂ G}
    (E : EquivariantHilbertModule.{u} D.alg.action) where
  map : G → P.obj.alg.carrier →L[ℂ] E.NormContinuousEndomorphismAlgebra
  norm_le (g : G) (a : P.obj.alg.carrier) : ‖map g a‖ ≤ ‖a‖
  adjoint (g : G) (a : P.obj.alg.carrier) (x y : E.hilbert.V) :
    E.hilbert.inner ((E.normContinuousEndomorphism (map g a)).val (E.act g x)) y =
      E.hilbert.inner x ((E.normContinuousEndomorphism
        (map g⁻¹ (P.obj.alg.action g⁻¹ (star a)))).val (E.act g⁻¹ y))
  schwarz (n : ℕ) (g : Fin n → G) (a : Fin n → P.obj.alg.carrier) (x : Fin n → E.hilbert.V) :
    IsHSq (liftPairing map g a x -
      E.hilbert.inner (liftCombination map g a x) (liftCombination map g a x))

def CrossedLift.apply (L : CrossedLift P E) (g : G) (a : A) (x : V) : V :=
  (val (L.map g a)).val (E.act g x)

omit [IsTopologicalGroup G] in
theorem CrossedLift.norm_apply_le (L : CrossedLift P E) (g : G) (a : A) (x : V) :
    ‖L.apply g a x‖ ≤ ‖a‖ * ‖x‖ := by
  refine ((val (L.map g a)).val.le_opNorm (E.act g x)).trans ?_
  rw [(E.act g).norm_map]
  exact mul_le_mul_of_nonneg_right (L.norm_le g a) (norm_nonneg x)

omit [IsTopologicalGroup G] in
theorem CrossedLift.apply_bound (L : CrossedLift P E)
    (hD : ∀ (g : G) (b : B), D.alg.action g b = b) (g : G) (a : A) (x : V) :
    IsHSq (((‖a‖ ^ 2 : ℝ) : ℂ) • E.hilbert.inner x x -
      E.hilbert.inner (L.apply g a x) (L.apply g a x)) := by
  have h := inner_bound_square (val (L.map g a)) (E.act g x)
  have hx : E.hilbert.inner (E.act g x) (E.act g x) = E.hilbert.inner x x := by
    rw [E.act_inner, hD]
  rw [hx] at h
  have hr : 0 ≤ ‖a‖ ^ 2 - ‖val (L.map g a)‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (L.norm_le g a) 2)
  have h1 := IsHSq.add h (IsHSq.smul (E.hilbert.inner_positive x) hr)
  have he : ((‖val (L.map g a)‖ ^ 2 : ℝ) : ℂ) • E.hilbert.inner x x -
        E.hilbert.inner (L.apply g a x) (L.apply g a x) +
      ((‖a‖ ^ 2 - ‖val (L.map g a)‖ ^ 2 : ℝ) : ℂ) • E.hilbert.inner x x =
      ((‖a‖ ^ 2 : ℝ) : ℂ) • E.hilbert.inner x x -
        E.hilbert.inner (L.apply g a x) (L.apply g a x) := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  rw [← he]
  exact h1

end Bost.Amenable.HigsonKasparov.ProperExtension
