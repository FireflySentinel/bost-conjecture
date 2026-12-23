module

public import Bost.Amenable.HigsonKasparovCrossedLift

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "C" => E.NormContinuousEndomorphismAlgebra
local notation "V" => E.hilbert.V
local notation "val" => E.normContinuousEndomorphism

structure Partition2 (E : EquivariantHilbertModule.{u} D.alg.action) where
  first : E.NormContinuousEndomorphismAlgebra
  second : E.NormContinuousEndomorphismAlgebra
  first_star : star first = first
  second_star : star second = second
  sum_squares : first * first + second * second = 1

def mixMap (p : Partition2 E) (L M : CrossedLift P E) (g : G) : A →L[ℂ] C :=
  (ContinuousLinearMap.mul ℂ C p.first).comp
      (((ContinuousLinearMap.mul ℂ C).flip
        (E.normContinuousEndomorphismAction g p.first)).comp (L.map g)) +
    (ContinuousLinearMap.mul ℂ C p.second).comp
      (((ContinuousLinearMap.mul ℂ C).flip
        (E.normContinuousEndomorphismAction g p.second)).comp (M.map g))

theorem mixMap_apply (p : Partition2 E) (L M : CrossedLift P E) (g : G) (a : A) :
    mixMap p L M g a =
      p.first * (L.map g a * E.normContinuousEndomorphismAction g p.first) +
        p.second * (M.map g a * E.normContinuousEndomorphismAction g p.second) := rfl

theorem mixMap_value (p : Partition2 E) (L M : CrossedLift P E) (g : G) (a : A) (x : V) :
    (val (mixMap p L M g a)).val (E.act g x) =
      (val p.first).val (L.apply g a ((val p.first).val x)) +
        (val p.second).val (M.apply g a ((val p.second).val x)) := by
  have h (T : C) : (val (E.normContinuousEndomorphismAction g T)).val (E.act g x) =
      E.act g ((val T).val x) := by
    change E.act g ((val T).val (E.act g⁻¹ (E.act g x))) = _
    rw [← E.act_mul, inv_mul_cancel, E.act_one]
  change (val p.first).val ((val (L.map g a)).val
      ((val (E.normContinuousEndomorphismAction g p.first)).val (E.act g x))) +
    (val p.second).val ((val (M.map g a)).val
      ((val (E.normContinuousEndomorphismAction g p.second)).val (E.act g x))) = _
  rw [h, h]
  rfl

omit [IsTopologicalGroup G] in
theorem selfAdjoint_inner {T : C} (hT : star T = T) (x y : V) :
    E.hilbert.inner ((val T).val x) y = E.hilbert.inner x ((val T).val y) := by
  have h : E.hilbert.inner ((val T).val x) y =
      E.hilbert.inner x ((val (star T)).val y) := E.hilbert.isAdjoint_star (val T) x y
  rwa [hT] at h

omit [IsTopologicalGroup G] in
theorem mix_row (p : Partition2 E) (x y : V) :
    IsHSq (E.hilbert.inner x x + E.hilbert.inner y y -
      E.hilbert.inner ((val p.first).val x + (val p.second).val y)
        ((val p.first).val x + (val p.second).val y)) :=
  inner_row_square (val p.first) (val p.second)
    (congrArg val p.first_star) (congrArg val p.second_star)
    (congrArg val p.sum_squares) x y

omit [IsTopologicalGroup G] in
theorem partition_inner (p : Partition2 E) (x : V) :
    E.hilbert.inner ((val p.first).val x) ((val p.first).val x) +
      E.hilbert.inner ((val p.second).val x) ((val p.second).val x) = E.hilbert.inner x x := by
  rw [selfAdjoint_inner p.first_star, selfAdjoint_inner p.second_star]
  refine (map_add (E.hilbert.innerLinear x) _ _).symm.trans (congrArg (E.hilbert.inner x) ?_)
  exact congrArg (fun T : C => (val T).val x) p.sum_squares

theorem mix_norm_le (p : Partition2 E) (L M : CrossedLift P E)
    (hD : ∀ (g : G) (b : B), D.alg.action g b = b) (g : G) (a : A) :
    ‖mixMap p L M g a‖ ≤ ‖a‖ := by
  have hb (x : V) : ‖(val (mixMap p L M g a)).val (E.act g x)‖ ≤ ‖a‖ * ‖x‖ := by
    rw [mixMap_value]
    set x₁ := (val p.first).val x with hx₁
    set x₂ := (val p.second).val x with hx₂
    set u := L.apply g a x₁ with hu
    set w := M.apply g a x₂ with hw
    set z := (val p.first).val u + (val p.second).val w with hz
    have h1 := IsHSq.add (IsHSq.add (mix_row p u w) (L.apply_bound hD g a x₁))
      (M.apply_bound hD g a x₂)
    have h2 (s t q r₁ r₂ : B) (c : ℂ) : s + t - q + (c • r₁ - s) + (c • r₂ - t) =
        c • (r₁ + r₂) - q := by
      rw [smul_add]
      abel
    rw [← hu, ← hw, ← hz, h2, partition_inner] at h1
    have h3 := IsHSq.norm_le (E.hilbert.inner_positive z) h1
    rw [E.hilbert.inner_norm, norm_smul, E.hilbert.inner_norm, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), ← mul_pow] at h3
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3
  refine ContinuousLinearMap.opNorm_le_bound (val (mixMap p L M g a)).val (norm_nonneg a)
    fun y => ?_
  have h := hb (E.act g⁻¹ y)
  rwa [← E.act_mul, mul_inv_cancel, E.act_one, (E.act g⁻¹).norm_map] at h

theorem mix_adjoint (p : Partition2 E) (L M : CrossedLift P E) (g : G) (a : A) (x y : V) :
    E.hilbert.inner ((val (mixMap p L M g a)).val (E.act g x)) y =
      E.hilbert.inner x ((val (mixMap p L M g⁻¹ (P.obj.alg.action g⁻¹ (star a)))).val
        (E.act g⁻¹ y)) := by
  have hL (N : CrossedLift P E) (q : C) (hq : star q = q) :
      E.hilbert.inner ((val q).val (N.apply g a ((val q).val x))) y =
        E.hilbert.inner x ((val q).val
          (N.apply g⁻¹ (P.obj.alg.action g⁻¹ (star a)) ((val q).val y))) := by
    rw [selfAdjoint_inner hq]
    refine (N.adjoint g a ((val q).val x) ((val q).val y)).trans ?_
    exact selfAdjoint_inner hq _ _
  have hadd (s t w : V) : E.hilbert.inner (s + t) w =
      E.hilbert.inner s w + E.hilbert.inner t w := E.hilbert.inner_add_left s t w
  rw [mixMap_value, mixMap_value, hadd, hL L p.first p.first_star,
    hL M p.second p.second_star]
  exact (map_add (E.hilbert.innerLinear x) _ _).symm

theorem mix_combination (p : Partition2 E) (L M : CrossedLift P E) {n : ℕ} (g : Fin n → G)
    (a : Fin n → A) (x : Fin n → V) :
    liftCombination (mixMap p L M) g a x =
      (val p.first).val (liftCombination L.map g a fun k => (val p.first).val (x k)) +
        (val p.second).val
          (liftCombination M.map g a fun k => (val p.second).val (x k)) := by
  unfold liftCombination
  rw [_root_.map_sum, _root_.map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => mixMap_value p L M (g k) (a k) (x k)

theorem mix_pairing (p : Partition2 E) (L M : CrossedLift P E) {n : ℕ} (g : Fin n → G)
    (a : Fin n → A) (x : Fin n → V) :
    liftPairing (mixMap p L M) g a x =
      liftPairing L.map g a (fun k => (val p.first).val (x k)) +
        liftPairing M.map g a (fun k => (val p.second).val (x k)) := by
  unfold liftPairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mixMap_value]
  refine (map_add (E.hilbert.innerLinear (x k)) _ _).trans ?_
  exact congrArg₂ (· + ·) (selfAdjoint_inner p.first_star _ _).symm
    (selfAdjoint_inner p.second_star _ _).symm

theorem mix_schwarz (p : Partition2 E) (L M : CrossedLift P E) (n : ℕ) (g : Fin n → G)
    (a : Fin n → A) (x : Fin n → V) :
    IsHSq (liftPairing (mixMap p L M) g a x -
      E.hilbert.inner (liftCombination (mixMap p L M) g a x)
        (liftCombination (mixMap p L M) g a x)) := by
  rw [mix_pairing, mix_combination]
  set x₁ := fun k => (val p.first).val (x k)
  set x₂ := fun k => (val p.second).val (x k)
  have h := IsHSq.add (IsHSq.add (L.schwarz n g a x₁) (M.schwarz n g a x₂))
    (mix_row p (liftCombination L.map g a x₁) (liftCombination M.map g a x₂))
  have h1 (s t q₁ q₂ r : B) : s - q₁ + (t - q₂) + (q₁ + q₂ - r) = s + t - r := by abel
  rwa [h1] at h

def CrossedLift.mix (p : Partition2 E) (L M : CrossedLift P E)
    (hD : ∀ (g : G) (b : B), D.alg.action g b = b) : CrossedLift P E where
  map := mixMap p L M
  norm_le := mix_norm_le p L M hD
  adjoint := mix_adjoint p L M
  schwarz := mix_schwarz p L M

omit [IsTopologicalGroup G] in
theorem exists_limitLift (L : ℕ → CrossedLift P E) (m : G → A → C)
    (h : ∀ g a, Tendsto (fun n => (L n).map g a) atTop (𝓝 (m g a))) :
    ∃ M : CrossedLift P E, ∀ g a, M.map g a = m g a := by
  have hn (g : G) (a : A) : ‖m g a‖ ≤ ‖a‖ :=
    le_of_tendsto' (h g a).norm fun n => (L n).norm_le g a
  have hadd (g : G) (a b : A) : m g (a + b) = m g a + m g b := by
    refine tendsto_nhds_unique (h g (a + b)) (((h g a).add (h g b)).congr fun n => ?_)
    exact (map_add ((L n).map g) a b).symm
  have hsmul (g : G) (c : ℂ) (a : A) : m g (c • a) = c • m g a := by
    refine tendsto_nhds_unique (h g (c • a)) (((h g a).const_smul c).congr fun n => ?_)
    exact (map_smul ((L n).map g) c a).symm
  let M (g : G) : A →L[ℂ] C :=
    LinearMap.mkContinuous { toFun := m g, map_add' := hadd g, map_smul' := hsmul g } 1
      fun a => by
        rw [one_mul]
        exact hn g a
  have hv (g : G) (a : A) (x : V) : Tendsto (fun n => (val ((L n).map g a)).val x) atTop
      (𝓝 ((val (m g a)).val x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (val ((L n).map g a - m g a)).val.le_opNorm x) ?_
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (h g a)).mul_const ‖x‖
    rw [zero_mul] at h1
    exact h1
  have hinl (x : V) {f : ℕ → V} {z : V} (hf : Tendsto f atTop (𝓝 z)) :
      Tendsto (fun n => E.hilbert.inner x (f n)) atTop (𝓝 (E.hilbert.inner x z)) :=
    ((E.hilbert.innerCLM x).continuous.tendsto z).comp hf
  have hinr (y : V) {f : ℕ → V} {z : V} (hf : Tendsto f atTop (𝓝 z)) :
      Tendsto (fun n => E.hilbert.inner (f n) y) atTop (𝓝 (E.hilbert.inner z y)) := by
    have h1 := (hinl y hf).star
    simpa only [E.hilbert.inner_star] using h1
  refine ⟨⟨M, fun g a => hn g a, fun g a x y => ?_, fun n g a x => ?_⟩, fun _ _ => rfl⟩
  · exact tendsto_nhds_unique (hinr y (hv g a (E.act g x)))
      ((hinl x (hv g⁻¹ (P.obj.alg.action g⁻¹ (star a)) (E.act g⁻¹ y))).congr
        fun n => ((L n).adjoint g a x y).symm)
  have hT : Tendsto (fun j => liftCombination (L j).map g a x) atTop
      (𝓝 (liftCombination M g a x)) :=
    tendsto_finsetSum _ fun k _ => hv (g k) (a k) (E.act (g k) (x k))
  have hS : Tendsto (fun j => liftPairing (L j).map g a x) atTop (𝓝 (liftPairing M g a x)) :=
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => hinl (x k) (hv _ _ _)
  have hTT : Tendsto (fun j => E.hilbert.inner (liftCombination (L j).map g a x)
        (liftCombination (L j).map g a x)) atTop
      (𝓝 (E.hilbert.inner (liftCombination M g a x) (liftCombination M g a x))) :=
    (E.hilbert.continuous_pairing.tendsto
      (liftCombination M g a x, liftCombination M g a x)).comp (hT.prodMk_nhds hT)
  exact isHSq_of_tendsto (fun j => (L j).schwarz n g a x) (hS.sub hTT)

end Bost.Amenable.HigsonKasparov.ProperExtension
