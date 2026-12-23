module

public import Bost.Lafforgue.Homotopy.Field

@[expose] public section

noncomputable section

open Bost.Analytic Topology Filter Set
open scoped ENNReal

namespace Bost.Lafforgue

universe u v w

namespace BanachField

variable {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] (F : BanachField.{u, v, w} Z)

def secMul : C(Z, ℂ) →L[ℂ] F.sections →L[ℂ] F.sections :=
  LinearMap.mkContinuous₂
    { toFun := fun f =>
        { toFun := fun σ => ⟨F.mulFun f σ, F.mulFun_mem f σ.2⟩
          map_add' := fun σ τ => Subtype.ext (map_add (F.mulCLM f) σ.1 τ.1)
          map_smul' := fun a σ => Subtype.ext (map_smul (F.mulCLM f) a σ.1) }
      map_add' := fun f g => LinearMap.ext fun σ => Subtype.ext (by
        change F.mulCLM (f + g) σ.1 = F.mulCLM f σ.1 + F.mulCLM g σ.1
        rw [map_add, _root_.add_apply])
      map_smul' := fun a f => LinearMap.ext fun σ => Subtype.ext (by
        change F.mulCLM (a • f) σ.1 = a • F.mulCLM f σ.1
        rw [map_smul, _root_.smul_apply]) }
    1 fun f σ => by
      rw [one_mul]
      exact F.norm_mulFun_le f σ.1

@[simp] theorem secMul_apply_coe (f : C(Z, ℂ)) (σ : F.sections) :
    ((F.secMul f σ : F.sections) : F.Bounded) = F.mulFun f σ := rfl

def evalSec (z : Z) : F.sections →L[ℂ] F.Fiber z :=
  (lp.evalCLM ℂ F.Fiber ∞ z).comp F.sections.subtypeL

@[simp] theorem evalSec_apply (z : Z) (σ : F.sections) : F.evalSec z σ = (σ : F.Bounded) z := rfl

end BanachField

structure FieldPair (Z : Type u) [TopologicalSpace Z] where
  L : BanachField.{u, v, w} Z
  R : BanachField.{u, v, w} Z
  pair (z : Z) : L.Fiber z →L[ℂ] R.Fiber z →L[ℂ] ℂ
  pair_le (z : Z) (x : L.Fiber z) (y : R.Fiber z) : ‖pair z x y‖ ≤ ‖x‖ * ‖y‖
  corePair : L.Core → R.Core → ℂ
  pair_emb (z : Z) (a : L.Core) (b : R.Core) : pair z (L.emb z a) (R.emb z b) = corePair a b

namespace FieldPair

variable {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] (P : FieldPair.{u, v, w} Z)

theorem continuous_pair {σ' : P.L.Bounded} (hσ' : σ' ∈ P.L.sections) {σ : P.R.Bounded}
    (hσ : σ ∈ P.R.sections) : Continuous fun z => P.pair z (σ' z) (σ z) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  set M := ‖σ'‖ + ‖σ‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  set δ := min 1 (ε / (6 * M)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * M ≤ ε / 6 := by
    calc δ * M ≤ ε / (6 * M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hMpos.le
      _ = ε / 6 := by field_simp
  obtain ⟨a, ha⟩ := P.L.mem_approx.mp (P.L.sections_le_approx hσ') z₀ δ hδpos
  obtain ⟨b, hb⟩ := P.R.mem_approx.mp (P.R.sections_le_approx hσ) z₀ δ hδpos
  have key : ∀ z, ‖σ' z - P.L.emb z a‖ < δ → ‖σ z - P.R.emb z b‖ < δ →
      ‖P.pair z (σ' z) (σ z) - P.corePair a b‖ ≤ ε / 3 := by
    intro z h1 h2
    rw [← P.pair_emb z a b]
    have e : P.pair z (σ' z) (σ z) - P.pair z (P.L.emb z a) (P.R.emb z b) =
        P.pair z (σ' z - P.L.emb z a) (σ z) + P.pair z (P.L.emb z a) (σ z - P.R.emb z b) := by
      rw [map_sub, _root_.sub_apply, map_sub]
      abel
    rw [e]
    have hb1 := P.pair_le z (σ' z - P.L.emb z a) (σ z)
    have hb2 := P.pair_le z (P.L.emb z a) (σ z - P.R.emb z b)
    have hσz := P.R.norm_apply_le σ z
    have hemb : ‖P.L.emb z a‖ ≤ ‖σ'‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (P.L.emb z a) (σ' z)
      have h3 : ‖P.L.emb z a - σ' z‖ < δ := by rwa [norm_sub_rev]
      have := P.L.norm_apply_le σ' z
      linarith
    calc ‖P.pair z (σ' z - P.L.emb z a) (σ z) + P.pair z (P.L.emb z a) (σ z - P.R.emb z b)‖
        ≤ ‖σ' z - P.L.emb z a‖ * ‖σ z‖ + ‖P.L.emb z a‖ * ‖σ z - P.R.emb z b‖ :=
          (norm_add_le _ _).trans (add_le_add hb1 hb2)
      _ ≤ δ * ‖σ‖ + (‖σ'‖ + 1) * δ := by
          gcongr
      _ ≤ δ * M + δ * M := by
          nlinarith [norm_nonneg σ, norm_nonneg σ']
      _ ≤ ε / 3 := by linarith
  have k₀ := key z₀ ha.self_of_nhds hb.self_of_nhds
  refine (ha.and hb).mono fun z h => ?_
  have kz := key z h.1 h.2
  rw [dist_eq_norm]
  calc ‖P.pair z (σ' z) (σ z) - P.pair z₀ (σ' z₀) (σ z₀)‖
      ≤ ‖P.pair z (σ' z) (σ z) - P.corePair a b‖ + ‖P.pair z₀ (σ' z₀) (σ z₀) - P.corePair a b‖ :=
        by
          have := norm_sub_le_norm_sub_add_norm_sub (P.pair z (σ' z) (σ z)) (P.corePair a b)
            (P.pair z₀ (σ' z₀) (σ z₀))
          rwa [norm_sub_rev (P.corePair a b)] at this
    _ ≤ ε / 3 + ε / 3 := add_le_add kz k₀
    _ < ε := by linarith

def pairFun (x : P.L.sections) (y : P.R.sections) : C(Z, ℂ) :=
  ⟨fun z => P.pair z ((x : P.L.Bounded) z) ((y : P.R.Bounded) z), P.continuous_pair x.2 y.2⟩

@[simp] theorem pairFun_apply (x : P.L.sections) (y : P.R.sections) (z : Z) :
    P.pairFun x y z = P.pair z ((x : P.L.Bounded) z) ((y : P.R.Bounded) z) := rfl

theorem norm_pairFun_le (x : P.L.sections) (y : P.R.sections) : ‖P.pairFun x y‖ ≤ ‖x‖ * ‖y‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun z =>
    (P.pair_le z _ _).trans (mul_le_mul (P.L.norm_apply_le _ z) (P.R.norm_apply_le _ z)
      (norm_nonneg _) (norm_nonneg _))

def pairing : P.L.sections →L[ℂ] P.R.sections →L[ℂ] C(Z, ℂ) :=
  LinearMap.mkContinuous₂
    { toFun := fun x =>
        { toFun := P.pairFun x
          map_add' := fun y y' => ContinuousMap.ext fun z => by
            simp only [pairFun_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply, map_add,
              ContinuousMap.add_apply]
          map_smul' := fun a y => ContinuousMap.ext fun z => by
            simp only [pairFun_apply, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, map_smul,
              ContinuousMap.smul_apply, RingHom.id_apply] }
      map_add' := fun x x' => LinearMap.ext fun y => ContinuousMap.ext fun z => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, pairFun_apply,
          Submodule.coe_add, lp.coeFn_add, Pi.add_apply, map_add, _root_.add_apply,
          ContinuousMap.add_apply]
      map_smul' := fun a x => LinearMap.ext fun y => ContinuousMap.ext fun z => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, pairFun_apply,
          Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, map_smul, _root_.smul_apply,
          ContinuousMap.smul_apply, RingHom.id_apply] }
    1 fun x y => by rw [one_mul]; exact P.norm_pairFun_le x y

@[simp] theorem pairing_apply (x : P.L.sections) (y : P.R.sections) (z : Z) :
    P.pairing x y z = P.pair z ((x : P.L.Bounded) z) ((y : P.R.Bounded) z) := rfl

def toBanachPair : BanachPair ℂ C(Z, ℂ) where
  Left := P.L.sections
  Right := P.R.sections
  left := P.L.secMul
  right := P.R.secMul
  pairing := P.pairing
  left_mul a b x := Subtype.ext <| lp.ext <| funext fun z => by
    simp only [BanachField.secMul_apply_coe, BanachField.mulFun_apply, ContinuousMap.mul_apply,
      mul_smul]
  right_mul a b x := Subtype.ext <| lp.ext <| funext fun z => by
    simp only [BanachField.secMul_apply_coe, BanachField.mulFun_apply, ContinuousMap.mul_apply,
      mul_comm (a z) (b z), mul_smul]
  pairing_left a x y := ContinuousMap.ext fun z => by
    simp only [pairing_apply, BanachField.secMul_apply_coe, BanachField.mulFun_apply, map_smul,
      _root_.smul_apply, smul_eq_mul, ContinuousMap.mul_apply]
  pairing_right a x y := ContinuousMap.ext fun z => by
    simp only [pairing_apply, BanachField.secMul_apply_coe, BanachField.mulFun_apply, map_smul,
      smul_eq_mul, ContinuousMap.mul_apply, mul_comm]
  pairing_bound x y := P.norm_pairFun_le x y

end FieldPair

end Bost.Lafforgue
