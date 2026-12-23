module

public import Bost.Amenable.Asymptotic.ProductPath
public import Bost.Amenable.Asymptotic.ProjectionPair
public import Bost.Amenable.Asymptotic.RhoPath
public import Bost.KK.External.TensorObject
public import Bost.Amenable.Asymptotic.Cycle
public import Bost.Amenable.Asymptotic.Extension
public import Bost.Amenable.Asymptotic.CircleFunction

@[expose] public section

noncomputable section
open Set Filter Topology Real
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

def unitSymbol :
    Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier →⋆ₙₐ[ℂ] C₀(openCube 1, ℂ) where
  toFun x :=
    ⟨⟨fun z => Obj.unitDown.{u} (G := G) (x z),
      (AddMonoidHomClass.continuous_of_bound (Obj.unitDown.{u} (G := G)) 1 fun c =>
        (NonUnitalStarAlgHom.norm_apply_le _ c).trans_eq (one_mul _).symm).comp x.continuous⟩,
      by
        have h : Tendsto (fun c => Obj.unitDown.{u} (G := G) c) (𝓝 0)
            (𝓝 (Obj.unitDown.{u} (G := G) 0)) :=
          (AddMonoidHomClass.continuous_of_bound (Obj.unitDown.{u} (G := G)) 1 fun c =>
            (NonUnitalStarAlgHom.norm_apply_le _ c).trans_eq (one_mul _).symm).tendsto 0
        rw [map_zero] at h
        exact h.comp (zero_at_infty x)⟩
  map_smul' c x := ZeroAtInftyContinuousMap.ext fun z => map_smul (Obj.unitDown.{u} (G := G)) c (x z)
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero (Obj.unitDown.{u} (G := G))
  map_add' x y := ZeroAtInftyContinuousMap.ext fun z =>
    map_add (Obj.unitDown.{u} (G := G)) (x z) (y z)
  map_mul' x y := ZeroAtInftyContinuousMap.ext fun z =>
    map_mul (Obj.unitDown.{u} (G := G)) (x z) (y z)
  map_star' x := ZeroAtInftyContinuousMap.ext fun z => map_star (Obj.unitDown.{u} (G := G)) (x z)

theorem unitSymbol_scalarCoefficientSection (f : C₀(openCube 1, ℂ))
    (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    unitSymbol (scalarCoefficientSection f a) = Obj.unitDown.{u} (G := G) a • f := by
  refine ZeroAtInftyContinuousMap.ext fun z => ?_
  change Obj.unitDown.{u} (G := G) (f z • a) = Obj.unitDown.{u} (G := G) a * f z
  rw [map_smul, smul_eq_mul, mul_comm]

variable {D : Type*} [CStarAlgebra D]

def endpointSymbol (m P Q : D)
    (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) : D :=
  cfc (extendZero cubeCoordinate (unitSymbol x)) (1 - m) * (P * Q)

theorem cfc_circleGenerator_one_sub [PartialOrder D] [StarOrderedRing D] (m : D) (hm : 0 ≤ m)
    (hm1 : ‖m‖ ≤ 1) :
    cfc (extendZero cubeCoordinate circleGenerator) (1 - m) =
      cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1 := by
  have msa : IsSelfAdjoint m := .of_nonneg hm
  have : IsStarNormal m := msa.isStarNormal
  have hc := continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate circleGenerator
  have e1 : (1 : D) - m = cfc (fun w : ℂ => 1 - w) m := by
    rw [cfc_sub (fun _ : ℂ => (1 : ℂ)) (fun w => w) m, cfc_const_one ℂ m, cfc_id' ℂ m]
  rw [e1, ← cfc_comp' (extendZero cubeCoordinate circleGenerator) (fun w : ℂ => 1 - w) m
    hc.continuousOn (continuousOn_const.sub continuousOn_id), ← cfc_const_one ℂ m,
    ← cfc_sub (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) (fun _ => (1 : ℂ)) m]
  refine cfc_congr fun w hw => ?_
  obtain ⟨hwr, h0, h1⟩ := spectrum_positive_contraction m hm hm1 w hw
  have e : (1 : ℂ) - w = ((1 - w.re : ℝ) : ℂ) := by
    conv_lhs => rw [hwr]
    push_cast
    ring
  change extendZero cubeCoordinate circleGenerator (1 - w) =
    Complex.exp (2 * π * Complex.I * (1 - w)) - 1
  rw [e]
  change circleProfile circleGenerator (1 - w.re) = _
  by_cases h : 1 - w.re ∈ Ioo (0 : ℝ) 1
  · have hz : (fun _ : Fin 1 => (⟨1 - w.re, h.1.le, h.2.le⟩ : unitInterval)) ∈ openCube 1 := by
      rintro ⟨i, h0 | h0⟩
      · exact h.1.ne' (congrArg Subtype.val h0)
      · exact h.2.ne (congrArg Subtype.val h0)
    let z : openCube 1 := ⟨_, hz⟩
    change extendZero cubeCoordinate circleGenerator (cubeCoordinate z : ℂ) = _
    rw [extendZero_apply cubeCoordinate isOpenEmbedding_cubeCoordinate]
    rfl
  · have hends : 1 - w.re = 0 ∨ 1 - w.re = 1 := by
      rcases lt_trichotomy (1 - w.re) 0 with h2 | h2 | h2
      · linarith
      · exact Or.inl h2
      · rcases lt_trichotomy (1 - w.re) 1 with h3 | h3 | h3
        · exact absurd ⟨h2, h3⟩ h
        · exact Or.inr h3
        · linarith
    rcases hends with h2 | h2
    · rw [h2, circleProfile_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
    · rw [h2, circleProfile_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, sub_self]

theorem continuous_extendZero_unitSymbol
    (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    Continuous (extendZero cubeCoordinate (unitSymbol x)) :=
  continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate (unitSymbol x)

theorem endpointSymbol_add (m P Q : D)
    (x y : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    endpointSymbol m P Q (x + y) = endpointSymbol m P Q x + endpointSymbol m P Q y := by
  simp only [endpointSymbol]
  rw [map_add, extendZero_add cubeCoordinate isOpenEmbedding_cubeCoordinate, ← add_mul]
  exact congrArg (· * (P * Q)) (cfc_add (1 - m) _ _
    (continuous_extendZero_unitSymbol x).continuousOn
    (continuous_extendZero_unitSymbol y).continuousOn)

theorem endpointSymbol_smul (m P Q : D) (c : ℂ)
    (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    endpointSymbol m P Q (c • x) = c • endpointSymbol m P Q x := by
  simp only [endpointSymbol]
  rw [map_smul, extendZero_smul cubeCoordinate isOpenEmbedding_cubeCoordinate, ← smul_mul_assoc]
  exact congrArg (· * (P * Q))
    (cfc_smul c _ (1 - m) (continuous_extendZero_unitSymbol x).continuousOn)

theorem endpointSymbol_circle [PartialOrder D] [StarOrderedRing D] (m P Q : D) (hm : 0 ≤ m)
    (hm1 : ‖m‖ ≤ 1) (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    endpointSymbol m P Q (scalarCoefficientSection circleGenerator a) =
      (((cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1) * P * Q + 1) - 1) *
        ((Obj.unitDown.{u} (G := G) a : ℂ) • (1 : D)) := by
  change cfc (extendZero cubeCoordinate (unitSymbol (scalarCoefficientSection
    circleGenerator a))) (1 - m) * (P * Q) = _
  rw [unitSymbol_scalarCoefficientSection,
    extendZero_smul cubeCoordinate isOpenEmbedding_cubeCoordinate, add_sub_cancel_right,
    mul_smul_comm, mul_one, ← cfc_circleGenerator_one_sub m hm hm1, mul_assoc, ← smul_mul_assoc]
  exact congrArg (· * (P * Q)) (cfc_smul _ _ (1 - m)
    (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate
      circleGenerator).continuousOn)

theorem endpointSymbol_mul_star_mem (K : ClosedStarIdeal D) [PartialOrder D] [StarOrderedRing D]
    (m P Q : D) (hm : IsSelfAdjoint (1 - m))
    (H : ProjectionPair (K.quotientStarHom (1 - m)) (K.quotientStarHom P)
      (K.quotientStarHom Q)) :
    (∀ x y : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier,
      endpointSymbol m P Q (x * y) - endpointSymbol m P Q x * endpointSymbol m P Q y ∈
        K.ideal) ∧
    ∀ x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier,
      endpointSymbol m P Q (star x) - star (endpointSymbol m P Q x) ∈ K.ideal := by
  let : PartialOrder K.Quotient := CStarAlgebra.spectralOrder _
  let : StarOrderedRing K.Quotient := CStarAlgebra.spectralOrderedRing _
  let q := K.quotientStarHom
  have hqc : Continuous q := K.quotientStarHom_continuous
  have hrange {x y : D} (hxy : q x = q y) : x - y ∈ K.ideal := by
    rw [← K.quotientStarHom_eq_zero, map_sub, hxy, sub_self]
  have hqs (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
      q (endpointSymbol m P Q x) =
        cfc (extendZero cubeCoordinate (unitSymbol x)) (q (1 - m)) * (q P * q Q) := by
    have e : q (cfc (extendZero cubeCoordinate (unitSymbol x)) (1 - m)) =
        cfc (extendZero cubeCoordinate (unitSymbol x)) (q (1 - m)) :=
      StarAlgHom.map_cfc (S := ℂ) q _ (1 - m) (continuous_extendZero_unitSymbol x).continuousOn
        hqc hm.isStarNormal (hm.map q).isStarNormal
    change q (_ * (P * Q)) = _
    rw [map_mul, map_mul q P, e]
  have he0 (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
      extendZero cubeCoordinate (unitSymbol x) 0 = 0 := by
    change Function.extend cubeCoordinate (unitSymbol x) 0 (0 : ℂ).re = 0
    exact extend_eq_zero cubeCoordinate _ zero_notMem_range_cubeCoordinate
  have he1 (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
      extendZero cubeCoordinate (unitSymbol x) 1 = 0 := by
    change Function.extend cubeCoordinate (unitSymbol x) 0 (1 : ℂ).re = 0
    exact extend_eq_zero cubeCoordinate _ one_notMem_range_cubeCoordinate
  refine ⟨fun x y => hrange ?_, fun x => hrange ?_⟩
  · rw [map_mul q, hqs, hqs, hqs, H.cfc_mul_product _ _ (continuous_extendZero_unitSymbol x)
      (continuous_extendZero_unitSymbol y) (he0 x) (he1 x)]
    have e : extendZero cubeCoordinate (unitSymbol (x * y)) = fun z =>
        extendZero cubeCoordinate (unitSymbol x) z *
          extendZero cubeCoordinate (unitSymbol y) z := by
      funext z
      rw [map_mul]
      exact extendZero_cases (P := fun a b c => c = a * b) cubeCoordinate _ _
        (unitSymbol x * unitSymbol y) (fun _ => rfl) (mul_zero 0).symm
        isOpenEmbedding_cubeCoordinate.injective z
    rw [e]
  · rw [map_star q, hqs, hqs, H.star_cfc_product _ (continuous_extendZero_unitSymbol x) (he0 x)
      (he1 x)]
    have e : extendZero cubeCoordinate (unitSymbol (star x)) = fun z =>
        star (extendZero cubeCoordinate (unitSymbol x) z) := by
      funext z
      rw [map_star]
      exact extendZero_cases (P := fun a b _ => b = star a) cubeCoordinate _ (star (unitSymbol x))
        (unitSymbol x) (fun _ => rfl) (star_zero ℂ).symm
        isOpenEmbedding_cubeCoordinate.injective z
    rw [e]

end Bost.Asymptotic
