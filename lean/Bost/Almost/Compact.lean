module

public import Bost.MeyerNest.WeaklyContractible
public import Bost.KK.HomomorphismHomotopy
public import Bost.Lafforgue.Banach.Iota
public import Bost.Lafforgue.Descent.Haar

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MeasureTheory MeasureTheory.Measure
open Bost.Analytic Bost.LocallyCompact Bost.TopK Bost.Lafforgue

namespace Bost.Almost

universe u v

theorem realNormedSpace_eq_restrictScalars {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [rB : NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] :
    rB = NormedSpace.restrictScalars ℝ ℂ B := by
  apply NormedSpace.ext
  funext r b
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) r b

theorem haarK_zero_of_weighted_unit {G B : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
    [rB : NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    (β : IsometricAction ℂ G B) [β.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ]
    (L : ContinuousLength G)
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e*b-b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b*e-b‖ < ε)
    (hz : ∀ n, (BanachCycle.unit β (dividedLength L n) hl hr).toKK =
      (BanachCycle.zero β β (dividedLength L n)).toKK) (j : ℤ) :
    Subsingleton (NonUnitalK ℂ (I := HaarCrossedProduct β μ) j) := by
  have h : rB = realSpaceOfComplex B := realNormedSpace_eq_restrictScalars (B := B)
  let P [r : NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] :=
    Subsingleton (NonUnitalK ℂ (I := HaarCrossedProduct β μ) j)
  change @P rB _ _ _
  have he : @P rB _ _ _ = @P (realSpaceOfComplex B) (realTowerOfComplex B)
      (realMulTowerOfComplex B) (realMulCommOfComplex B) := by
    subst rB
    rfl
  rw [he]
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  exact nonUnitalK_subsingleton_of_banachKK (G := G) (B := B) (β := β) μ L hl hr hz j

variable {G : Type v} [Group G] [TopologicalSpace G]
  (N : KK.Obj.{u} ℂ G)

local instance : ContractiveApproxUnit N.alg.carrier := ContractiveApproxUnit.of_isCStar N.admissible.2.1

theorem approxRight (b : N.alg.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : N.alg.carrier, ‖e‖ ≤ 1 ∧ ‖b*e-b‖ < ε := by
  obtain ⟨e, he, hb⟩ := ContractiveApproxUnit.exists_uniform (isCompact_singleton (x := b)) (half_pos hε)
  exact ⟨e, he, (by rw [norm_sub_rev]; exact (hb b (Set.mem_singleton b)).trans_lt (half_lt_self hε))⟩

theorem approxLeft (b : N.alg.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : N.alg.carrier, ‖e‖ ≤ 1 ∧ ‖e*b-b‖ < ε := by
  obtain ⟨e, he, hb⟩ := approxRight N (star b) hε
  refine ⟨star e, (norm_star e).le.trans he, ?_⟩
  convert hb using 1
  rw [← norm_star, star_sub, star_mul, star_star]

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

theorem iota_kk_zero (L : ContinuousLength G) :
    iotaKK L (0 : N ⟶ N) = (BanachCycle.zero.{u} N.alg.action N.alg.action L).toKK := by
  apply iotaKK_mk_of_subsingleton L (KK.Group.zeroCycleC.{u} N.alg.action N.alg.action)
  change Subsingleton PUnit.{u+1}
  infer_instance

theorem haarK_zero_of_isZero [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] (hN : IsZero N) (j : ℤ) :
    Subsingleton (NonUnitalK ℂ (I := HaarCrossedProduct N.alg.action μ) j) := by
  apply haarK_zero_of_weighted_unit N.alg.action μ ContinuousLength.zero (approxLeft N) (approxRight N)
  intro n
  let L := dividedLength (ContinuousLength.zero (G := G)) n
  have hId : KK.cls (KK.selfCycle (KK.EquivHom.id N)) = 0 :=
    (KK.ofHom_eq_cls_selfCycle (KK.EquivHom.id N)).symm.trans
      ((KK.ofHom_id N).trans ((IsZero.iff_id_eq_zero N).mp hN))
  have hUnit : iotaKK L (KK.cls (KK.selfCycle (KK.EquivHom.id N))) =
      (BanachCycle.unit N.alg.action L (approxLeft N) (approxRight N)).toKK :=
    iotaKK_selfHomomorphism N.alg.action L (fun b => le_rfl) (fun _ _ => rfl)
      (KK.RealCStar.mem_closure_span_mul_star_rclike N.admissible.2.1) (approxLeft N) (approxRight N)
  exact hUnit.symm.trans ((congrArg (iotaKK L) hId).trans (iota_kk_zero N L))

end Bost.Almost
