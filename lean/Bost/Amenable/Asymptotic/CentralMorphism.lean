module

public import Bost.Amenable.Asymptotic.Morphism
public import Bost.Amenable.Asymptotic.CentralUnit
public import Bost.Amenable.Asymptotic.CentralLift
public import Bost.Amenable.Asymptotic.CentralCoefficient

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped ZeroAtInfty TensorProduct

namespace Bost.Asymptotic

open Analytic OAI.Pureness

variable {G J M A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [NonUnitalCStarAlgebra J] [CStarAlgebra M] [NonUnitalCStarAlgebra A]
  {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

local notation "T" => Set.Ici (1 : ℝ)

theorem exists_centralHom (αJ : IsometricAction ℂ G J) [αJ.StronglyContinuous]
    (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)
    (hι : Function.Injective ι) (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) (s : A → M)
    (hsc : ∀ a, Continuous fun g : G => αM g (s a))
    (hmul : ∀ a b, s (a * b) - s a * s b ∈ range ι)
    (hadd : ∀ a b, s (a + b) - (s a + s b) ∈ range ι)
    (hsmul : ∀ (c : ℂ) a, s (c • a) - c • s a ∈ range ι)
    (hstar : ∀ a, s (star a) - star (s a) ∈ range ι)
    (αA : IsometricAction ℂ G A) (hsg : ∀ g a, αM g (s a) - s (αA g a) ∈ range ι)
    (u : QuasicentralUnit αJ ι (range s)) (e : X → ℝ) (he : IsOpenEmbedding e)
    (he0 : (0 : ℝ) ∉ range e) (he1 : (1 : ℝ) ∉ range e) :
    ∃ F : C₀(X, A) → contFns αM, Continuous F ∧
      (∀ x t, (F x).val t ∈ range ι) ∧
      (∀ x y, F (x * y) - F x * F y ∈ (vanishing αM).ideal) ∧
      (∀ x y, F (x + y) - (F x + F y) ∈ (vanishing αM).ideal) ∧
      (∀ (c : ℂ) x, F (c • x) - c • F x ∈ (vanishing αM).ideal) ∧
      (∀ x, F (star x) - star (F x) ∈ (vanishing αM).ideal) ∧
      (∀ (g : G) (x x' : C₀(X, A)), (∀ y, x' y = αA g (x y)) →
        F x' - translateHom αM g (F x) ∈ (vanishing αM).ideal) ∧
      ∀ (f : C₀(X, ℂ)) (a : A), Tendsto (fun t => (F (scalarCoefficientSection f a)).val t -
        cfc (extendZero e f) (ι (u.unit t)) * s a) atTop (𝓝 0) := by
  have hιn (k : J) : ‖ι k‖ = ‖k‖ := NonUnitalStarAlgHom.norm_map ι hι k
  have hιc : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hιn).continuous
  have hrange : IsClosed (range ι) :=
    (AddMonoidHomClass.isometry_of_norm ι hιn).isClosedEmbedding.isClosed_range
  have hGc (k : J) : Continuous fun g : G => αM g (ι k) := by
    simp only [← hιg]
    exact hιc.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := αJ) k)
  let cst (c : M) (hc : Continuous fun g : G => αM g c) : contFns αM := constFns αM c hc
  let U : contFns αM := unitFns αJ αM ι hι hιg u
  have hU : IsSelfAdjoint U := isSelfAdjoint_unitFns αJ αM ι hι hιg u
  have : IsStarNormal U := hU.isStarNormal
  have huι (t : T) : IsSelfAdjoint (ι (u.unit t)) := (isSelfAdjoint_unit αJ ι u t).map ι
  have hgc (f : C₀(X, ℂ)) : Continuous (extendZero e f) := continuous_extendZero e he f
  have hg0 (f : C₀(X, ℂ)) : extendZero e f 0 = 0 := by
    change Function.extend e f 0 (0 : ℂ).re = 0
    exact extend_eq_zero e f he0
  have hg1 (f : C₀(X, ℂ)) : extendZero e f 1 = 0 := by
    change Function.extend e f 0 (1 : ℂ).re = 0
    exact extend_eq_zero e f he1
  let ρD : C₀(X, ℂ) →⋆ₙₐ[ℂ] contFns αM := unitCalculus αM e he U
  have hρev (f : C₀(X, ℂ)) (t : T) : (ρD f).val t = cfc (extendZero e f) (ι (u.unit t)) := by
    have : IsStarNormal (U.val t) := (huι t).isStarNormal
    exact unitCalculus_val αM e he U f t
  have hρι (f : C₀(X, ℂ)) : ρD f ∈ idealFns αM ι := fun t => by
    rw [hρev]
    exact cfc_mem_range_of_isSelfAdjoint ι hι (isSelfAdjoint_unit αJ ι u t) _ (hgc f) (hg0 f)
  let I := vanishing αM
  let q := I.quotientStarHom
  have hqc : Continuous q := I.quotientStarHom_continuous
  have hqeq {F H : contFns αM} : q F = q H ↔ F - H ∈ I.ideal := by
    rw [← I.quotientStarHom_eq_zero, map_sub, sub_eq_zero]
  have hqρ (f : C₀(X, ℂ)) : q (ρD f) = cfc (extendZero e f) (q U) := by
    have : IsStarNormal (q U) := (hU.map q).isStarNormal
    exact StarAlgHom.map_cfc (S := ℂ) q (extendZero e f) U (hgc f).continuousOn hqc
      inferInstance this
  have hkc (k : J) (f : C₀(X, ℂ)) : q (ρD f) * q (cst (ι k) (hGc k)) = 0 := by
    have hUk : q U * q (cst (ι k) (hGc k)) = q (cst (ι k) (hGc k)) := by
      rw [← map_mul, hqeq, mem_vanishing]
      change Tendsto (fun t => ι (u.unit t) * ι k - ι k) atTop (𝓝 0)
      have h := (hιc.tendsto 0).comp (u.approximate k)
      rw [map_zero] at h
      refine h.congr fun t => ?_
      change ι (u.unit t * k - k) = _
      rw [map_sub, map_mul]
    have : IsStarNormal (q U) := (hU.map q).isStarNormal
    rw [hqρ]
    exact cfc_mul_eq_zero_of_mul_eq (q U) _ hUk _ (hgc f) (hg1 f)
  let r : C₀(X, ℂ) →⋆ₙₐ[ℂ] I.Quotient := (NonUnitalStarAlgHom.ofClass q).comp ρD
  let s' (a : A) : I.Quotient := q (cst (s a) (hsc a))
  have hcomm (f : C₀(X, ℂ)) (a : A) : Commute (r f) (s' a) := by
    have hc : Commute (q U) (s' a) := by
      change q U * q (cst (s a) (hsc a)) = q (cst (s a) (hsc a)) * q U
      rw [← map_mul, ← map_mul, hqeq, mem_vanishing]
      exact u.central (s a) ⟨a, rfl⟩
    have hqU : IsSelfAdjoint (q U) := hU.map q
    have : IsStarNormal (q U) := hqU.isStarNormal
    change Commute (q (ρD f)) (s' a)
    rw [hqρ]
    exact hc.cfc (by rwa [hqU.star_eq]) _
  have hmod (x : I.Quotient) (k : J) (hx : x = q (cst (ι k) (hGc k))) (f : C₀(X, ℂ)) :
      r f * x = 0 := by
    rw [hx]
    exact hkc k f
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : C₀(X, A) →⋆ₙₐ[ℂ] I.Quotient,
      ∀ f a, Φ (scalarCoefficientSection f a) = r f * s' a := by
    refine exists_c0Hom_of_central r s' hcomm (fun c a f => ?_) (fun a b f => ?_)
      (fun a b f => ?_) (fun a f => ?_)
    · obtain ⟨k, hk⟩ := hsmul c a
      refine hmod _ k ?_ f
      change q (cst _ (hsc _)) - c • q (cst _ (hsc _)) = _
      rw [← map_smul q, ← map_sub q]
      exact congrArg q (Subtype.ext (BoundedContinuousFunction.ext fun t => hk.symm))
    · obtain ⟨k, hk⟩ := hadd a b
      refine hmod _ k ?_ f
      change q (cst _ (hsc _)) - (q (cst _ (hsc _)) + q (cst _ (hsc _))) = _
      rw [← map_add q, ← map_sub q]
      exact congrArg q (Subtype.ext (BoundedContinuousFunction.ext fun t => hk.symm))
    · obtain ⟨k, hk⟩ := hmul a b
      refine hmod _ k ?_ f
      change q (cst _ (hsc _)) - q (cst _ (hsc _)) * q (cst _ (hsc _)) = _
      rw [← map_mul q, ← map_sub q]
      exact congrArg q (Subtype.ext (BoundedContinuousFunction.ext fun t => hk.symm))
    · obtain ⟨k, hk⟩ := hstar a
      refine hmod _ k ?_ f
      change q (cst _ (hsc _)) - star (q (cst _ (hsc _))) = _
      rw [← map_star q, ← map_sub q]
      exact congrArg q (Subtype.ext (BoundedContinuousFunction.ext fun t => hk.symm))
  have hΦc : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le Φ x).trans_eq (one_mul _).symm
  have hΦim (x : C₀(X, A)) : Φ x ∈ idealImage αM ι := by
    have hcl := isClosed_idealImage αM ι hideal hrange
    refine (denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := X) (V := A)).induction_on
      (p := fun x => Φ x ∈ idealImage αM ι) x (hcl.preimage hΦc) fun w => ?_
    induction w using TensorProduct.inductionOn with
    | tmul f a =>
      rw [c0CoefficientTensor_tmul, hΦ]
      refine ⟨ρD f * cst (s a) (hsc a), idealFns_mul_mem αM ι hideal (hρι f) _, ?_⟩
      exact map_mul q _ _
    | add v w hv hw =>
      rw [map_add, map_add]
      exact (idealImage αM ι).add_mem hv hw
  obtain ⟨σ, hσc, hσI, hσ⟩ := exists_continuous_idealLift αM ι hideal hrange
  let F (x : C₀(X, A)) : contFns αM := σ ⟨Φ x, hΦim x⟩
  have hqF (x : C₀(X, A)) : q (F x) = Φ x := hσ ⟨Φ x, hΦim x⟩
  have hFc : Continuous F := hσc.comp (hΦc.subtype_mk _)
  have hFelem (f : C₀(X, ℂ)) (a : A) :
      F (scalarCoefficientSection f a) - ρD f * cst (s a) (hsc a) ∈ I.ideal := by
    refine hqeq.mp ((hqF _).trans ((hΦ f a).trans ?_))
    exact (map_mul q _ _).symm
  refine ⟨F, hFc, fun x t => hσI _ t, fun x y => ?_, fun x y => ?_,
    fun c x => ?_, fun x => ?_, ?_, ?_⟩
  · refine hqeq.mp ?_
    rw [map_mul q, hqF, hqF, hqF, map_mul Φ]
  · refine hqeq.mp ?_
    rw [map_add q, hqF, hqF, hqF, map_add Φ]
  · refine hqeq.mp ?_
    rw [map_smul q, hqF, hqF, map_smul Φ]
  · refine hqeq.mp ?_
    rw [map_star q, hqF, hqF, map_star Φ]
  · intro g x x' hx'
    have hαc : Continuous fun a : A => αA g a :=
      (AddMonoidHomClass.isometry_of_norm (αA g) (αA.norm_toMonoidHom g)).continuous
    let L (y : C₀(X, A)) : C₀(X, A) :=
      ⟨⟨fun z => αA g (y z), hαc.comp y.continuous⟩,
        (show Tendsto (fun a : A => αA g a) (𝓝 0) (𝓝 0) by
          simpa only [map_zero] using hαc.tendsto (0 : A)).comp (zero_at_infty y)⟩
    have hLx : x' = L x := ZeroAtInftyContinuousMap.ext hx'
    have hLadd (v w : C₀(X, A)) : L (v + w) = L v + L w :=
      ZeroAtInftyContinuousMap.ext fun z => map_add (αA g) (v z) (w z)
    have hLc : Continuous L := (LipschitzWith.of_dist_le_mul (K := 1) fun v w => by
      rw [NNReal.coe_one, one_mul, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
      refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun z => ?_
      change dist (αA g (v z)) (αA g (w z)) ≤ _
      rw [(AddMonoidHomClass.isometry_of_norm (αA g) (αA.norm_toMonoidHom g)).dist_eq,
        ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := v.toBCF) (g := w.toBCF) z).continuous
    let tr := translateHom αM g
    have htrc : Continuous tr := AddMonoidHomClass.continuous_of_bound tr 1 fun y =>
      (NonUnitalStarAlgHom.norm_apply_le tr y).trans_eq (one_mul _).symm
    have htrI {y : contFns αM} (hy : y ∈ I.ideal) : tr y ∈ I.ideal := by
      refine (mem_vanishing αM _).mpr ?_
      refine squeeze_zero_norm (fun t => (αM.norm_toMonoidHom g (y.val t)).le) ?_
      simpa only [norm_zero] using ((mem_vanishing αM _).mp hy).norm
    have htrq {y z : contFns αM} (h : q y = q z) : q (tr y) = q (tr z) :=
      hqeq.mpr (by rw [← map_sub tr]; exact htrI (hqeq.mp h))
    have key (y : C₀(X, A)) : Φ (L y) = q (tr (F y)) := by
      refine (denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := X) (V := A)).induction_on
        (p := fun y => Φ (L y) = q (tr (F y))) y
        (isClosed_eq (hΦc.comp hLc) (hqc.comp (htrc.comp hFc))) fun w => ?_
      induction w using TensorProduct.inductionOn with
      | tmul f a =>
        rw [c0CoefficientTensor_tmul]
        have hL : L (scalarCoefficientSection f a) = scalarCoefficientSection f (αA g a) :=
          ZeroAtInftyContinuousMap.ext fun z => αA.smul_toMonoidHom g (f z) a
        have h2 : q (tr (F (scalarCoefficientSection f a))) =
            q (tr (ρD f)) * q (tr (cst (s a) (hsc a))) := by
          rw [htrq (hqeq.mpr (hFelem f a)), map_mul tr, map_mul q]
        have hUg : q (tr U) = q U := by
          refine hqeq.mpr ((mem_vanishing αM _).mpr ?_)
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          have h := Metric.tendstoUniformlyOn_iff.mp (u.invariant {g} isCompact_singleton)
          refine Metric.tendsto_nhds.mpr fun ε hε => (h ε hε).mono fun t ht => ?_
          have h3 := ht g rfl
          rw [dist_zero_left] at h3
          rw [dist_zero_right, norm_norm]
          change ‖αM g (ι (u.unit t)) - ι (u.unit t)‖ < ε
          rwa [← hιg, ← map_sub, hιn]
        have h3 : q (tr (ρD f)) = r f := by
          have hUs : IsStarNormal (tr U) := (hU.map tr).isStarNormal
          have hqtU : IsStarNormal (q (tr U)) := ((hU.map tr).map q).isStarNormal
          have e1 : tr (ρD f) = cfc (extendZero e f) (tr U) :=
            StarAlgHom.map_cfc (S := ℂ) tr (extendZero e f) U (hgc f).continuousOn htrc
              inferInstance hUs
          have e2 : q (cfc (extendZero e f) (tr U)) = cfc (extendZero e f) (q (tr U)) :=
            StarAlgHom.map_cfc (S := ℂ) q (extendZero e f) (tr U) (hgc f).continuousOn hqc
              hUs hqtU
          rw [e1, e2, hUg, ← hqρ]
          rfl
        have h4 : r f * q (tr (cst (s a) (hsc a))) = r f * s' (αA g a) := by
          obtain ⟨k, hk⟩ := hsg g a
          have h5 : tr (cst (s a) (hsc a)) = cst (s (αA g a)) (hsc _) + cst (ι k) (hGc k) :=
            Subtype.ext (BoundedContinuousFunction.ext fun t => by
              change αM g (s a) = s (αA g a) + ι k
              rw [hk, add_sub_cancel])
          rw [h5, map_add q, mul_add, hmod _ k rfl f, add_zero]
        rw [hL, hΦ, h2, h3, h4]
      | add v w hv hw =>
        have h : q (F (c0CoefficientTensor (𝕜 := ℂ) (v + w))) =
            q (F (c0CoefficientTensor (𝕜 := ℂ) v) + F (c0CoefficientTensor (𝕜 := ℂ) w)) := by
          rw [map_add q, hqF, hqF, hqF, map_add (c0CoefficientTensor (𝕜 := ℂ)), map_add Φ]
        rw [htrq h, map_add tr, map_add q, ← hv, ← hw, map_add (c0CoefficientTensor (𝕜 := ℂ)),
          hLadd, map_add Φ]
    rw [hLx]
    exact hqeq.mp ((hqF _).trans (key x))
  · intro f a
    have h := (mem_vanishing αM _).mp (hFelem f a)
    refine h.congr fun t => ?_
    change (F _).val t - (ρD f).val t * s a = _
    rw [hρev]

end Bost.Asymptotic
