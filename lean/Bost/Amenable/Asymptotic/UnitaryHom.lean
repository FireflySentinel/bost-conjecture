module

public import Bost.Amenable.Asymptotic.CornerMultiplier
public import Bost.Amenable.Asymptotic.CircleFunction
public import Bost.Amenable.Asymptotic.C0Lift

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Asymptotic

open Analytic Statement

variable {Q A : Type*} [CStarAlgebra Q] [NonUnitalCStarAlgebra A]

theorem exists_hom_of_unitary_on (π : A →⋆ₙₐ[ℂ] Q) (v : Q) (hv : ∀ a, Commute v (π a))
    (hvs : ∀ a, Commute (star v) (π a)) (h1 : ∀ a, (star v * v - 1) * π a = 0)
    (h2 : ∀ a, (v * star v - 1) * π a = 0) :
    ∃ Φ : C₀(openCube 1, A) →⋆ₙₐ[ℂ] Q,
      (∀ a, Φ (scalarCoefficientSection circleGenerator a) = (v - 1) * π a) ∧
      (∀ S : Submodule ℂ Q, IsClosed (S : Set Q) →
        (∀ y ∈ (StarAlgebra.adjoin ℂ {v}).topologicalClosure, ∀ a, y * π a ∈ S) →
        ∀ x, Φ x ∈ S) ∧
      ∀ (τ : Q →⋆ₐ[ℂ] Q) (σ : A →⋆ₙₐ[ℂ] A), Continuous τ → Function.Surjective σ →
        (∀ a, τ (π a) = π (σ a)) → (∀ a, (τ v - v) * π a = 0) →
        ∀ x x' : C₀(openCube 1, A), (∀ y, x' y = σ (x y)) → Φ x' = τ (Φ x) := by
  have : LocallyCompactSpace (openCube 1) := isOpen_openCube_one.locallyCompactSpace
  let V : StarSubalgebra ℂ Q := (StarAlgebra.adjoin ℂ {v}).topologicalClosure
  have hVc : IsClosed (V : Set Q) := StarSubalgebra.isClosed_topologicalClosure _
  have hVcomm (y : Q) (hy : y ∈ V) (a : A) : Commute y (π a) := by
    have h : V ≤ StarSubalgebra.centralizer ℂ (range π) := by
      refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) ?_
      · rintro _ rfl
        refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_
        rintro _ ⟨b, rfl⟩
        exact ⟨(hv b).symm.eq, by rw [← map_star π]; exact (hv _).symm.eq⟩
      · rw [StarSubalgebra.coe_centralizer]
        exact Set.isClosed_centralizer _
    exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp (h hy) (π a) ⟨a, rfl⟩).1).symm
  have hvV : v ∈ V := StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.self_mem_adjoin_singleton ℂ v)
  have hsvV : star v ∈ V := star_mem hvV
  let gens : Set Q := {z | ∃ y ∈ V, ∃ a : A, z = y * π a}
  have hgmul (z w : Q) (hz : z ∈ gens) (hw : w ∈ gens) : z * w ∈ gens := by
    obtain ⟨y, hy, a, rfl⟩ := hz
    obtain ⟨y', hy', b, rfl⟩ := hw
    refine ⟨y * y', mul_mem hy hy', a * b, ?_⟩
    rw [map_mul, mul_assoc, ← mul_assoc (π a), ← (hVcomm y' hy' a).eq]
    simp only [mul_assoc]
  have hgstar (z : Q) (hz : z ∈ gens) : star z ∈ gens := by
    obtain ⟨y, hy, a, rfl⟩ := hz
    refine ⟨star y, star_mem hy, star a, ?_⟩
    rw [star_mul, ← map_star π]
    exact (hVcomm _ (star_mem hy) _).symm.eq
  let E : NonUnitalStarSubalgebra ℂ Q :=
    { carrier := Submodule.span ℂ gens
      add_mem' := fun hx hy => add_mem hx hy
      zero_mem' := zero_mem _
      smul_mem' := fun c x hx => Submodule.smul_mem _ c hx
      mul_mem' := fun {x y} hx hy => by
        induction hx using Submodule.span_induction with
        | mem x hx =>
          induction hy using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span (hgmul x y hx hy)
          | zero =>
            rw [mul_zero]
            exact zero_mem _
          | add y z _ _ hy hz =>
            rw [mul_add]
            exact add_mem hy hz
          | smul c y _ hy =>
            rw [mul_smul_comm]
            exact Submodule.smul_mem _ c hy
        | zero =>
          rw [zero_mul]
          exact zero_mem _
        | add x z _ _ hx hz =>
          rw [add_mul]
          exact add_mem hx hz
        | smul c x _ hx =>
          rw [smul_mul_assoc]
          exact Submodule.smul_mem _ c hx
      star_mem' := fun {x} hx => by
        change star x ∈ Submodule.span ℂ gens
        induction hx using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span (hgstar x hx)
        | zero =>
          rw [star_zero]
          exact zero_mem _
        | add x z _ _ hx hz =>
          rw [star_add]
          exact add_mem hx hz
        | smul c x _ hx =>
          rw [star_smul]
          exact Submodule.smul_mem _ _ hx }
  let D := E.topologicalClosure
  have hDc : IsClosed (D : Set Q) := E.isClosed_topologicalClosure
  have : IsClosed (D : Set Q) := hDc
  have hgD (z : Q) (hz : z ∈ gens) : z ∈ D :=
    E.le_topologicalClosure (Submodule.subset_span hz)
  have hπD (a : A) : π a ∈ D := hgD _ ⟨1, one_mem _, a, (one_mul _).symm⟩
  have hDind (P : Q → Prop) (hP : IsClosed {d | P d}) (h0 : P 0)
      (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : ℂ) x, P x → P (c • x))
      (hg : ∀ y ∈ V, ∀ a, P (y * π a)) (d : Q) (hd : d ∈ D) : P d := by
    have h : (E : Set Q) ⊆ {d | P d} := by
      intro z hz
      change z ∈ Submodule.span ℂ gens at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨y, hy, a, rfl⟩ := hz
        exact hg y hy a
      | zero => exact h0
      | add x y _ _ hx hy => exact hadd _ _ hx hy
      | smul c x _ hx => exact hsmul _ _ hx
    exact closure_minimal h hP hd
  have hVl (y : Q) (hy : y ∈ V) (d : Q) (hd : d ∈ D) : y * d ∈ D := by
    refine hDind (fun d => y * d ∈ D) (hDc.preimage (continuous_const_mul y)) ?_ ?_ ?_ ?_ d hd
    · rw [mul_zero]
      exact zero_mem D
    · intro x z hx hz
      rw [mul_add]
      exact add_mem hx hz
    · intro c x hx
      rw [mul_smul_comm]
      exact SMulMemClass.smul_mem c hx
    · intro z hz a
      exact hgD _ ⟨y * z, mul_mem hy hz, a, (mul_assoc _ _ _).symm⟩
  have hVr (y : Q) (hy : y ∈ V) (d : Q) (hd : d ∈ D) : d * y ∈ D := by
    have h := star_mem (hVl (star y) (star_mem hy) (star d) (star_mem hd))
    rwa [star_mul, star_star, star_star] at h
  let j (y : Q) (hy : y ∈ V) : 𝓜(ℂ, D) :=
    { toProd :=
        (LinearMap.mkContinuous
          { toFun := fun d : D => (⟨y * d.val, hVl y hy d.val d.property⟩ : D)
            map_add' := fun a b => Subtype.ext (mul_add _ _ _)
            map_smul' := fun c a => Subtype.ext (mul_smul_comm _ _ _) } ‖y‖
          fun d => norm_mul_le y d.val,
        LinearMap.mkContinuous
          { toFun := fun d : D => (⟨d.val * y, hVr y hy d.val d.property⟩ : D)
            map_add' := fun a b => Subtype.ext (add_mul _ _ _)
            map_smul' := fun c a => Subtype.ext (smul_mul_assoc _ _ _) } ‖y‖
          fun d => (norm_mul_le d.val y).trans_eq (mul_comm _ _))
      central := fun a b => Subtype.ext (mul_assoc a.val y b.val) }
  have hjf (y : Q) (hy : y ∈ V) (d : D) : ((j y hy).fst d).val = y * d.val := rfl
  have hjs (y : Q) (hy : y ∈ V) (d : D) : ((j y hy).snd d).val = d.val * y := rfl
  let m : 𝓜(ℂ, D) := j v hvV
  have hstarm : star m = j (star v) hsvV := by
    refine DoubleCentralizer.ext _ _ _ _ (Prod.ext ?_ ?_)
    · refine ContinuousLinearMap.ext fun d => Subtype.ext ?_
      change star (star d.val * v) = star v * d.val
      rw [star_mul, star_star]
    · refine ContinuousLinearMap.ext fun d => Subtype.ext ?_
      change star (v * star d.val) = d.val * star v
      rw [star_mul, star_star]
  have hzero (w : Q) (hw : ∀ a, w * π a = 0) (hw' : ∀ a, π a * w = 0) (d : Q) (hd : d ∈ D) :
      w * d = 0 ∧ d * w = 0 := by
    refine hDind (fun d => w * d = 0 ∧ d * w = 0)
      ((isClosed_eq (continuous_const_mul w) continuous_const).inter
        (isClosed_eq (continuous_mul_const w) continuous_const))
      ⟨mul_zero _, zero_mul _⟩ (fun x z hx hz => ?_) (fun c x hx => ?_) (fun y hy a => ?_) d hd
    · exact ⟨by rw [mul_add, hx.1, hz.1, add_zero], by rw [add_mul, hx.2, hz.2, add_zero]⟩
    · exact ⟨by rw [mul_smul_comm, hx.1, smul_zero], by rw [smul_mul_assoc, hx.2, smul_zero]⟩
    · constructor
      · rw [(hVcomm y hy a).eq, ← mul_assoc, hw, zero_mul]
      · rw [mul_assoc, hw', mul_zero]
  have hc1 (a : A) : Commute (star v * v - 1) (π a) :=
    ((hvs a).mul_left (hv a)).sub_left (Commute.one_left _)
  have hc2 (a : A) : Commute (v * star v - 1) (π a) :=
    ((hv a).mul_left (hvs a)).sub_left (Commute.one_left _)
  have hu1 (d : Q) (hd : d ∈ D) := hzero (star v * v - 1) h1
    (fun a => (hc1 a).symm.eq.trans (h1 a)) d hd
  have hu2 (d : Q) (hd : d ∈ D) := hzero (v * star v - 1) h2
    (fun a => (hc2 a).symm.eq.trans (h2 a)) d hd
  have hmm : star m * m = 1 ∧ m * star m = 1 := by
    rw [hstarm]
    constructor
    · refine DoubleCentralizer.ext _ _ _ _ (Prod.ext ?_ ?_)
      · refine ContinuousLinearMap.ext fun d => Subtype.ext ?_
        change star v * (v * d.val) = d.val
        rw [← mul_assoc, ← sub_eq_zero]
        have h := (hu1 d.val d.property).1
        rwa [sub_mul, one_mul] at h
      · refine ContinuousLinearMap.ext fun d => Subtype.ext ?_
        change d.val * star v * v = d.val
        rw [mul_assoc, ← sub_eq_zero]
        have h := (hu1 d.val d.property).2
        rwa [mul_sub, mul_one] at h
    · refine DoubleCentralizer.ext _ _ _ _ (Prod.ext ?_ ?_)
      · refine ContinuousLinearMap.ext fun d => Subtype.ext ?_
        change v * (star v * d.val) = d.val
        rw [← mul_assoc, ← sub_eq_zero]
        have h := (hu2 d.val d.property).1
        rwa [sub_mul, one_mul] at h
      · refine ContinuousLinearMap.ext fun d => Subtype.ext ?_
        change d.val * v * star v = d.val
        rw [mul_assoc, ← sub_eq_zero]
        have h := (hu2 d.val d.property).2
        rwa [mul_sub, mul_one] at h
  have : IsStarNormal m := ⟨hmm.1.trans hmm.2.symm⟩
  have hspec : spectrum ℂ m ⊆ Metric.sphere 0 1 :=
    Unitary.spectrum_subset_circle ⟨m, Unitary.mem_iff.mpr hmm⟩
  let ρ : C₀(openCube 1, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, D) := circleCalculus m hspec
  let πD : A →⋆ₙₐ[ℂ] D :=
    { toFun := fun a => ⟨π a, hπD a⟩
      map_smul' := fun c a => Subtype.ext (map_smul π c a)
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun a b => Subtype.ext (map_add π a b)
      map_mul' := fun a b => Subtype.ext (map_mul π a b)
      map_star' := fun a => Subtype.ext (map_star π a) }
  let c : D →⋆ₙₐ[ℂ] 𝓜(ℂ, D) := DoubleCentralizer.coeHom
  let πM : A →⋆ₙₐ[ℂ] 𝓜(ℂ, D) := c.comp πD
  have hmc (a : A) : Commute m (πM a) := by
    change m * (πD a : 𝓜(ℂ, D)) = (πD a : 𝓜(ℂ, D)) * m
    rw [multiplier_mul_coe, coe_mul_multiplier]
    exact congrArg _ (Subtype.ext (hv a).eq)
  have hmsc (a : A) : Commute (star m) (πM a) := by
    change star m * (πD a : 𝓜(ℂ, D)) = (πD a : 𝓜(ℂ, D)) * star m
    rw [multiplier_mul_coe, coe_mul_multiplier, hstarm]
    exact congrArg _ (Subtype.ext (hvs a).eq)
  have hρπ (f : C₀(openCube 1, ℂ)) (a : A) : ρ f * πM a = πM a * ρ f :=
    (Commute.cfc (hmc a) (hmsc a) (circleFunction f)).eq
  let Ψ := c0Lift ρ πM hρπ
  have hΨ (f : C₀(openCube 1, ℂ)) (a : A) :
      Ψ (scalarCoefficientSection f a) = (((ρ f).fst (πD a) : D) : 𝓜(ℂ, D)) :=
    (c0Lift_scalarCoefficientSection ρ πM hρπ f a).trans (multiplier_mul_coe _ _)
  have hci : Isometry c := AddMonoidHomClass.isometry_of_norm c
    (NonUnitalStarAlgHom.norm_map c coeHom_injective)
  have hΨc : Continuous Ψ := AddMonoidHomClass.continuous_of_bound Ψ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le Ψ x).trans_eq (one_mul _).symm
  have hdense (P : C₀(openCube 1, A) → Prop) (hP : IsClosed {x | P x})
      (he : ∀ (f : C₀(openCube 1, ℂ)) (a : A), P (scalarCoefficientSection f a)) (hadd : ∀ x y, P x → P y → P (x + y))
      (x : C₀(openCube 1, A)) : P x := by
    refine (denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := openCube 1) (V := A)).induction_on x hP
      fun w => ?_
    induction w using TensorProduct.inductionOn with
    | tmul f a =>
      rw [c0CoefficientTensor_tmul]
      exact he f a
    | add x y hx hy =>
      rw [map_add]
      exact hadd _ _ hx hy
  have hrange (x : C₀(openCube 1, A)) : ∃ d : D, c d = Ψ x := by
    refine hdense (fun x => ∃ d : D, c d = Ψ x) ?_ (fun f a => ⟨_, (hΨ f a).symm⟩)
      (fun x y ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, ha, hb]⟩) x
    exact hci.isClosedEmbedding.isClosed_range.preimage hΨc
  choose Φ' hΦ' using hrange
  have hinj : Function.Injective c := coeHom_injective
  have heq (x : C₀(openCube 1, A)) (d : D) (h : c d = Ψ x) : Φ' x = d :=
    hinj ((hΦ' x).trans h.symm)
  let Φ : C₀(openCube 1, A) →⋆ₙₐ[ℂ] Q :=
    { toFun := fun x => (Φ' x).val
      map_smul' := fun r x => congrArg Subtype.val (heq (r • x) (r • Φ' x)
        (by rw [map_smul c, hΦ', map_smul Ψ]))
      map_zero' := congrArg Subtype.val (heq 0 0 (by rw [map_zero c, map_zero Ψ]))
      map_add' := fun x y => congrArg Subtype.val (heq (x + y) (Φ' x + Φ' y)
        (by rw [map_add c, hΦ', hΦ', map_add Ψ]))
      map_mul' := fun x y => congrArg Subtype.val (heq (x * y) (Φ' x * Φ' y)
        (by rw [map_mul c, hΦ', hΦ', map_mul Ψ]))
      map_star' := fun x => congrArg Subtype.val (heq (star x) (star (Φ' x))
        (by rw [map_star c, hΦ', map_star Ψ])) }
  have hΦe (f : C₀(openCube 1, ℂ)) (a : A) :
      Φ (scalarCoefficientSection f a) = ((ρ f).fst (πD a)).val :=
    congrArg Subtype.val (heq _ _ (hΨ f a).symm)
  refine ⟨Φ, fun a => ?_, fun S hS hSg x => ?_, fun τ σ hτ hσ hτπ hτv x x' hx' => ?_⟩
  · rw [hΦe]
    have h : ρ circleGenerator = m - 1 := circleCalculus_generator m hspec
    rw [h]
    change v * π a - π a = (v - 1) * π a
    rw [sub_mul, one_mul]
  · exact hDind (fun d => d ∈ S) hS (zero_mem S) (fun _ _ => add_mem)
      (fun r _ h => S.smul_mem r h) hSg _ (Φ' x).property
  · have hτv' (a : A) : τ v * π a = v * π a := by
      have h := hτv a
      rwa [sub_mul, sub_eq_zero] at h
    have hτcomm (a : A) : Commute (τ v) (π a) := by
      obtain ⟨b, rfl⟩ := hσ a
      rw [← hτπ]
      exact (hv b).map τ
    have hτvs (a : A) : τ (star v) * π a = star v * π a := by
      have h := congrArg star (hτv' (star a))
      rw [star_mul, star_mul, ← map_star π, star_star, ← map_star τ] at h
      have h' : Commute (τ (star v)) (π a) := by
        obtain ⟨b, rfl⟩ := hσ a
        rw [← hτπ]
        exact (hvs b).map τ
      rw [h'.eq, (hvs a).eq]
      exact h
    have hτV (y : Q) (hy : y ∈ V) (b : A) : τ y * π b = y * π b := by
      let W : StarSubalgebra ℂ Q :=
        { carrier := {y | (∀ b, τ y * π b = y * π b) ∧ (∀ b, Commute y (π b)) ∧
            (∀ b, τ (star y) * π b = star y * π b) ∧ (∀ b, Commute (star y) (π b))}
          mul_mem' := fun {y z} hy hz => by
            have key (y z : Q) (hy : ∀ b, τ y * π b = y * π b) (hz : ∀ b, τ z * π b = z * π b)
                (hzc : ∀ b, Commute z (π b)) (b : A) : τ (y * z) * π b = y * z * π b := by
              rw [map_mul, mul_assoc, hz, (hzc b).eq, ← mul_assoc, hy, mul_assoc, ← (hzc b).eq,
                ← mul_assoc]
            refine ⟨key y z hy.1 hz.1 hz.2.1, fun b => (hy.2.1 b).mul_left (hz.2.1 b), ?_, ?_⟩
            · intro b
              rw [star_mul]
              exact key _ _ hz.2.2.1 hy.2.2.1 hy.2.2.2 b
            · intro b
              rw [star_mul]
              exact (hz.2.2.2 b).mul_left (hy.2.2.2 b)
          add_mem' := fun {y z} hy hz =>
            ⟨fun b => by rw [map_add, add_mul, add_mul, hy.1, hz.1],
              fun b => (hy.2.1 b).add_left (hz.2.1 b),
              fun b => by rw [star_add, map_add, add_mul, add_mul, hy.2.2.1, hz.2.2.1],
              fun b => by
                rw [star_add]
                exact (hy.2.2.2 b).add_left (hz.2.2.2 b)⟩
          algebraMap_mem' := fun r => by
            refine ⟨fun b => by rw [AlgHomClass.commutes], fun b => Algebra.commutes r _,
              fun b => ?_, fun b => ?_⟩
            · rw [← algebraMap_star_comm, AlgHomClass.commutes]
            · rw [← algebraMap_star_comm]
              exact Algebra.commutes _ _
          star_mem' := fun {y} hy =>
            ⟨hy.2.2.1, hy.2.2.2, fun b => by rw [star_star]; exact hy.1 b,
              fun b => by rw [star_star]; exact hy.2.1 b⟩ }
      have hWc : IsClosed (W : Set Q) := by
        have h : (W : Set Q) = (⋂ b, {y | τ y * π b = y * π b}) ∩
            (⋂ b, {y | y * π b = π b * y}) ∩ (⋂ b, {y | τ (star y) * π b = star y * π b}) ∩
            (⋂ b, {y | star y * π b = π b * star y}) := by
          ext y
          simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, and_assoc]
          exact Iff.rfl
        rw [h]
        refine ((IsClosed.inter (IsClosed.inter ?_ ?_) ?_).inter ?_)
        · exact isClosed_iInter fun b =>
            isClosed_eq (hτ.mul continuous_const) (continuous_mul_const _)
        · exact isClosed_iInter fun b =>
            isClosed_eq (continuous_mul_const _) (continuous_const_mul _)
        · exact isClosed_iInter fun b => isClosed_eq ((hτ.comp continuous_star).mul continuous_const)
            (continuous_star.mul continuous_const)
        · exact isClosed_iInter fun b => isClosed_eq (continuous_star.mul continuous_const)
            (continuous_const.mul continuous_star)
      have hle : V ≤ W := by
        refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hWc
        rintro _ rfl
        exact ⟨hτv', hv, hτvs, hvs⟩
      exact (hle hy).1 b
    have hτD (d : Q) (hd : d ∈ D) : τ d ∈ D := by
      refine hDind (fun d => τ d ∈ D) (hDc.preimage hτ) ?_ ?_ ?_ ?_ d hd
      · rw [map_zero]
        exact zero_mem D
      · intro x y hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro r x hx
        rw [map_smul]
        exact SMulMemClass.smul_mem r hx
      · intro y hy a
        rw [map_mul, hτπ, hτV y hy]
        exact hgD _ ⟨y, hy, σ a, rfl⟩
    let τD (d : D) : D := ⟨τ d.val, hτD _ d.property⟩
    have hτDc : Continuous τD := (hτ.comp continuous_subtype_val).subtype_mk _
    have hτv1 (d : Q) (hd : d ∈ D) : τ (v * d) = v * τ d ∧ τ (d * v) = τ d * v := by
      refine hDind (fun d => τ (v * d) = v * τ d ∧ τ (d * v) = τ d * v)
        ((isClosed_eq (hτ.comp (continuous_const_mul v)) (hτ.const_mul v)).inter
          (isClosed_eq (hτ.comp (continuous_mul_const v)) (hτ.mul_const v)))
        (by simp only [mul_zero, zero_mul, map_zero, and_self]) (fun x y hx hy => ?_)
        (fun r x hx => ?_) (fun y hy a => ?_) d hd
      · exact ⟨by rw [mul_add, map_add, hx.1, hy.1, map_add, mul_add],
          by rw [add_mul, map_add, hx.2, hy.2, map_add, add_mul]⟩
      · exact ⟨by rw [mul_smul_comm, map_smul, hx.1, map_smul, mul_smul_comm],
          by rw [smul_mul_assoc, map_smul, hx.2, map_smul, smul_mul_assoc]⟩
      · have h3 : τ (y * π a) = y * π (σ a) := by rw [map_mul, hτπ, hτV y hy]
        constructor
        · rw [← mul_assoc, map_mul, hτπ, hτV _ (mul_mem hvV hy), h3, mul_assoc]
        · have h4 : y * π a * v = y * v * π a := by
            rw [mul_assoc, ← (hv a).eq, ← mul_assoc]
          rw [h4, map_mul, hτπ, hτV _ (mul_mem hy hvV), h3, mul_assoc y (π (σ a)), ← (hv _).eq,
            ← mul_assoc]
    let P : StarSubalgebra ℂ 𝓜(ℂ, D) :=
      { carrier := {n | (∀ d, τD (n.fst d) = n.fst (τD d)) ∧ (∀ d, τD (n.snd d) = n.snd (τD d))}
        mul_mem' := fun {a b} ha hb =>
          ⟨fun d => by
            change τD (a.fst (b.fst d)) = a.fst (b.fst (τD d))
            rw [ha.1, hb.1],
          fun d => by
            change τD (b.snd (a.snd d)) = b.snd (a.snd (τD d))
            rw [hb.2, ha.2]⟩
        add_mem' := fun {a b} ha hb =>
          ⟨fun d => by
            have h (x y : D) : τD (x + y) = τD x + τD y := Subtype.ext (map_add τ x.val y.val)
            change τD (a.fst d + b.fst d) = a.fst (τD d) + b.fst (τD d)
            rw [h, ha.1, hb.1],
          fun d => by
            have h (x y : D) : τD (x + y) = τD x + τD y := Subtype.ext (map_add τ x.val y.val)
            change τD (a.snd d + b.snd d) = a.snd (τD d) + b.snd (τD d)
            rw [h, ha.2, hb.2]⟩
        algebraMap_mem' := fun r =>
          ⟨fun d => Subtype.ext (by
            change τ (r • d.val) = r • τ d.val
            rw [map_smul]),
          fun d => Subtype.ext (by
            change τ (r • d.val) = r • τ d.val
            rw [map_smul])⟩
        star_mem' := fun {n} hn => by
          have hs (d : D) : τD (star d) = star (τD d) := Subtype.ext (map_star τ d.val)
          refine ⟨fun d => ?_, fun d => ?_⟩
          · change τD (star (n.snd (star d))) = star (n.snd (star (τD d)))
            rw [hs, hn.2, hs]
          · change τD (star (n.fst (star d))) = star (n.fst (star (τD d)))
            rw [hs, hn.1, hs] }
    have hPc : IsClosed (P : Set 𝓜(ℂ, D)) := by
      have hc : Continuous
          (DoubleCentralizer.toProdMulOpposite : 𝓜(ℂ, D) → (D →L[ℂ] D) × (D →L[ℂ] D)ᵐᵒᵖ) :=
        DoubleCentralizer.isUniformEmbedding_toProdMulOpposite.uniformContinuous.continuous
      have h1 : Continuous fun n : 𝓜(ℂ, D) => (DoubleCentralizer.toProdMulOpposite n).1 :=
        continuous_fst.comp hc
      have h2 : Continuous fun n : 𝓜(ℂ, D) =>
          MulOpposite.unop (DoubleCentralizer.toProdMulOpposite n).2 :=
        MulOpposite.continuous_unop.comp (continuous_snd.comp hc)
      have hf (d : D) : Continuous fun n : 𝓜(ℂ, D) => n.fst d :=
        ((ContinuousLinearMap.apply ℂ D d).continuous.comp h1 :)
      have hs (d : D) : Continuous fun n : 𝓜(ℂ, D) => n.snd d :=
        ((ContinuousLinearMap.apply ℂ D d).continuous.comp h2 :)
      have h : (P : Set 𝓜(ℂ, D)) = (⋂ d, {n | τD (n.fst d) = n.fst (τD d)}) ∩
          ⋂ d, {n | τD (n.snd d) = n.snd (τD d)} := by
        ext n
        simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
        exact Iff.rfl
      rw [h]
      exact IsClosed.inter (isClosed_iInter fun d => isClosed_eq (hτDc.comp (hf d)) (hf _))
        (isClosed_iInter fun d => isClosed_eq (hτDc.comp (hs d)) (hs _))
    have hmP : m ∈ P := ⟨fun d => Subtype.ext (hτv1 d.val d.property).1,
      fun d => Subtype.ext (hτv1 d.val d.property).2⟩
    have hρP (f : C₀(openCube 1, ℂ)) : ρ f ∈ P :=
      StarAlgebra.elemental.le_of_mem hPc hmP (cfc_mem_elemental (circleFunction f) m)
    have key : ∀ x x' : C₀(openCube 1, A), (∀ y, x' y = σ (x y)) → Φ x' = τ (Φ x) := by
      have hσc : Continuous σ := AddMonoidHomClass.continuous_of_bound σ 1 fun a =>
        (NonUnitalStarAlgHom.norm_apply_le σ a).trans_eq (one_mul _).symm
      let L (y : C₀(openCube 1, A)) : C₀(openCube 1, A) :=
        ⟨⟨fun z => σ (y z), hσc.comp y.continuous⟩,
          (show Tendsto σ (𝓝 0) (𝓝 0) by simpa only [map_zero] using hσc.tendsto (0 : A)).comp
            (zero_at_infty y)⟩
      have hLadd (a b : C₀(openCube 1, A)) : L (a + b) = L a + L b :=
        ZeroAtInftyContinuousMap.ext fun z => map_add σ (a z) (b z)
      have hLc : Continuous L := (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
        rw [NNReal.coe_one, one_mul, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
        refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun z => ?_
        change dist (σ (a z)) (σ (b z)) ≤ _
        refine le_trans ?_ (ZeroAtInftyContinuousMap.dist_toBCF_eq_dist (f := a) (g := b) ▸
          BoundedContinuousFunction.dist_coe_le_dist (f := a.toBCF) (g := b.toBCF) z)
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact NonUnitalStarAlgHom.norm_apply_le σ _).continuous
      have hΦc : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ 1 fun x =>
        (NonUnitalStarAlgHom.norm_apply_le Φ x).trans_eq (one_mul _).symm
      have hL (x : C₀(openCube 1, A)) : Φ (L x) = τ (Φ x) := by
        refine hdense (fun x => Φ (L x) = τ (Φ x))
          (isClosed_eq (hΦc.comp hLc) (hτ.comp hΦc)) (fun f a => ?_) (fun a b ha hb => ?_) x
        · have h : L (scalarCoefficientSection f a) = scalarCoefficientSection f (σ a) :=
            ZeroAtInftyContinuousMap.ext fun z => map_smul σ (f z) a
          have hσa : τD (πD a) = πD (σ a) := Subtype.ext (hτπ a)
          rw [h, hΦe, hΦe, ← hσa, ← (hρP f).1]
        · rw [hLadd, map_add, ha, hb, map_add Φ, map_add τ]
      intro x x' h
      rw [show x' = L x from ZeroAtInftyContinuousMap.ext h]
      exact hL x
    exact key x x' hx'

end Bost.Asymptotic
