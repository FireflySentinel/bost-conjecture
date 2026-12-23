module

public import Bost.Amenable.Asymptotic.UnitaryHom
public import Bost.Amenable.Asymptotic.RangeIdeal
public import Bost.Amenable.Asymptotic.QuotientRange
public import Bost.Amenable.Asymptotic.ContinuousElements
public import Definitions.Statement.Algebra

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement OAI.Pureness

variable {G J M A : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra J] [CStarAlgebra M] [NonUnitalCStarAlgebra A]

theorem exists_evenLift (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)
    (hι : Function.Injective ι) (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hinv : ∀ g k, αM g (ι k) ∈ range ι) (αA : IsometricAction ℂ G A) [αA.StronglyContinuous]
    [αA.PreservesStar] (π : A →⋆ₙₐ[ℂ] M) (hπg : ∀ g a, αM g (π a) = π (αA g a)) (F : M)
    (hiso : ∀ a, π a * (star F * F - 1) ∈ range ι)
    (hcoiso : ∀ a, π a * (F * star F - 1) ∈ range ι)
    (htr : ∀ g a, π a * (αM g F - F) ∈ range ι) (hcomm : ∀ a, π a * F - F * π a ∈ range ι)
    (hcont : ∀ a, Continuous fun g : G => π a * (αM g F - F)) :
    ∃ s : Susp 1 A → M, (∀ x, Continuous fun g : G => αM g (s x)) ∧
      (∀ x y, s (x * y) - s x * s y ∈ range ι) ∧
      (∀ x y, s (x + y) - (s x + s y) ∈ range ι) ∧
      (∀ (c : ℂ) x, s (c • x) - c • s x ∈ range ι) ∧
      (∀ x, s (star x) - star (s x) ∈ range ι) ∧
      (∀ g x, αM g (s x) - s (suspensionAction αA 1 g x) ∈ range ι) ∧
      ∀ a, s (scalarCoefficientSection circleGenerator a) - (F - 1) * π a ∈ range ι := by
  let : PartialOrder M := CStarAlgebra.spectralOrder _
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing _
  obtain ⟨K, hK⟩ := exists_rangeIdeal ι hι hideal
  let q := K.quotientStarHom
  have hqc : Continuous q := K.quotientStarHom_continuous
  have hq {x y : M} (h : x - y ∈ range ι) : q x = q y := by
    rw [← sub_eq_zero, ← map_sub, K.quotientStarHom_eq_zero]
    exact (hK _).mpr h
  have hq' {x y : M} (h : q x = q y) : x - y ∈ range ι := by
    rw [← sub_eq_zero, ← map_sub, K.quotientStarHom_eq_zero] at h
    exact (hK _).mp h
  have hq0 {x : M} (h : x ∈ range ι) : q x = 0 := (hq (by rwa [sub_zero])).trans (map_zero q)
  have hqs : Function.Surjective q := K.quotientMap_surjective
  have hτ (g : G) : ∃ τ : K.Quotient →⋆ₐ[ℂ] K.Quotient, Continuous τ ∧ ∀ m, τ (q m) = q (αM g m) := by
    let r := Function.surjInv hqs
    have hr (z) : q (r z) = z := Function.surjInv_eq hqs z
    have hwd (m m' : M) (h : q m = q m') : q (αM g m) = q (αM g m') := by
      obtain ⟨k, hk⟩ := hq' h
      refine hq ?_
      rw [← map_sub, ← hk]
      exact hinv g k
    have hτq (m : M) : q (αM g (r (q m))) = q (αM g m) := hwd _ _ (hr _)
    let τ : K.Quotient →⋆ₐ[ℂ] K.Quotient :=
      { toFun := fun z => q (αM g (r z))
        map_one' := by
          rw [← map_one q, hτq, map_one (αM g)]
        map_mul' := fun a b => by
          obtain ⟨x, rfl⟩ := hqs a
          obtain ⟨y, rfl⟩ := hqs b
          rw [← map_mul q, hτq, hτq, hτq, map_mul (αM g), map_mul q]
        map_zero' := by
          rw [← map_zero q, hτq, map_zero (αM g)]
        map_add' := fun a b => by
          obtain ⟨x, rfl⟩ := hqs a
          obtain ⟨y, rfl⟩ := hqs b
          rw [← map_add q, hτq, hτq, hτq, map_add (αM g), map_add q]
        commutes' := fun c => by
          have h : algebraMap ℂ K.Quotient c = q (algebraMap ℂ M c) := (AlgHomClass.commutes q c).symm
          rw [h, hτq, Algebra.algebraMap_eq_smul_one, αM.smul_toMonoidHom, map_one]
        map_star' := fun a => by
          obtain ⟨x, rfl⟩ := hqs a
          rw [← map_star q, hτq, hτq, IsometricAction.PreservesStar.map_star (α := αM), map_star q] }
    exact ⟨τ, AddMonoidHomClass.continuous_of_bound τ 1 fun z =>
      (NonUnitalStarAlgHom.norm_apply_le τ z).trans_eq (one_mul _).symm, hτq⟩
  choose τ hτc hτq using hτ
  let v := q F
  let πQ : A →⋆ₙₐ[ℂ] K.Quotient := (NonUnitalStarAlgHom.ofClass q).comp π
  have hπQ (a : A) : πQ a = q (π a) := rfl
  have hv (a : A) : Commute v (πQ a) := by
    change q F * q (π a) = q (π a) * q F
    rw [← map_mul, ← map_mul]
    refine (hq ?_).symm
    exact hcomm a
  have hvs (a : A) : Commute (star v) (πQ a) := by
    have h := congrArg star (hv (star a)).eq
    rw [star_mul, star_mul, ← map_star πQ, star_star] at h
    exact h.symm
  have hann (w : M) (h : ∀ a, π a * w ∈ range ι) (hc : ∀ a, Commute (q w) (πQ a)) (a : A) :
      q w * πQ a = 0 := by
    rw [(hc a).eq, hπQ, ← map_mul]
    exact hq0 (h a)
  have h1 (a : A) : (star v * v - 1) * πQ a = 0 := by
    have h : star v * v - 1 = q (star F * F - 1) := by
      rw [map_sub, map_mul, map_star, map_one]
    rw [h]
    refine hann _ hiso (fun b => ?_) a
    rw [← h]
    exact ((hvs b).mul_left (hv b)).sub_left (Commute.one_left _)
  have h2 (a : A) : (v * star v - 1) * πQ a = 0 := by
    have h : v * star v - 1 = q (F * star F - 1) := by
      rw [map_sub, map_mul, map_star, map_one]
    rw [h]
    refine hann _ hcoiso (fun b => ?_) a
    rw [← h]
    exact ((hv b).mul_left (hvs b)).sub_left (Commute.one_left _)
  have hτπ (g : G) (a : A) : τ g (πQ a) = πQ (αA g a) := by
    rw [hπQ, hτq, hπg]
    rfl
  have hαAs (g : G) : Function.Surjective (αA g) := fun a => ⟨(αA.toMonoidHom g).symm a,
    (αA.toMonoidHom g).apply_symm_apply a⟩
  have hτv (g : G) (a : A) : (τ g v - v) * πQ a = 0 := by
    have h : τ g v - v = q (αM g F - F) := by
      rw [map_sub, ← hτq]
    have hc (b : A) : Commute (τ g v) (πQ b) := by
      obtain ⟨b', rfl⟩ := hαAs g b
      rw [← hτπ]
      exact (hv b').map (τ g)
    rw [h]
    refine hann _ (htr g) (fun b => ?_) a
    rw [← h]
    exact (hc b).sub_left (hv b)
  obtain ⟨Φ, hΦg, hΦS, hΦτ⟩ := exists_hom_of_unitary_on πQ v hv hvs h1 h2
  have hπc (a : A) : π a ∈ contElems αM := by
    change Continuous fun g : G => αM g (π a)
    simp only [hπg]
    exact (AddMonoidHomClass.continuous_of_bound π 1 fun x =>
      (NonUnitalStarAlgHom.norm_apply_le π x).trans_eq (one_mul _).symm).comp
      (IsometricAction.StronglyContinuous.continuous_orbit (α := αA) a)
  have hπF (a : A) : π a * F ∈ contElems αM := by
    have hπαc : Continuous fun g : G => π (αA g a) :=
      (AddMonoidHomClass.continuous_of_bound π 1 fun x =>
        (NonUnitalStarAlgHom.norm_apply_le π x).trans_eq (one_mul _).symm).comp
        (IsometricAction.StronglyContinuous.continuous_orbit (α := αA) a)
    have h (g : G) : αM g (π a * F) = π (αA g a) * F + π (αA g a) * (αM g F - F) := by
      rw [map_mul, hπg, mul_sub, add_sub_cancel]
    change Continuous fun g : G => αM g (π a * F)
    simp only [h]
    refine (hπαc.mul continuous_const).add (continuous_iff_continuousAt.mpr fun g₀ => ?_)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hw (g : G) : ‖αM g F - F‖ ≤ ‖F‖ + ‖F‖ :=
      (norm_sub_le _ _).trans_eq (by rw [αM.norm_toMonoidHom])
    have e1 : Tendsto (fun g : G => ‖π (αA g a) - π (αA g₀ a)‖ * (‖F‖ + ‖F‖)) (𝓝 g₀) (𝓝 0) := by
      have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hπαc.tendsto g₀)).mul_const (‖F‖ + ‖F‖)
      rwa [zero_mul] at h
    have e2 : Tendsto (fun g : G => ‖π (αA g₀ a) * (αM g F - F) - π (αA g₀ a) * (αM g₀ F - F)‖)
        (𝓝 g₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((hcont (αA g₀ a)).tendsto g₀)
    have e3 := e1.add e2
    rw [add_zero] at e3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) e3
    refine (norm_sub_le_norm_sub_add_norm_sub _ (π (αA g₀ a) * (αM g F - F)) _).trans
      (add_le_add ?_ le_rfl)
    rw [← sub_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hw g) (norm_nonneg _))
  let : PartialOrder (contElems αM) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (contElems αM) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨I, hI⟩ : ∃ I : ClosedStarIdeal (contElems αM), ∀ x, x ∈ I.ideal ↔ x.val ∈ K.ideal := by
    have hE (x : contElems αM) : x ∈ K.ideal.comap (contElems αM).subtype ↔ x.val ∈ K.ideal :=
      TwoSidedIdeal.mem_comap _
    refine ⟨⟨K.ideal.comap (contElems αM).subtype, fun {x} hx => (hE _).mpr
      (K.star_mem ((hE x).mp hx)), ?_⟩, hE⟩
    have h : (K.ideal.comap (contElems αM).subtype : Set (contElems αM)) =
        (fun x : contElems αM => x.val) ⁻¹' (K.ideal : Set M) := Set.ext hE
    rw [h]
    exact K.isClosed.preimage continuous_subtype_val
  let C : Submodule ℂ K.Quotient :=
    (contElems αM).toSubalgebra.toSubmodule.map q.toAlgHom.toLinearMap
  have hCm (m : M) (hm : m ∈ contElems αM) : q m ∈ C := ⟨m, hm, rfl⟩
  have hCc : IsClosed (C : Set K.Quotient) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hS : IsClosed (I.quotientStarHom '' (univ : Set (contElems αM))) := by
      rw [image_univ, (show Function.Surjective I.quotientStarHom from
        I.quotientMap_surjective).range_eq]
      exact isClosed_univ
    obtain ⟨z, -, hz⟩ := exists_mem_of_quotient_approximation I K (contElems αM).subtype
      (fun x => (hI x).symm) univ hS y fun ε hε => by
        obtain ⟨_, ⟨m, hm, rfl⟩, h⟩ := Metric.mem_closure_iff.mp hy ε hε
        exact ⟨⟨m, hm⟩, mem_univ _, by rwa [dist_eq_norm] at h⟩
    exact hz ▸ hCm z.val z.property
  have hCmul (x y : K.Quotient) (hx : x ∈ C) (hy : y ∈ C) : x * y ∈ C := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have ha' : a ∈ contElems αM := ha
    have hb' : b ∈ contElems αM := hb
    exact ⟨a * b, show a * b ∈ contElems αM from mul_mem ha' hb', map_mul q a b⟩
  have hCstar (x : K.Quotient) (hx : x ∈ C) : star x ∈ C := by
    obtain ⟨a, ha, rfl⟩ := hx
    have ha' : a ∈ contElems αM := ha
    exact ⟨star a, show star a ∈ contElems αM from star_mem ha', map_star q a⟩
  let : PartialOrder A := CStarAlgebra.spectralOrder _
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  let e := CStarAlgebra.approximateUnit A
  have he := CStarAlgebra.increasingApproximateUnit A
  have : e.NeBot := he.neBot
  have hπQc : Continuous πQ := AddMonoidHomClass.continuous_of_bound πQ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le πQ x).trans_eq (one_mul _).symm
  have hprod (y z : K.Quotient) (hy : ∀ a, y * πQ a ∈ C) (hz : ∀ a, z * πQ a ∈ C)
      (hzc : ∀ a, Commute z (πQ a)) (a : A) : y * z * πQ a ∈ C := by
    have hlim : Tendsto (fun d => y * πQ d * (z * πQ a)) e (𝓝 (y * z * πQ a)) := by
      have h := ((hπQc.tendsto a).comp (he.tendsto_mul_right a)).const_mul (y * z)
      refine h.congr fun d => ?_
      change y * z * πQ (d * a) = y * πQ d * (z * πQ a)
      rw [map_mul, mul_assoc, ← mul_assoc z, (hzc d).eq]
      simp only [mul_assoc]
    exact hCc.mem_of_tendsto hlim (Eventually.of_forall fun d => hCmul _ _ (hy d) (hz a))
  have hvC (a : A) : v * πQ a ∈ C := by
    rw [(hv a).eq, hπQ, ← map_mul]
    exact hCm _ (hπF a)
  have hvsC (a : A) : star v * πQ a ∈ C := by
    have h := hCstar _ (hvC (star a))
    rw [(hv _).eq, star_mul, ← map_star πQ, star_star] at h
    exact h
  let W : StarSubalgebra ℂ K.Quotient :=
    { carrier := {y | (∀ a, y * πQ a ∈ C) ∧ (∀ a, Commute y (πQ a)) ∧
        (∀ a, star y * πQ a ∈ C) ∧ (∀ a, Commute (star y) (πQ a))}
      mul_mem' := fun {y z} hy hz => by
        refine ⟨hprod y z hy.1 hz.1 hz.2.1, fun a => (hy.2.1 a).mul_left (hz.2.1 a), ?_, ?_⟩
        · intro a
          rw [star_mul]
          exact hprod _ _ hz.2.2.1 hy.2.2.1 hy.2.2.2 a
        · intro a
          rw [star_mul]
          exact (hz.2.2.2 a).mul_left (hy.2.2.2 a)
      add_mem' := fun {y z} hy hz =>
        ⟨fun a => by
            rw [add_mul]
            exact add_mem (hy.1 a) (hz.1 a),
          fun a => (hy.2.1 a).add_left (hz.2.1 a),
          fun a => by
            rw [star_add, add_mul]
            exact add_mem (hy.2.2.1 a) (hz.2.2.1 a),
          fun a => by
            rw [star_add]
            exact (hy.2.2.2 a).add_left (hz.2.2.2 a)⟩
      algebraMap_mem' := fun r => by
        have h (r : ℂ) (a : A) : algebraMap ℂ K.Quotient r * πQ a ∈ C := by
          rw [← Algebra.smul_def, hπQ]
          exact C.smul_mem r (hCm _ (hπc a))
        refine ⟨h r, fun a => Algebra.commutes r _, fun a => ?_, fun a => ?_⟩
        · rw [← algebraMap_star_comm]
          exact h _ a
        · rw [← algebraMap_star_comm]
          exact Algebra.commutes _ _
      star_mem' := fun {y} hy =>
        ⟨hy.2.2.1, hy.2.2.2, fun a => by rw [star_star]; exact hy.1 a,
          fun a => by rw [star_star]; exact hy.2.1 a⟩ }
  have hWc : IsClosed (W : Set K.Quotient) := by
    have h : (W : Set K.Quotient) = (⋂ a, {y | y * πQ a ∈ C}) ∩
        (⋂ a, {y | y * πQ a = πQ a * y}) ∩ (⋂ a, {y | star y * πQ a ∈ C}) ∩
        (⋂ a, {y | star y * πQ a = πQ a * star y}) := by
      ext y
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, and_assoc]
      exact Iff.rfl
    rw [h]
    refine ((IsClosed.inter (IsClosed.inter ?_ ?_) ?_).inter ?_)
    · exact isClosed_iInter fun a => hCc.preimage (continuous_mul_const _)
    · exact isClosed_iInter fun a =>
        isClosed_eq (continuous_mul_const _) (continuous_const_mul _)
    · exact isClosed_iInter fun a => hCc.preimage (continuous_star.mul continuous_const)
    · exact isClosed_iInter fun a => isClosed_eq (continuous_star.mul continuous_const)
        ((continuous_const_mul _).comp continuous_star)
  have hVW : (StarAlgebra.adjoin ℂ {v}).topologicalClosure ≤ W := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hWc
    rintro _ rfl
    exact ⟨hvC, hv, hvsC, hvs⟩
  have hΦC (x : C₀(openCube 1, A)) : Φ x ∈ C := hΦS C hCc (fun y hy a => (hVW hy).1 a) x
  have hs (x : Susp 1 A) : ∃ m ∈ contElems αM, q m = Φ x := hΦC x
  choose s hsc hsq using hs
  refine ⟨s, hsc, fun x y => hq' ?_, fun x y => hq' ?_, fun c x => hq' ?_, fun x => hq' ?_,
    fun g x => hq' ?_, fun a => hq' ?_⟩
  · rw [map_mul q, hsq, hsq, hsq]
    exact map_mul Φ x y
  · rw [map_add q, hsq, hsq, hsq]
    exact map_add Φ x y
  · rw [map_smul q, hsq, hsq]
    exact map_smul Φ c x
  · rw [map_star q, hsq, hsq]
    exact map_star Φ x
  · let σg : A →⋆ₙₐ[ℂ] A :=
      { toFun := αA g
        map_smul' := αA.smul_toMonoidHom g
        map_zero' := map_zero (αA g)
        map_add' := map_add (αA g)
        map_mul' := map_mul (αA g)
        map_star' := IsometricAction.PreservesStar.map_star (α := αA) g }
    rw [← hτq, hsq, hsq]
    exact (hΦτ (τ g) σg (hτc g) (hαAs g) (hτπ g) (hτv g) x (suspensionAction αA 1 g x)
      fun _ => rfl).symm
  · have h : q ((F - 1) * π a) = (v - 1) * πQ a := by
      rw [map_mul, map_sub, map_one]
      rfl
    rw [hsq, h]
    exact hΦg a

end Bost.Asymptotic
