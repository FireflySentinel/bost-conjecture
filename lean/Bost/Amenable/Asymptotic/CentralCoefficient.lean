module

public import Bost.Amenable.Asymptotic.C0Lift
public import Bost.Analytic.ClosedStarIdealQuotient

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty TensorProduct

namespace Bost.Asymptotic

open Analytic OAI.Pureness

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  {A E : Type*} [NonUnitalCStarAlgebra A] [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

theorem exists_c0Hom_of_central (r : C₀(X, ℂ) →⋆ₙₐ[ℂ] E) (s : A → E)
    (hcomm : ∀ f a, Commute (r f) (s a))
    (hsmul : ∀ (c : ℂ) a f, r f * (s (c • a) - c • s a) = 0)
    (hadd : ∀ a b f, r f * (s (a + b) - (s a + s b)) = 0)
    (hmul : ∀ a b f, r f * (s (a * b) - s a * s b) = 0)
    (hstar : ∀ a f, r f * (s (star a) - star (s a)) = 0) :
    ∃ Φ : C₀(X, A) →⋆ₙₐ[ℂ] E, ∀ f a, Φ (scalarCoefficientSection f a) = r f * s a := by
  have hrc (f : C₀(X, ℂ)) : ‖r f‖ ≤ ‖f‖ := NonUnitalStarAlgHom.norm_apply_le r f
  let C : StarSubalgebra ℂ E := StarSubalgebra.centralizer ℂ (range r)
  have : IsClosed (C : Set E) := by
    rw [StarSubalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _
  have hmemC (z : E) (hz : ∀ f, Commute (r f) z) : z ∈ C := by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_
    rintro _ ⟨f, rfl⟩
    refine ⟨hz f, ?_⟩
    rw [← map_star r]
    exact hz (star f)
  have hrr (f f' : C₀(X, ℂ)) : Commute (r f) (r f') := by
    change r f * r f' = r f' * r f
    rw [← map_mul, ← map_mul, mul_comm]
  let rC (f : C₀(X, ℂ)) : C := ⟨r f, hmemC _ fun f' => hrr f' f⟩
  let sC (a : A) : C := ⟨s a, hmemC _ fun f => hcomm f a⟩
  have hrs (f : C₀(X, ℂ)) (x : C) : rC f * x = x * rC f :=
    Subtype.ext ((StarSubalgebra.mem_centralizer_iff ℂ).mp x.property (r f) ⟨f, rfl⟩).1
  obtain ⟨N, hmemN⟩ : ∃ N : ClosedStarIdeal C, ∀ x : C, x ∈ N.ideal ↔ ∀ f, x.val * r f = 0 := by
    let N₀ : TwoSidedIdeal C := TwoSidedIdeal.mk' {x : C | ∀ f, x.val * r f = 0}
      (fun f => zero_mul _)
      (fun {x y} hx hy f => by
        change (x.val + y.val) * r f = 0
        rw [add_mul, hx f, hy f, add_zero])
      (fun {x} hx f => by
        change -x.val * r f = 0
        rw [neg_mul, hx f, neg_zero])
      (fun {x y} hy f => by
        change x.val * y.val * r f = 0
        rw [mul_assoc, hy f, mul_zero])
      (fun {x y} hx f => by
        change x.val * y.val * r f = 0
        have h := ((StarSubalgebra.mem_centralizer_iff ℂ).mp y.property (r f) ⟨f, rfl⟩).1
        rw [mul_assoc, ← h, ← mul_assoc, hx f, zero_mul])
    have h₀ (x : C) : x ∈ N₀ ↔ ∀ f, x.val * r f = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
    refine ⟨⟨N₀, fun {x} hx0 => ?_, ?_⟩, h₀⟩
    · have hx := (h₀ x).mp hx0
      refine (h₀ _).mpr fun f => ?_
      have h := ((StarSubalgebra.mem_centralizer_iff ℂ).mp x.property (r (star f)) ⟨_, rfl⟩).1
      have h2 := congrArg star (h.trans (hx (star f)))
      rw [star_mul, star_zero, ← map_star r, star_star] at h2
      exact h2
    · have h : (N₀ : Set C) = ⋂ f, {x : C | x.val * r f = 0} := by
        ext x
        exact (h₀ x).trans (mem_iInter (s := fun f => {x : C | x.val * r f = 0})).symm
      rw [h]
      exact isClosed_iInter fun f =>
        isClosed_eq (continuous_subtype_val.mul continuous_const) continuous_const
  obtain ⟨p, hpnorm, hpzero, hprep⟩ : ∃ p : C →⋆ₐ[ℂ] N.Quotient, (∀ x, ‖p x‖ ≤ ‖x‖) ∧
      (∀ x, p x = 0 ↔ x ∈ N.ideal) ∧
      ∀ (z : N.Quotient) (ε : ℝ), 0 < ε → ∃ y, p y = z ∧ ‖y‖ < ‖z‖ + ε :=
    ⟨N.quotientStarHom, N.quotientMap_norm_le, fun _ => N.quotientStarHom_eq_zero,
      fun z _ hε => N.quotient_norm_lt_rep z hε⟩
  have hpeq {x y : C} : p x = p y ↔ x - y ∈ N.ideal := by
    rw [← hpzero, map_sub, sub_eq_zero]
  have hp (x y : C) (h : ∀ f, r f * (x.val - y.val) = 0) : p x = p y := by
    refine hpeq.mpr ((hmemN _).mpr fun f => ?_)
    have h' := ((StarSubalgebra.mem_centralizer_iff ℂ).mp (x - y).property (r f) ⟨f, rfl⟩).1
    exact h'.symm.trans (h f)
  let πb : A →⋆ₙₐ[ℂ] N.Quotient :=
    { toFun := fun a => p (sC a)
      map_smul' := fun c a =>
        (hp (sC (c • a)) (c • sC a) (hsmul c a)).trans (map_smul p c (sC a))
      map_zero' := by
        have h (f : C₀(X, ℂ)) : r f * ((sC 0).val - (0 : C).val) = 0 := by
          have h0 := hsmul 0 0 f
          rwa [zero_smul, zero_smul] at h0
        exact (hp _ 0 h).trans (map_zero p)
      map_add' := fun a b => (hp (sC (a + b)) (sC a + sC b) (hadd a b)).trans (map_add p _ _)
      map_mul' := fun a b => (hp (sC (a * b)) (sC a * sC b) (hmul a b)).trans (map_mul p _ _)
      map_star' := fun a => (hp (sC (star a)) (star (sC a)) (hstar a)).trans (map_star p _) }
  let ρb : C₀(X, ℂ) →⋆ₙₐ[ℂ] N.Quotient :=
    { toFun := fun f => p (rC f)
      map_smul' := fun c f =>
        (congrArg p (Subtype.ext (map_smul r c f) : rC (c • f) = c • rC f)).trans (map_smul p c _)
      map_zero' := (congrArg p (Subtype.ext (map_zero r) : rC 0 = 0)).trans (map_zero p)
      map_add' := fun f f' =>
        (congrArg p (Subtype.ext (map_add r f f') : rC (f + f') = rC f + rC f')).trans
          (map_add p _ _)
      map_mul' := fun f f' =>
        (congrArg p (Subtype.ext (map_mul r f f') : rC (f * f') = rC f * rC f')).trans
          (map_mul p _ _)
      map_star' := fun f =>
        (congrArg p (Subtype.ext (map_star r f) : rC (star f) = star (rC f))).trans
          (map_star p _) }
  have hcommb (f : C₀(X, ℂ)) (a : A) : ρb f * πb a = πb a * ρb f :=
    (map_mul p (rC f) (sC a)).symm.trans ((congrArg p (hrs f (sC a))).trans (map_mul p (sC a) (rC f)))
  obtain ⟨Φb, hΦρπ⟩ : ∃ Φb : C₀(X, A) →⋆ₙₐ[ℂ] N.Quotient,
      ∀ f a, Φb (scalarCoefficientSection f a) = p (rC f) * p (sC a) :=
    ⟨c0Lift ρb πb hcommb, c0Lift_scalarCoefficientSection ρb πb hcommb⟩
  let gens : Set C := {x | ∃ (f : C₀(X, ℂ)) (c : C), x = rC f * c}
  let R : Submodule ℂ C := (Submodule.span ℂ gens).topologicalClosure
  have hRc : IsClosed (R : Set C) := Submodule.isClosed_topologicalClosure _
  have hspanR {x : C} (hx : x ∈ Submodule.span ℂ gens) : x ∈ R :=
    Submodule.le_topologicalClosure _ hx
  let : PartialOrder C₀(X, ℂ) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C₀(X, ℂ) := CStarAlgebra.spectralOrderedRing _
  let l := CStarAlgebra.approximateUnit C₀(X, ℂ)
  have hl := CStarAlgebra.increasingApproximateUnit C₀(X, ℂ)
  have : l.NeBot := hl.neBot
  have happ (x : C) (hx : x ∈ R) : Tendsto (fun d => rC d * x) l (𝓝 x) := by
    have hrCc : Continuous rC :=
      (AddMonoidHomClass.continuous_of_bound r 1 fun f => (hrc f).trans_eq (one_mul _).symm).subtype_mk _
    let S : Submodule ℂ C :=
      { carrier := {x | Tendsto (fun d => rC d * x) l (𝓝 x)}
        add_mem' := fun {x y} hx hy => by
          simpa only [mem_ofPred_eq, mul_add] using Tendsto.add hx hy
        zero_mem' := by
          simpa only [mem_ofPred_eq, mul_zero] using tendsto_const_nhds
        smul_mem' := fun c x hx => by
          simpa only [mem_ofPred_eq, mul_smul_comm] using Tendsto.const_smul hx c }
    have hSc : IsClosed (S : Set C) := by
      refine isClosed_of_closure_subset fun y hy => Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 3) (by positivity)
      filter_upwards [Metric.tendsto_nhds.mp hz (ε / 3) (by positivity), hl.eventually_norm]
        with d hd hdn
      have h1 : dist (rC d * y) (rC d * z) ≤ dist y z := by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
        refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
        exact (hrc d).trans hdn
      have h2 := dist_triangle4 (rC d * y) (rC d * z) z y
      rw [dist_comm z y] at h2
      linarith
    have h : Submodule.span ℂ gens ≤ S := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, c, rfl⟩
      change Tendsto (fun d => rC d * (rC f * c)) l (𝓝 (rC f * c))
      have h := ((hrCc.tendsto f).comp (hl.tendsto_mul_right f)).mul_const c
      refine h.congr fun d => ?_
      change rC (d * f) * c = rC d * (rC f * c)
      rw [← mul_assoc]
      exact congrArg (· * c) (Subtype.ext (map_mul r d f))
    exact closure_minimal (fun y hy => h hy) hSc hx
  have hRn (x : C) (hx : x ∈ R) : ‖p x‖ = ‖x‖ := by
    refine le_antisymm (hpnorm x) (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨y, hy, hyn⟩ := hprep (p x) ε hε
    have hyx : y - x ∈ N.ideal := hpeq.mp hy
    refine le_trans ?_ hyn.le
    refine le_of_tendsto (happ x hx).norm ?_
    filter_upwards [hl.eventually_norm] with d hdn
    have h : rC d * x = rC d * y := by
      have h0 : (y - x) * rC d = 0 := Subtype.ext ((hmemN _).mp hyx d)
      rw [← hrs, mul_sub, sub_eq_zero] at h0
      exact h0.symm
    rw [h]
    refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (hrc d).trans hdn
  have : CompleteSpace R := hRc.completeSpace_coe
  let pR : R →ₗᵢ[ℂ] N.Quotient :=
    { toLinearMap := p.toAlgHom.toLinearMap.comp R.subtype
      norm_map' := fun x => hRn x.val x.property }
  have hpR (x : R) : pR x = p x.val := rfl
  have hpRc : IsClosed (range pR) := pR.isometry.isClosedEmbedding.isClosed_range
  have hgen (f : C₀(X, ℂ)) (a : A) : rC f * sC a ∈ R :=
    hspanR (Submodule.subset_span ⟨f, sC a, rfl⟩)
  have hΦelem (f : C₀(X, ℂ)) (a : A) :
      Φb (scalarCoefficientSection f a) = p (rC f * sC a) :=
    (hΦρπ f a).trans (map_mul p (rC f) (sC a)).symm
  have hΦc : Continuous Φb := AddMonoidHomClass.continuous_of_bound Φb 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le Φb x).trans_eq (one_mul _).symm
  have hΦmem (x : C₀(X, A)) : Φb x ∈ range pR := by
    refine (denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := X) (V := A)).induction_on
      (p := fun x => Φb x ∈ range pR) x (hpRc.preimage hΦc) fun w => ?_
    induction w using TensorProduct.inductionOn with
    | tmul f a =>
      refine ⟨⟨_, hgen f a⟩, (hpR _).trans ((hΦelem f a).symm.trans ?_)⟩
      exact congrArg Φb (c0CoefficientTensor_tmul f a).symm
    | add v w hv hw =>
      obtain ⟨a, ha⟩ := hv
      obtain ⟨b, hb⟩ := hw
      refine ⟨a + b, (map_add pR a b).trans ((congrArg₂ (· + ·) ha hb).trans ?_)⟩
      exact (map_add Φb _ _).symm.trans (congrArg Φb (map_add _ v w).symm)
  choose R' hR' using hΦmem
  have hR'eq (x : C₀(X, A)) : p (R' x).val = Φb x := hR' x
  have hRmul (x : C) (hx : x ∈ R) (c : C) : x * c ∈ R := by
    have h : Submodule.span ℂ gens ≤ R.comap ((ContinuousLinearMap.mul ℂ C).flip c).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, d, rfl⟩
      change rC f * d * c ∈ R
      rw [mul_assoc]
      exact hspanR (Submodule.subset_span ⟨f, d * c, rfl⟩)
    exact closure_minimal (fun y hy => h hy)
      (hRc.preimage ((ContinuousLinearMap.mul ℂ C).flip c).continuous) hx
  have hRstar (x : C) (hx : x ∈ R) : star x ∈ R := by
    have h : ∀ y ∈ Submodule.span ℂ gens, star y ∈ R := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨f, d, rfl⟩ := hy
        have h : star (rC f) = rC (star f) := Subtype.ext (map_star r f).symm
        rw [star_mul, h, ← hrs]
        exact hspanR (Submodule.subset_span ⟨_, _, rfl⟩)
      | zero =>
        rw [star_zero]
        exact R.zero_mem
      | add y z _ _ hy hz =>
        rw [star_add]
        exact R.add_mem hy hz
      | smul c y _ hy =>
        rw [star_smul]
        exact R.smul_mem _ hy
    exact closure_minimal h (hRc.preimage continuous_star) hx
  have hinj {x y : C} (hx : x ∈ R) (hy : y ∈ R) (h : p x = p y) : x = y := by
    have h' := hRn (x - y) (R.sub_mem hx hy)
    rw [map_sub, h, sub_self, norm_zero] at h'
    exact sub_eq_zero.mp (norm_eq_zero.mp h'.symm)
  have hval (x : C₀(X, A)) (z : C) (hz : z ∈ R) (h : p z = Φb x) : (R' x).val.val = z.val :=
    congrArg Subtype.val (hinj (R' x).property hz ((hR'eq x).trans h.symm))
  let Φ : C₀(X, A) →⋆ₙₐ[ℂ] E :=
    { toFun := fun x => (R' x).val.val
      map_smul' := fun c x => hval (c • x) (c • (R' x).val) (R.smul_mem _ (R' x).property)
        (by rw [map_smul p, hR'eq, map_smul Φb])
      map_zero' := hval 0 0 R.zero_mem (by rw [map_zero p, map_zero Φb])
      map_add' := fun x y => hval (x + y) ((R' x).val + (R' y).val)
        (R.add_mem (R' x).property (R' y).property)
        (by rw [map_add p, hR'eq, hR'eq, map_add Φb])
      map_mul' := fun x y => hval (x * y) ((R' x).val * (R' y).val)
        (hRmul _ (R' x).property _) (by rw [map_mul p, hR'eq, hR'eq, map_mul Φb])
      map_star' := fun x => hval (star x) (star (R' x).val) (hRstar _ (R' x).property)
        (by rw [map_star p, hR'eq, map_star Φb]) }
  exact ⟨Φ, fun f a => hval _ _ (hgen f a) (hΦelem f a).symm⟩

end Bost.Asymptotic
