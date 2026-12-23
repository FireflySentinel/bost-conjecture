module

public import Bost.Amenable.Asymptotic.OddProductMapCore

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap Matrix
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

set_option Elab.async false
set_option quotPrecheck false

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G}
  (x : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) A) (y : OddCycle A B)
  (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)

local instance oddCoefficientAInner : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddCoefficientBInner : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "E" => y.target
local notation "π" => y.representation
local notation "M" => y.target.module.hilbert
local notation "Mx" => x.target.module.hilbert
local notation "W" => squareModule y.target
local notation "Z" => cliffordModule y.target
local notation "Vx" => C₀(openCube 1, (sumModule x.target.module.hilbert x.target.module.hilbert).V)
local notation "Vy" => C₀(openCube 1, C₀(openCube 1,
  (sumModule y.target.module.hilbert y.target.module.hilbert).V))
local notation "Uc" => oddUnitary

variable [IsTopologicalGroup G]

local notation "x'" => (OddCycle.suspensionCycle x)
local notation "y'" => (Bost.KK.Suspension.suspCycle B.susp.admissible.2.1 1
  (OddCycle.suspensionCycle y))

theorem oddProduct_inner (hx : SelfIdentification x κ) (e e' : Vx) (η η' : Vy) :
    (Z).inner (oddProductMap x y κ e η) (oddProductMap x y κ e' η') =
      (y').E.hilbert.inner η ((y').representation ((x').E.hilbert.inner e e') η') := by
  refine ZeroAtInftyContinuousMap.ext fun s => ZeroAtInftyContinuousMap.ext fun r => ?_
  let ev : B.susp.susp.alg.carrier →+ B.alg.carrier :=
    { toFun := fun f => (show C₀(openCube 1, C₀(openCube 1, B.alg.carrier)) from f) s r
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let m := fun q : CliffordIndex =>
    (π (κ (sumProjection Mx q.1 (e s)))).val (sumProjection M q.2 (η s r))
  let m' := fun q : CliffordIndex =>
    (π (κ (sumProjection Mx q.1 (e' s)))).val (sumProjection M q.2 (η' s r))
  have hl : ev ((Z).inner (oddProductMap x y κ e η) (oddProductMap x y κ e' η')) =
      ∑ q, (M).inner (m q) (m' q) := by
    rw [(cliffordSlots E).inner_eq_sum, map_sum]
    have h (p : CliffordIndex) : ev ((W).inner ((cliffordSlots E).comp p (oddProductMap x y κ e η))
        ((cliffordSlots E).comp p (oddProductMap x y κ e' η'))) =
        (M).inner (∑ q, Uc p q • m q) (∑ q, Uc p q • m' q) := by
      change (M).inner (cliffordValue E (oddProductMap x y κ e η) p s r)
        (cliffordValue E (oddProductMap x y κ e' η') p s r) = _
      rw [cliffordValue_oddProductMap, cliffordValue_oddProductMap]
    simp only [h]
    exact unitary_inner M cliffordBasis cliffordBasis_star_mul m m'
  let g : C₀(openCube 1, A.alg.carrier) := (x').E.hilbert.inner e e'
  have hg : g s =
      ∑ a : Fin 2, star (κ (sumProjection Mx a (e s))) * κ (sumProjection Mx a (e' s)) := by
    change (sumModule Mx Mx).inner (e s) (e' s) = _
    rw [sum_inner_projections]
    exact Finset.sum_congr rfl fun a _ => hx.inner _ _
  have hr : ev ((y').E.hilbert.inner η ((y').representation ((x').E.hilbert.inner e e') η')) =
      ∑ b : Fin 2, (M).inner (sumProjection M b (η s r))
        ((π (g s)).val (sumProjection M b (η' s r))) := by
    rw [Fin.sum_univ_two]
    rfl
  have key : ev ((Z).inner (oddProductMap x y κ e η) (oddProductMap x y κ e' η')) =
      ev ((y').E.hilbert.inner η ((y').representation ((x').E.hilbert.inner e e') η')) := by
    rw [hl, hr, hg, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hs : (π (∑ a : Fin 2, star (κ (sumProjection Mx a (e s))) *
          κ (sumProjection Mx a (e' s)))).val (sumProjection M b (η' s r)) =
        ∑ a : Fin 2, (π (star (κ (sumProjection Mx a (e s))) *
          κ (sumProjection Mx a (e' s)))).val (sumProjection M b (η' s r)) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, map_add π]
      rfl
    have hsum (v : (M).V) (f : Fin 2 → (M).V) : (M).inner v (∑ a, f a) = ∑ a, (M).inner v (f a) :=
      map_sum ((M).innerLinear v) f Finset.univ
    rw [hs, hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul π, map_star π]
    exact (M).isAdjoint_star (π (κ (sumProjection Mx a (e s)))) _ _
  exact key

omit [IsTopologicalGroup G] in
theorem dense_oddPhi (hπ : EssentialRepresentation E π) :
    Dense (Submodule.span ℂ (Set.range fun p : C₀(openCube 1, A.alg.carrier) × (W).V =>
      (oddPhi y p.1).val p.2) : Set (W).V) := by
  let S := (Submodule.span ℂ (Set.range fun p : C₀(openCube 1, A.alg.carrier) × (W).V =>
    (oddPhi y p.1).val p.2)).topologicalClosure
  let K0 := Submodule.span ℂ (Set.range fun p : A.alg.carrier × (M).V => (π p.1).val p.2)
  let K1 := Submodule.span ℂ {p : C₀(openCube 1, (M).V) |
    ∃ v ∈ (K0 : Set (M).V), ∃ g h : C₀(openCube 1, ℂ), weighted (g * star h) v = p}
  have hK1 : Dense (K1 : Set C₀(openCube 1, (M).V)) := dense_weighted hπ.dense
  have hK2 := dense_weighted (𝕜 := ℂ) (Y := openCube 1) hK1
  have hle : Submodule.span ℂ {p : C₀(openCube 1, C₀(openCube 1, (M).V)) |
      ∃ v ∈ (K1 : Set C₀(openCube 1, (M).V)), ∃ g h : C₀(openCube 1, ℂ),
        weighted (g * star h) v = p} ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, hn, f, f', rfl⟩
    change weighted (f * star f') n ∈ S
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨v, hv, g, h, rfl⟩ := hn
      change v ∈ K0 at hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨⟨a, m⟩, rfl⟩ := hv
        have e : (show (W).V from weighted (f * star f') (weighted (g * star h) ((π a).val m))) =
            (oddPhi y (weighted f a)).val
              (show (W).V from weighted (star f') (weighted (g * star h) m)) :=
          squareValue_ext E fun s r => by
            change (f s * star f' s) • ((g r * star h r) • (π a).val m) =
              (π (f s • a)).val (star f' s • ((g r * star h r) • m))
            rw [map_smul π]
            change _ = f s • (π a).val (star f' s • ((g r * star h r) • m))
            rw [map_smul, map_smul, smul_smul, smul_smul, smul_smul]
        change (show (W).V from weighted (f * star f') (weighted (g * star h) ((π a).val m))) ∈ S
        rw [e]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_, _), rfl⟩)
      | zero =>
        have e : weighted (f * star f') (weighted (g * star h) (0 : (M).V)) = 0 :=
          ZeroAtInftyContinuousMap.ext fun s => by
            change (f * star f') s • weighted (g * star h) (0 : (M).V) = 0
            have h0 : weighted (g * star h) (0 : (M).V) = 0 :=
              ZeroAtInftyContinuousMap.ext fun r => smul_zero _
            rw [h0, smul_zero]
        rw [e]
        exact S.zero_mem
      | add v w _ _ hv hw =>
        have e : weighted (f * star f') (weighted (g * star h) (v + w)) =
            weighted (f * star f') (weighted (g * star h) v) +
              weighted (f * star f') (weighted (g * star h) w) :=
          ZeroAtInftyContinuousMap.ext fun s => ZeroAtInftyContinuousMap.ext fun r => by
            change (f * star f') s • ((g * star h) r • (v + w)) =
              (f * star f') s • ((g * star h) r • v) + (f * star f') s • ((g * star h) r • w)
            rw [smul_add, smul_add]
        rw [e]
        exact S.add_mem hv hw
      | smul c v _ hv =>
        have e : weighted (f * star f') (weighted (g * star h) (c • v)) =
            c • weighted (f * star f') (weighted (g * star h) v) :=
          ZeroAtInftyContinuousMap.ext fun s => ZeroAtInftyContinuousMap.ext fun r => by
            change (f * star f') s • ((g * star h) r • (c • v)) =
              c • ((f * star f') s • ((g * star h) r • v))
            rw [smul_comm _ c, smul_comm _ c]
        rw [e]
        exact S.smul_mem c hv
    | zero =>
      have e : weighted (f * star f') (0 : C₀(openCube 1, (M).V)) = 0 :=
        ZeroAtInftyContinuousMap.ext fun s => smul_zero _
      rw [e]
      exact S.zero_mem
    | add n n' _ _ hn hn' =>
      have e : weighted (f * star f') (n + n') =
          weighted (f * star f') n + weighted (f * star f') n' :=
        ZeroAtInftyContinuousMap.ext fun s => smul_add _ _ _
      rw [e]
      exact S.add_mem hn hn'
    | smul c n _ hn =>
      have e : weighted (f * star f') (c • n) = c • weighted (f * star f') n :=
        ZeroAtInftyContinuousMap.ext fun s => smul_comm _ _ _
      rw [e]
      exact S.smul_mem c hn
  have hS : Dense (S : Set (W).V) := by
    refine dense_closure.mp (hK2.mono fun p hp => ?_)
    exact subset_closure (hle hp)
  exact dense_closure.mp hS

omit [IsTopologicalGroup G] in
theorem oddProduct_dense (hπ : EssentialRepresentation E π) :
    Dense (Submodule.span ℂ (Set.range fun p : Vx × Vy => oddProductMap x y κ p.1 p.2) :
      Set (Z).V) := by
  let S := (Submodule.span ℂ (Set.range fun p : Vx × Vy =>
    oddProductMap x y κ p.1 p.2)).topologicalClosure
  let J : CliffordIndex → (W).V →L[ℂ] (Z).V := fun q => ∑ p, Uc p q • (cliffordSlots E).ins p
  have hJ (q : CliffordIndex) (w : (W).V) : J q w ∈ S := by
    have hle : Submodule.span ℂ (Set.range fun p : C₀(openCube 1, A.alg.carrier) × (W).V =>
        (oddPhi y p.1).val p.2) ≤ S.comap (J q).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨f, v⟩, rfl⟩
      let e : Vx := constField (Y := openCube 1)
        ((sumInjection Mx q.1).comp (κ.symm : A.alg.carrier →L[ℂ] (Mx).V)) f
      let η : Vy := targetIns y q.2 v
      have he (a : Fin 2) : kappaPr x κ a e = if a = q.1 then f else 0 := by
        refine ZeroAtInftyContinuousMap.ext fun s => ?_
        change κ (sumProjection Mx a (sumInjection Mx q.1 (κ.symm (f s)))) = _
        rw [sumProjection_sumInjection]
        split
        · exact κ.apply_symm_apply _
        · exact map_zero κ
      have hη (b : Fin 2) : targetPr y b η = if b = q.2 then v else 0 :=
        targetPr_targetIns y b q.2 v
      have hterm (q' : CliffordIndex) :
          oddProductTerm x y κ e η q' = if q' = q then (oddPhi y f).val v else 0 := by
        rw [oddProductTerm, he, hη]
        obtain ⟨a, b⟩ := q'
        obtain ⟨c, d⟩ := q
        by_cases h1 : a = c
        · by_cases h2 : b = d
          · subst h1 h2
            simp only [ite_eq_left]
          · simp [h2]
        · have h0 : (oddPhi y (0 : C₀(openCube 1, A.alg.carrier))).val = 0 := by
            change oddPhiCLM y 0 = 0
            exact map_zero _
          simp [h1, h0]
      have hT : oddProductMap x y κ e η = J q ((oddPhi y f).val v) := by
        rw [oddProductMap_apply]
        simp only [J, _root_.sum_apply, _root_.smul_apply, hterm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single q]
        · rw [ite_eq_left rfl]
        · intro q' _ hq'
          rw [ite_eq_right hq', map_zero, smul_zero]
        · exact fun hq => absurd (Finset.mem_univ q) hq
      change J q ((oddPhi y f).val v) ∈ S
      rw [← hT]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_, _), rfl⟩)
    exact closure_minimal (fun w hw => hle hw)
      ((Submodule.isClosed_topologicalClosure _).preimage (J q).continuous)
      (dense_oddPhi y hπ w)
  have hUU : cliffordBasis * cliffordBasisᴴ = 1 := mul_eq_one_comm.mp cliffordBasis_star_mul
  have hins (p : CliffordIndex) (w : (W).V) : (cliffordSlots E).ins p w ∈ S := by
    have h : (cliffordSlots E).ins p w = ∑ q, star (Uc p q) • J q w := by
      simp only [J, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have e (p' : CliffordIndex) : ∑ q, (star (Uc p q) * Uc p' q) • (cliffordSlots E).ins p' w =
          (1 : Matrix CliffordIndex CliffordIndex ℂ) p' p • (cliffordSlots E).ins p' w := by
        unfold oddUnitary
        rw [← Finset.sum_smul, ← hUU, mul_apply]
        refine congrArg (fun c : ℂ => c • (cliffordSlots E).ins p' w)
          (Finset.sum_congr rfl fun q _ => ?_)
        rw [conjTranspose_apply, mul_comm]
      simp only [e]
      rw [Finset.sum_eq_single p]
      · rw [one_apply_eq, one_smul]
      · intro p' _ hp'
        rw [one_apply_ne hp', zero_smul]
      · exact fun hp => absurd (Finset.mem_univ p) hp
    rw [h]
    exact Submodule.sum_mem _ fun q _ => S.smul_mem _ (hJ q w)
  have hZ (z : (Z).V) : z ∈ S := by
    rw [← (cliffordSlots E).total z]
    exact Submodule.sum_mem _ fun p _ => hins p _
  exact dense_closure.mp fun z => subset_closure (hZ z)

end Bost.Asymptotic
