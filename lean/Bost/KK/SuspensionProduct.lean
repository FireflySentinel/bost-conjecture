module

public import Bost.KK.Category
public import Bost.KK.SuspensionPositive
public import Bost.KK.SuspensionTensor

@[expose] public section

noncomputable section
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.KK.Suspension

open Analytic Statement Uniqueness

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : Obj.{u} 𝕜 G} {c : X.Cycle Y} {d : Y.Cycle Z} {z : X.Cycle Z}

variable (m : ℕ)

local notation "J" => openCube m

theorem pointConnectionN (T : c.E.hilbert.V →L[𝕜] d.E.hilbert.V →L[𝕜] z.E.hilbert.V)
    (hT : ∀ e, (T e).comp d.operator.val - z.operator.val.comp (T (c.grading.val e)) ∈
      d.E.hilbert.mixedCompactOperators z.E.hilbert) (e : C₀(J, c.E.hilbert.V)) :
    (pointTensor T e).comp (constField (Y := J) d.operator.val) -
      (constField (Y := J) z.operator.val).comp (pointTensor T ((constField (Y := J) c.grading.val) e)) ∈ (c0Module Z.admissible.2.1 d.E.hilbert J).mixedCompactOperators (c0Module Z.admissible.2.1 z.E.hilbert J) := by
  let L : c.E.hilbert.V → (d.E.hilbert.V →L[𝕜] z.E.hilbert.V) := fun x =>
    (T x).comp d.operator.val - z.operator.val.comp (T (c.grading.val x))
  have hL : Continuous L :=
    (T.continuous.clm_comp continuous_const).sub
      (continuous_const.clm_comp (T.continuous.comp c.grading.val.continuous))
  let C := ‖T‖ * ‖d.operator.val‖ + ‖z.operator.val‖ * (‖T‖ * ‖c.grading.val‖)
  have hb (x : c.E.hilbert.V) : ‖L x‖ ≤ C * ‖x‖ := by
    dsimp [L]
    calc _ ≤ ‖(T x).comp d.operator.val‖ + ‖z.operator.val.comp (T (c.grading.val x))‖ := norm_sub_le _ _
      _ ≤ (‖T‖ * ‖x‖) * ‖d.operator.val‖ +
          ‖z.operator.val‖ * (‖T‖ * (‖c.grading.val‖ * ‖x‖)) := by
        apply add_le_add
        · exact ((T x).opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _))
        · exact (z.operator.val.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
            ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (c.grading.val.le_opNorm _) (norm_nonneg _)))
            (norm_nonneg _))
      _ = _ := by dsimp [C]; ring
  let F : C₀(J, d.E.hilbert.V →L[𝕜] z.E.hilbert.V) :=
    ofBound (L ∘ e) (hL.comp e.continuous) e C fun t => hb (e t)
  have he : (pointTensor T e).comp (constField (Y := J) d.operator.val) -
      (constField (Y := J) z.operator.val).comp (pointTensor T ((constField (Y := J) c.grading.val) e)) =
      field (toBCFCLM (𝕜 := 𝕜) F) :=
    ContinuousLinearMap.ext fun x => ZeroAtInftyContinuousMap.ext fun t => rfl
  rw [he]
  exact field_mem_mixedCompact Z.admissible.2.1 z.E.hilbert F (fun t => hT (e t))

theorem suspPositiveN (P : z.E.hilbert.adjointable) (hP : IsSelfAdjoint P) (hz : IsSelfAdjoint z.operator)
    (hPos : ∀ b, Associativity.PosModK z.E.hilbert
      (z.representation b * (P.val * z.operator.val + z.operator.val * P.val) * z.representation (star b)))
    (a : C₀(J, X.alg.carrier)) :
    Associativity.PosModK (c0Module Z.admissible.2.1 z.E.hilbert J)
      ((suspRep J z.toKasparovCycle) a * ((constField (Y := J) P.val) * (constField (Y := J) z.operator.val) +
        (constField (Y := J) z.operator.val) * (constField (Y := J) P.val)) * (suspRep J z.toKasparovCycle) (star a)) := by
  let R := P * z.operator + z.operator * P
  have hR : IsSelfAdjoint R := by
    rw [IsSelfAdjoint]
    dsimp [R]
    rw [star_add, star_mul, star_mul, hz.star_eq, hP.star_eq, add_comm]
  let Φ : X.alg.carrier → z.E.hilbert.adjointable :=
    fun b => repAdj z.toKasparovCycle b * R * star (repAdj z.toKasparovCycle b)
  have hcontRep : Continuous (repAdj z.toKasparovCycle) :=
    (continuous_representation z.toKasparovCycle).subtype_mk _
  have hΦ : Continuous Φ := (hcontRep.mul continuous_const).mul (continuous_star.comp hcontRep)
  have hb (t : J) : ‖Φ (a t)‖ ≤ (‖R‖ * ‖a‖) * ‖a t‖ := by
    have h := z.representation_bound (a t)
    change ‖repAdj z.toKasparovCycle (a t)‖ ≤ ‖a t‖ at h
    dsimp [Φ]
    calc _ ≤ ‖repAdj z.toKasparovCycle (a t) * R‖ * ‖star (repAdj z.toKasparovCycle (a t))‖ := norm_mul_le _ _
      _ ≤ (‖a t‖ * ‖R‖) * ‖a t‖ := by
        rw [norm_star]
        exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) h
          (norm_nonneg _) (by positivity)
      _ ≤ (‖R‖ * ‖a‖) * ‖a t‖ := by
        rw [mul_comm ‖a t‖ ‖R‖]
        gcongr
        exact norm_apply_le a t
  let F : C₀(J, z.E.hilbert.adjointable) := ofBound (Φ ∘ a) (hΦ.comp a.continuous) a (‖R‖ * ‖a‖) hb
  have hF : IsSelfAdjoint F := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    change star (Φ (a t)) = Φ (a t)
    dsimp [Φ]
    rw [star_mul, star_mul, star_star, hR.star_eq, mul_assoc]
  have h := posModK_field z.E.hilbert Z.admissible.2.1 F hF (fun t => by
    change Associativity.PosModK z.E.hilbert ((repAdj z.toKasparovCycle (a t) * R * star (repAdj z.toKasparovCycle (a t))).val)
    rw [repAdj_star]
    exact hPos (a t))
  have he : (suspRep J z.toKasparovCycle) a * ((constField (Y := J) P.val) * (constField (Y := J) z.operator.val) +
      (constField (Y := J) z.operator.val) * (constField (Y := J) P.val)) * (suspRep J z.toKasparovCycle) (star a) =
      field (toBCFCLM (𝕜 := 𝕜) (rawField z.E.hilbert F)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro t
    change z.representation (a t) ((P.val * z.operator.val + z.operator.val * P.val) (z.representation (star (a t)) (v t))) =
      (Φ (a t)).val (v t)
    change _ = (repAdj z.toKasparovCycle (a t) * R * star (repAdj z.toKasparovCycle (a t))).val (v t)
    rw [repAdj_star]
    rfl
  rw [he]
  exact h

theorem suspProductN (h : KasparovCycle.IsKasparovProduct c.toKasparovCycle d.toKasparovCycle z.toKasparovCycle) :
    KasparovCycle.IsKasparovProduct ((suspCycle Y.admissible.2.1 m c).toKasparovCycle) ((suspCycle Z.admissible.2.1 m d).toKasparovCycle) ((suspCycle Z.admissible.2.1 m z).toKasparovCycle) := by
  obtain ⟨hc,hd,hz,T,hinner,hdense,hrep,hgrading,hact,hconn,P,hamp,hPos⟩ := h
  refine ⟨?_,?_,?_,pointTensor T,?_,pointTensor_dense T hdense,?_,?_,?_,pointConnectionN m (c := c) (d := d) (z := z) T hconn,
    constHom Z.admissible.2.1 z.E.hilbert J P,?_,?_⟩
  · let H := constHom Y.admissible.2.1 c.E.hilbert J
    change star (H c.operator) = H c.operator
    exact (map_star H c.operator).symm.trans (congrArg H hc)
  · let H := constHom Z.admissible.2.1 d.E.hilbert J
    change star (H d.operator) = H d.operator
    exact (map_star H d.operator).symm.trans (congrArg H hd)
  · let H := constHom Z.admissible.2.1 z.E.hilbert J
    change star (H z.operator) = H z.operator
    exact (map_star H z.operator).symm.trans (congrArg H hz)
  · intro e e' η η'
    change C₀(J,c.E.hilbert.V) at e e'
    change C₀(J,d.E.hilbert.V) at η η'
    exact ZeroAtInftyContinuousMap.ext fun t => hinner (e t) (e' t) (η t) (η' t)
  · intro a e η
    change C₀(J,X.alg.carrier) at a
    change C₀(J,c.E.hilbert.V) at e
    change C₀(J,d.E.hilbert.V) at η
    exact ZeroAtInftyContinuousMap.ext fun t => hrep (a t) (e t) (η t)
  · intro e η
    change C₀(J,c.E.hilbert.V) at e
    change C₀(J,d.E.hilbert.V) at η
    exact ZeroAtInftyContinuousMap.ext fun t => hgrading (e t) (η t)
  · intro g e η
    change C₀(J,c.E.hilbert.V) at e
    change C₀(J,d.E.hilbert.V) at η
    exact ZeroAtInftyContinuousMap.ext fun t => hact g (e t) (η t)
  · intro e η
    change C₀(J,c.E.hilbert.V) at e
    change C₀(J,d.E.hilbert.V) at η
    exact ZeroAtInftyContinuousMap.ext fun t => hamp (e t) (η t)
  · let M := z.E.hilbert
    let u : c.E.hilbert.V × d.E.hilbert.V → M.V := fun p => T p.1 p.2
    let L := Finsupp.linearCombination 𝕜 u
    have hgen (i j : c.E.hilbert.V × d.E.hilbert.V) :
        M.inner (P.val (u i)) (u j) = M.inner (u i) (P.val (u j)) := by
      change M.inner (P.val (T i.1 i.2)) (T j.1 j.2) = M.inner (T i.1 i.2) (P.val (T j.1 j.2))
      have h := c.E.hilbert.isAdjoint_star c.operator i.1 j.1
      rw [hc] at h
      rw [hamp, hamp, hinner, hinner, h]
    have hcomb (i : c.E.hilbert.V × d.E.hilbert.V) (b : c.E.hilbert.V × d.E.hilbert.V →₀ 𝕜) :
        M.inner (P.val (u i)) (L b) = M.inner (u i) (P.val (L b)) := by
      induction b using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, M.inner_zero_right, M.inner_zero_right]
      | add b b' hb hb' => rw [map_add, map_add, M.inner_add, M.inner_add, hb, hb']
      | single j r =>
        change M.inner (P.val (u i)) ((Finsupp.linearCombination 𝕜 u) (Finsupp.single j r)) = _
        dsimp only [L]
        rw [Finsupp.linearCombination_single, map_smul, M.inner_smul, M.inner_smul, hgen]
    have hPsa : M.IsAdjoint P.val P.val := by
      have hL : Continuous fun p : M.V × M.V => M.inner (P.val p.1) p.2 :=
        M.continuous_pairing.comp ((P.val.continuous.comp continuous_fst).prodMk continuous_snd)
      have hR : Continuous fun p : M.V × M.V => M.inner p.1 (P.val p.2) :=
        M.continuous_pairing.comp (continuous_fst.prodMk (P.val.continuous.comp continuous_snd))
      intro x y
      exact (denseRange_combination M u hdense).induction_on₂ (isClosed_eq hL hR)
        (fun a b => by
          change M.inner (P.val (L a)) (L b) = M.inner (L a) (P.val (L b))
          induction a using Finsupp.induction_linear with
          | zero => rw [map_zero, map_zero, M.inner_zero_left, M.inner_zero_left]
          | add a a' ha ha' => rw [map_add, map_add, M.inner_add_left, M.inner_add_left, ha, ha']
          | single i r =>
            dsimp only [L]
            rw [Finsupp.linearCombination_single, map_smul, M.inner_smul_left, M.inner_smul_left]
            exact congrArg (fun v : Z.alg.carrier => star r • v) (hcomb i b)) x y
    have hP : IsSelfAdjoint P := Subtype.ext ((M.isAdjoint_star P).unique hPsa)
    exact suspPositiveN m (z := z) P hP hz hPos

theorem suspProduct (h : KasparovCycle.IsKasparovProduct c.toKasparovCycle d.toKasparovCycle z.toKasparovCycle) :
    KasparovCycle.IsKasparovProduct ((suspCycle Y.admissible.2.1 1 c).toKasparovCycle) ((suspCycle Z.admissible.2.1 1 d).toKasparovCycle) ((suspCycle Z.admissible.2.1 1 z).toKasparovCycle) := suspProductN 1 h

end Bost.KK.Suspension
