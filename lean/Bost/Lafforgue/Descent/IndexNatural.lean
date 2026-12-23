module

public import Bost.Lafforgue.Descent.IndexExist
public import Bost.Analytic.NonUnitalComparison
public import Bost.Analytic.KHomotopy

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.TopK Bost.Spec

namespace Bost.Lafforgue

section Intertwine

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] (F : E →L[ℂ] E')

def Intw (T : E →L[ℂ] E) (T' : E' →L[ℂ] E') : Prop := ∀ w, T' (F w) = F (T w)

variable {F} {T S : E →L[ℂ] E} {T' S' : E' →L[ℂ] E'}

theorem intw_one : Intw F 1 1 := fun _ => rfl

theorem Intw.add (hT : Intw F T T') (hS : Intw F S S') : Intw F (T + S) (T' + S') :=
  fun w => by simp only [add_apply, hT w, hS w, map_add]

theorem Intw.sub (hT : Intw F T T') (hS : Intw F S S') : Intw F (T - S) (T' - S') :=
  fun w => by simp only [sub_apply, hT w, hS w, map_sub]

theorem Intw.mul (hT : Intw F T T') (hS : Intw F S S') : Intw F (T * S) (T' * S') :=
  fun w => by simp only [mul_apply_eq_comp, hS w, hT _]

theorem Intw.sum {ι : Type*} (s : Finset ι) {T : ι → E →L[ℂ] E} {T' : ι → E' →L[ℂ] E'}
    (h : ∀ i, Intw F (T i) (T' i)) : Intw F (∑ i ∈ s, T i) (∑ i ∈ s, T' i) :=
  fun w => by simp only [sum_apply, h _ w, map_sum]

theorem Intw.inverse (hT : Intw F T T') (hu : IsUnit T) (hu' : IsUnit T') :
    Intw F (Ring.inverse T) (Ring.inverse T') := fun w => by
  have h1 : T * Ring.inverse T = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : Ring.inverse T' * T' = 1 := Ring.inverse_mul_cancel _ hu'
  calc Ring.inverse T' (F w) = Ring.inverse T' (F ((T * Ring.inverse T) w)) := by
        rw [h1, one_apply_eq_self]
    _ = Ring.inverse T' (T' (F (Ring.inverse T w))) := by rw [mul_apply_eq_comp, hT]
    _ = (Ring.inverse T' * T') (F (Ring.inverse T w)) := rfl
    _ = F (Ring.inverse T w) := by rw [h2, one_apply_eq_self]

theorem Intw.norm_le {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hF : ∀ w, ‖F w‖ ≤ M * ‖w‖)
    (hpre : ∀ y, ∃ w, F w = y ∧ ‖w‖ ≤ C * ‖y‖) (h : Intw F T T') : ‖T'‖ ≤ M * C * ‖T‖ := by
  refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hM hC) (norm_nonneg _)) fun y => ?_
  obtain ⟨w, rfl, hw⟩ := hpre y
  rw [h w]
  calc ‖F (T w)‖ ≤ M * ‖T w‖ := hF _
    _ ≤ M * (‖T‖ * ‖w‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) hM
    _ ≤ M * (‖T‖ * (C * ‖F w‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) hM
    _ = M * C * ‖T‖ * ‖F w‖ := by ring

end Intertwine

variable {B B' : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B']
  [SMulCommClass ℂ B' B'] {Z : BanachPair ℂ B} {Z' : BanachPair ℂ B'} {j : ℤ} {a : ℕ}


structure PairHom (Z : BanachPair ℂ B) (Z' : BanachPair ℂ B') where
  θ : B →ₙₐ[ℂ] B'
  hθ : Continuous θ
  πL : Z.Left →L[ℂ] Z'.Left
  πR : Z.Right →L[ℂ] Z'.Right
  coeff : ∀ (b : B) (z : Z.Right), πR (Z.right b z) = Z'.right (θ b) (πR z)
  pair : ∀ (ξ : Z.Left) (z : Z.Right), Z'.pairing (πL ξ) (πR z) = θ (Z.pairing ξ z)

namespace PairHom

variable (φ : PairHom Z Z')

def unit : BanachUnitization ℂ B →L[ℂ] BanachUnitization ℂ B' :=
  ⟨(unitizedComparison φ.θ).toLinearMap, continuous_unitizedComparison φ.θ φ.hθ⟩

theorem unit_apply (d : BanachUnitization ℂ B) : φ.unit d = unitizedComparison φ.θ d := rfl

theorem uc_fst (d : BanachUnitization ℂ B) :
    (ofLp (unitizedComparison φ.θ d)).fst = (ofLp d).fst := by
  have h := congrArg (fun u : Unitization ℂ B' => u.fst) (unitizedComparison_apply φ.θ d)
  exact h

theorem uc_snd (d : BanachUnitization ℂ B) :
    (ofLp (unitizedComparison φ.θ d)).snd = φ.θ (ofLp d).snd := by
  have h := congrArg (fun u : Unitization ℂ B' => u.snd) (unitizedComparison_apply φ.θ d)
  exact h

theorem unit_surjective (hs : Function.Surjective φ.θ) : Function.Surjective φ.unit := by
  intro d'
  obtain ⟨b, hb⟩ := hs (ofLp d').snd
  refine ⟨toLp 1 ⟨(ofLp d').fst, b⟩, ?_⟩
  apply ofLp_injective 1
  rw [unit_apply, unitizedComparison_apply]
  exact Unitization.ext rfl hb

variable (σ : Type)

def pushR : YR Z σ →L[ℂ] YR Z' σ :=
  φ.πR.prodMap (ContinuousLinearMap.pi fun i => φ.unit.comp (ContinuousLinearMap.proj i))

def pushL : YL Z σ →L[ℂ] YL Z' σ :=
  φ.πL.prodMap (ContinuousLinearMap.pi fun i => φ.unit.comp (ContinuousLinearMap.proj i))

variable {σ}

@[simp] theorem pushR_apply (w : YR Z σ) :
    φ.pushR σ w = (φ.πR w.1, fun i => unitizedComparison φ.θ (w.2 i)) := rfl

@[simp] theorem pushL_apply (w : YL Z σ) :
    φ.pushL σ w = (φ.πL w.1, fun i => unitizedComparison φ.θ (w.2 i)) := rfl
theorem pushR_stdR [DecidableEq σ] (i : σ) : φ.pushR σ (stdR i) = stdR i := by
  refine Prod.ext (by simp [stdR]) (funext fun k => ?_)
  simp only [stdR, pushR_apply, Pi.single_apply]
  split_ifs <;> simp

theorem pushL_stdL [DecidableEq σ] (i : σ) : φ.pushL σ (stdL i) = stdL i := by
  refine Prod.ext (by simp [stdL]) (funext fun k => ?_)
  simp only [stdL, pushL_apply, Pi.single_apply]
  split_ifs <;> simp


theorem ract (d : BanachUnitization ℂ B) (z : Z.Right) :
    φ.πR (ractL Z d z) = ractL Z' (unitizedComparison φ.θ d) (φ.πR z) := by
  rw [ractL_apply, ractL_apply, uc_fst, uc_snd, map_add, map_smul, φ.coeff]

theorem dpair (ξ : Z.Left) (z : Z.Right) :
    unitizedComparison φ.θ (dpairL Z ξ z) = dpairL Z' (φ.πL ξ) (φ.πR z) := by
  rw [dpairL_apply, dpairL_apply, unitizedComparison_include, φ.pair]

variable [Fintype σ]

theorem pushR_yact (y : YR Z σ) (d : BanachUnitization ℂ B) :
    φ.pushR σ (yact y d) = yact (φ.pushR σ y) (unitizedComparison φ.θ d) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [pushR_apply, yact_apply, φ.ract]
  · simp only [pushR_apply, yact_apply, map_mul]

theorem ypair_push (ξ : YL Z σ) (y : YR Z σ) :
    ypair (φ.pushL σ ξ) (φ.pushR σ y) = unitizedComparison φ.θ (ypair ξ y) := by
  simp only [ypair_apply, pushL_apply, pushR_apply, map_add, map_sum, map_mul, φ.dpair]

theorem intw_yrank (y : YR Z σ) (ξ : YL Z σ) :
    Intw (φ.pushR σ) (yrank y ξ) (yrank (φ.pushR σ y) (φ.pushL σ ξ)) := fun w => by
  rw [yrank_apply, yrank_apply, ypair_push, pushR_yact]

theorem intw_embZ {T : Z.Right →L[ℂ] Z.Right} {T' : Z'.Right →L[ℂ] Z'.Right}
    (h : ∀ z, T' (φ.πR z) = φ.πR (T z)) :
    Intw (φ.pushR σ) (embZ T) (embZ T') := fun w => by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [pushR_apply, embZ_apply, h]
  · simp only [pushR_apply, embZ_apply, Pi.zero_apply, map_zero]

theorem intw_iotaD : Intw (φ.pushR σ) iotaD iotaD := fun w => by
  refine Prod.ext ?_ rfl
  simp only [pushR_apply, iotaD_apply, map_zero]

theorem intw_sigOp {κ : Type} [Fintype κ] (y' : κ → YR Z σ) (ξ' : κ → YL Z σ) :
    Intw (φ.pushR σ) (sigOp y' ξ') (sigOp (fun l => φ.pushR σ (y' l)) fun l => φ.pushL σ (ξ' l)) :=
  Intw.sum _ fun l => φ.intw_yrank (y' l) (ξ' l)

variable [DecidableEq σ]

theorem intw_rowOp (y : σ → Z.Right) :
    Intw (φ.pushR σ) (rowOp y) (rowOp fun i => φ.πR (y i)) := fun w => by
  rw [rowOp_apply, rowOp_apply]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [pushR_apply, map_sum, φ.ract]
  · simp only [pushR_apply, Pi.zero_apply, map_zero]

theorem intw_colOp (ξ : σ → Z.Left) :
    Intw (φ.pushR σ) (colOp ξ) (colOp fun i => φ.πL (ξ i)) := fun w => by
  rw [colOp_apply, colOp_apply]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [pushR_apply, map_zero]
  · simp only [pushR_apply, φ.dpair]

variable [CompleteSpace B] [CompleteSpace B']

theorem bounds (hθs : Function.Surjective φ.θ) (hπR : Function.Surjective φ.πR) :
    ∃ K : ℝ, 0 < K ∧ ∀ (σ : Type) [Fintype σ] (T : YR Z σ →L[ℂ] YR Z σ)
      (T' : YR Z' σ →L[ℂ] YR Z' σ), Intw (φ.pushR σ) T T' → ‖T'‖ ≤ K * ‖T‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := φ.πR.exists_preimage_norm_le hπR
  obtain ⟨C₂, hC₂, h₂⟩ := φ.unit.exists_preimage_norm_le (φ.unit_surjective hθs)
  choose g₁ hg₁ hn₁ using h₁
  choose g₂ hg₂ hn₂ using h₂
  have hC : 0 ≤ max C₁ C₂ := le_max_of_le_left hC₁.le
  have hM : 0 ≤ ‖φ.πR‖ + ‖φ.unit‖ := add_nonneg (norm_nonneg φ.πR) (norm_nonneg φ.unit)
  refine ⟨(‖φ.πR‖ + ‖φ.unit‖) * max C₁ C₂ + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hM hC) one_pos, ?_⟩
  intro σ _ T T' h
  have hF : ∀ w : YR Z σ, ‖φ.pushR σ w‖ ≤ (‖φ.πR‖ + ‖φ.unit‖) * ‖w‖ := fun w =>
    norm_prod_le_iff.mpr ⟨(le_opNorm φ.πR w.1).trans (mul_le_mul (le_add_of_nonneg_right
      (norm_nonneg φ.unit)) (norm_fst_le w) (norm_nonneg _) hM),
      (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).mpr fun i =>
        (le_opNorm φ.unit (w.2 i)).trans (mul_le_mul (le_add_of_nonneg_left (norm_nonneg φ.πR))
          ((norm_le_pi_norm w.2 i).trans (norm_snd_le w)) (norm_nonneg _) hM)⟩
  have hpre : ∀ y : YR Z' σ, ∃ w, φ.pushR σ w = y ∧ ‖w‖ ≤ max C₁ C₂ * ‖y‖ := fun y =>
    ⟨(g₁ y.1, fun i => g₂ (y.2 i)), Prod.ext (hg₁ y.1) (funext fun i => hg₂ (y.2 i)),
      norm_prod_le_iff.mpr ⟨(hn₁ y.1).trans (mul_le_mul (le_max_left _ _) (norm_fst_le y)
        (norm_nonneg _) hC), (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
          fun i => (hn₂ (y.2 i)).trans (mul_le_mul (le_max_right _ _)
            ((norm_le_pi_norm y.2 i).trans (norm_snd_le y)) (norm_nonneg _) hC)⟩⟩
  exact (h.norm_le hM hC hF hpre).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

variable {X : Type*} [TopologicalSpace X] {A : Set X}

theorem intw_q {π : IndexProblem Z X A} {π' : IndexProblem Z' X A}
    (hP : ∀ x z, φ.πR ((π.P x).2 z) = (π'.P x).2 (φ.πR z))
    (hQ : ∀ x z, φ.πR ((π.Q x).2 z) = (π'.Q x).2 (φ.πR z))
    (s : StepOne π σ) (s' : StepOne π' σ) (hy : ∀ x i, s'.y x i = φ.πR (s.y x i))
    (hξ : ∀ x i, s'.ξ x i = φ.πL (s.ξ x i)) (x : X) :
    Intw (φ.pushR σ) (s.q x) (s'.q x) := by
  have eP : Intw (φ.pushR σ) (embZ (π.P x).2) (embZ (π'.P x).2) :=
    φ.intw_embZ fun z => (hP x z).symm
  have eQ : Intw (φ.pushR σ) (embZ (π.Q x).2) (embZ (π'.Q x).2) :=
    φ.intw_embZ fun z => (hQ x z).symm
  have hr : Intw (φ.pushR σ) (rowOp (s.y x)) (rowOp (s'.y x)) := by
    rw [show s'.y x = fun i => φ.πR (s.y x i) from funext (hy x)]
    exact φ.intw_rowOp _
  have hc : Intw (φ.pushR σ) (colOp (s.ξ x)) (colOp (s'.ξ x)) := by
    rw [show s'.ξ x = fun i => φ.πL (s.ξ x i) from funext (hξ x)]
    exact φ.intw_colOp _
  have hV : Intw (φ.pushR σ) (vOp (π.P x).2 (π.Q x).2 (s.y x) (s.ξ x))
      (vOp (π'.P x).2 (π'.Q x).2 (s'.y x) (s'.ξ x)) :=
    intw_one.sub ((eQ.mul ((eQ.sub ((eQ.mul eP).mul eQ)).sub (hr.mul hc))).mul eQ)
  have hv : IsUnit (vOp (π.P x).2 (π.Q x).2 (s.y x) (s.ξ x)) :=
    isUnit_one_sub_of_norm_lt_one (R := YR Z σ →L[ℂ] YR Z σ) (s.small_v x)
  have hv' : IsUnit (vOp (π'.P x).2 (π'.Q x).2 (s'.y x) (s'.ξ x)) :=
    isUnit_one_sub_of_norm_lt_one (R := YR Z' σ →L[ℂ] YR Z' σ) (s'.small_v x)
  exact (eP.add φ.intw_iotaD).sub ((((eP.add hc).mul eQ).mul (hV.inverse hv hv')).mul
    (eQ.mul (eP.add hr)))

end PairHom

variable [CompleteSpace B]

theorem IndexData.map_cls_homotopy
    {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (d : IndexData π σ τ) (Φ : unitInterval → (BanachUnitization ℂ B →A[ℂ] BanachUnitization ℂ B'))
    (hΦ : Continuous fun p : unitInterval × BanachUnitization ℂ B => Φ p.1 p.2) :
    TopK.map (Φ 0) j d.cls = TopK.map (Φ 1) j d.cls := by
  have h := TopK.map_eq_of_algHomotopy (fun t => (Φ t).toAlgHom) hΦ j
  have h₀ : continuousAlgHomAt (fun t => (Φ t).toAlgHom) hΦ 0 = Φ 0 :=
    ContinuousAlgHom.ext fun _ => rfl
  have h₁ : continuousAlgHomAt (fun t => (Φ t).toAlgHom) hΦ 1 = Φ 1 :=
    ContinuousAlgHom.ext fun _ => rfl
  rw [h₀, h₁] at h
  rw [h]

variable [CompleteSpace B']

theorem IndexData.map_cls_push (φ : PairHom Z Z')
    {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {π' : IndexProblem Z' (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    (hP : ∀ x z, φ.πR ((π.P x).2 z) = (π'.P x).2 (φ.πR z))
    (hQ : ∀ x z, φ.πR ((π.Q x).2 z) = (π'.Q x).2 (φ.πR z))
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (d : IndexData π σ τ) (d' : IndexData π' σ τ) (hy : ∀ x i, d'.y x i = φ.πR (d.y x i))
    (hξ : ∀ x i, d'.ξ x i = φ.πL (d.ξ x i))
    (hy' : ∀ x l, d'.y' x l = φ.pushR σ (d.y' x l)) (hξ' : ∀ x l, d'.ξ' x l = φ.pushL σ (d.ξ' x l)) :
    TopK.map (unitizedComparisonContinuous φ.θ φ.hθ) j d.cls = d'.cls := by
  have ht : ∀ x, Intw (φ.pushR σ) (tOp (d.q x) (sigOp (d.y' x) (d.ξ' x)))
      (tOp (d'.q x) (sigOp (d'.y' x) (d'.ξ' x))) := fun x => by
    have hq := φ.intw_q hP hQ d.toStepOne d'.toStepOne hy hξ x
    have hs : Intw (φ.pushR σ) (sigOp (d.y' x) (d.ξ' x)) (sigOp (d'.y' x) (d'.ξ' x)) := by
      rw [show d'.y' x = fun l => φ.pushR σ (d.y' x l) from funext (hy' x),
        show d'.ξ' x = fun l => φ.pushL σ (d.ξ' x l) from funext (hξ' x)]
      exact φ.intw_sigOp _ _
    exact (hq.mul ((intw_one.sub ((hq.mul (hq.sub hs)).mul hq)).inverse (d.isUnit_c x)
      (d'.isUnit_c x))).mul hq
  have hout : mapFamily (unitizedComparisonContinuous φ.θ φ.hθ) d.out = d'.out := by
    refine ContinuousMap.ext fun x => Subtype.ext (Matrix.ext fun k l => ?_)
    change unitizedComparison φ.θ (ypair (d.ξ' x k) (tOp (d.q x) (sigOp (d.y' x) (d.ξ' x))
        (d.y' x l))) = ypair (d'.ξ' x k) (tOp (d'.q x) (sigOp (d'.y' x) (d'.ξ' x)) (d'.y' x l))
    rw [hy' x l, hξ' x k, ht x (d.y' x l), φ.ypair_push]
  have hone : mapFamily (unitizedComparisonContinuous φ.θ φ.hθ)
      (ContinuousMap.const (axis ℂ j (a+1) → unitInterval) (blockOne σ τ)) =
      ContinuousMap.const _ (blockOne σ τ) := by
    refine ContinuousMap.ext fun x => Subtype.ext (Matrix.ext fun k l => ?_)
    change unitizedComparison φ.θ ((Matrix.fromBlocks 1 0 0 0 :
      Matrix (σ ⊕ τ) (σ ⊕ τ) (BanachUnitization ℂ B)) k l) =
      (Matrix.fromBlocks 1 0 0 0 : Matrix (σ ⊕ τ) (σ ⊕ τ) (BanachUnitization ℂ B')) k l
    rcases k with k | k <;> rcases l with l | l <;> simp [Matrix.one_apply, apply_ite]
  have key : ∀ (p p' q q' : C(axis ℂ j (a+1) → unitInterval,
      Idempotent (BanachUnitization ℂ B') (σ ⊕ τ)))
      (h : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), p x = q x)
      (h' : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), p' x = q' x), p = p' → q = q' →
      classAt a (pairDifferenceCube p q h) = classAt a (pairDifferenceCube p' q' h') := by
    rintro p p' q q' h h' rfl rfl
    rfl
  unfold IndexData.cls IndexData.cube
  refine (map_classAt_pairDifferenceCube (unitizedComparisonContinuous φ.θ φ.hθ) a
    (p := d.out) (q := ContinuousMap.const _ (blockOne σ τ)) (fun _ hx => d.out_boundary hx)
    (fun x hx => ?_)).trans (key _ _ _ _ _ _ hout hone)
  rw [hout, hone]
  exact d'.out_boundary hx

theorem IndexProblem.exists_map_cls
    (π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1))))
    (π' : IndexProblem Z' (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1))))
    (θ : B →ₙₐ[ℂ] B') (hθ : Continuous θ) (hθs : Function.Surjective θ)
    (πL : Z.Left →L[ℂ] Z'.Left) (πR : Z.Right →L[ℂ] Z'.Right) (hπR : Function.Surjective πR)
    (hcoeff : ∀ (b : B) (z : Z.Right), πR (Z.right b z) = Z'.right (θ b) (πR z))
    (hpair : ∀ (ξ : Z.Left) (z : Z.Right), Z'.pairing (πL ξ) (πR z) = θ (Z.pairing ξ z))
    (hP : ∀ x z, πR ((π.P x).2 z) = (π'.P x).2 (πR z))
    (hQ : ∀ x z, πR ((π.Q x).2 z) = (π'.Q x).2 (πR z)) :
    ∃ (σ τ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Fintype τ) (_ : DecidableEq τ)
      (d : IndexData π σ τ) (d' : IndexData π' σ τ),
      TopK.map (unitizedComparisonContinuous θ hθ) j d.cls = d'.cls := by
  let φ : PairHom Z Z' := ⟨θ, hθ, πL, πR, hcoeff, hpair⟩
  obtain ⟨K, hK, hbd⟩ := φ.bounds hθs hπR
  have hsmall : ∀ (σ : Type) [Fintype σ] {T : YR Z σ →L[ℂ] YR Z σ}
      {T' : YR Z' σ →L[ℂ] YR Z' σ}, Intw (φ.pushR σ) T T' → ‖T‖ < 1 / K → ‖T'‖ < 1 := by
    intro σ _ T T' h hT
    refine (hbd σ T T' h).trans_lt ?_
    rw [lt_div_iff₀ hK] at hT
    linarith
  have hA : IsClosed (Cube.boundary (axis ℂ j (a+1))) := by
    have he : Cube.boundary (axis ℂ j (a+1)) = ⋃ i, (fun u : axis ℂ j (a+1) → unitInterval => u i) ⁻¹'
        ({0, 1} : Set unitInterval) := by
      ext u
      simp [Cube.boundary]
    rw [he]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)
  obtain ⟨n, s, hs⟩ := π.exists_stepOne hA (one_div_pos.mpr hK)
  obtain ⟨m, d, rfl, hd⟩ := s.exists_indexData hA (one_div_pos.mpr hK)
  have hv : ∀ x, ‖embZ (π'.Q x).2 * (kOp (π'.P x).2 (π'.Q x).2 -
      rowOp (fun i => πR (d.y x i)) * colOp (fun i => πL (d.ξ x i))) * embZ (π'.Q x).2‖ < 1 := by
    intro x
    have eP : Intw (φ.pushR (Fin n)) (embZ (π.P x).2) (embZ (π'.P x).2) :=
      φ.intw_embZ fun z => (hP x z).symm
    have eQ : Intw (φ.pushR (Fin n)) (embZ (π.Q x).2) (embZ (π'.Q x).2) :=
      φ.intw_embZ fun z => (hQ x z).symm
    exact hsmall _ ((eQ.mul ((eQ.sub ((eQ.mul eP).mul eQ)).sub
      ((φ.intw_rowOp (d.y x)).mul (φ.intw_colOp (d.ξ x))))).mul eQ) (hs x)
  let s' : StepOne π' (Fin n) :=
    { y := fun x i => πR (d.y x i)
      ξ := fun x i => πL (d.ξ x i)
      continuous_y := continuous_pi fun i => πR.continuous.comp ((continuous_apply i).comp
        d.continuous_y)
      continuous_ξ := continuous_pi fun i => πL.continuous.comp ((continuous_apply i).comp
        d.continuous_ξ)
      small_v := hv
      boundary_y := fun x hx => funext fun i => by simp [d.boundary_y x hx]
      boundary_ξ := fun x hx => funext fun i => by simp [d.boundary_ξ x hx] }
  let d' : IndexData π' (Fin n) (Fin m) :=
    { toStepOne := s'
      y' := fun x l => φ.pushR _ (d.y' x l)
      ξ' := fun x l => φ.pushL _ (d.ξ' x l)
      continuous_y' := continuous_pi fun l => (φ.pushR _).continuous.comp
        ((continuous_apply l).comp d.continuous_y')
      continuous_ξ' := continuous_pi fun l => (φ.pushL _).continuous.comp
        ((continuous_apply l).comp d.continuous_ξ')
      small_c := fun x => by
        have hq := φ.intw_q hP hQ d.toStepOne s' (fun _ _ => rfl) (fun _ _ => rfl) x
        exact hsmall _ ((hq.mul (hq.sub (φ.intw_sigOp (d.y' x) (d.ξ' x)))).mul hq) (hd x)
      boundary_y' := fun x hx => funext fun l => by
        show φ.pushR (Fin n) (d.y' x l) = stdRight l
        rw [d.boundary_y' x hx]
        rcases l with i | i
        · exact φ.pushR_stdR i
        · show φ.pushR (Fin n) 0 = 0
          exact map_zero _
      boundary_ξ' := fun x hx => funext fun l => by
        show φ.pushL (Fin n) (d.ξ' x l) = stdLeft l
        rw [d.boundary_ξ' x hx]
        rcases l with i | i
        · exact φ.pushL_stdL i
        · show φ.pushL (Fin n) 0 = 0
          exact map_zero _ }
  exact ⟨Fin n, Fin m, inferInstance, inferInstance, inferInstance, inferInstance, d, d',
    IndexData.map_cls_push φ hP hQ d d' (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl)⟩

end Bost.Lafforgue
