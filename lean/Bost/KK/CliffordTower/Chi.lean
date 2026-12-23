module

public import Bost.KK.CliffordTower.Cube
public import Bost.KK.CliffordTower.Push
public import Bost.KK.Bott11.BottCycle
public import Bost.KK.Descent.Factorization.PushProduct
public import Bost.KK.Descent.SourceClass

@[expose] public section

noncomputable section
open TopologicalSpace Filter Topology Set ContinuousLinearMap CategoryTheory
open scoped ZeroAtInfty BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace

namespace Bost.KK.CliffordTower

open Analytic Statement Factorization.Kernel BottScalarCycle BottTensor Criterion.Universal
  Complexify Existence Bott11

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

theorem plane_fixed (f : sub X) (x : ℝ) :
    (form X).ι ((form X).re (val X f (x, 0))) = val X f (x, 0) := by
  refine ((form X).conj_eq_self_iff _).1 ?_
  have h := val_reflect X f x 0
  rw [neg_zero] at h
  exact h.symm

def lineEmbedding : openCube 1 → ℝ × ℝ := fun t => (line t, 0)

theorem tendsto_lineEmbedding :
    Tendsto lineEmbedding (cocompact (openCube 1)) (cocompact (ℝ × ℝ)) := by
  have h : Topology.IsClosedEmbedding fun x : ℝ => (x, (0 : ℝ)) :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_id.prodMk continuous_const) (fun _ _ h => (Prod.ext_iff.1 h).1)
      fun s hs => by
        have he : (fun x : ℝ => (x, (0 : ℝ))) '' s = s ×ˢ {0} := by
          ext p
          simp only [mem_image, mem_prod, mem_singleton_iff, Prod.ext_iff]
          constructor
          · rintro ⟨x, hx, rfl, h⟩
            exact ⟨hx, h.symm⟩
          · rintro ⟨hx, h⟩
            exact ⟨p.1, hx, rfl, h.symm⟩
        rw [he]
        exact hs.prod isClosed_singleton
  exact h.tendsto_cocompact.comp line.toCocompactMap.cocompact_tendsto'

def evalFun (f : (planeObj X).alg.carrier) : C₀(openCube 1, X.alg.carrier) where
  toFun t := (form X).re (val X (show sub X from f) (line t, 0))
  continuous_toFun := by
    have hι : Isometry (form X).ι := AddMonoidHomClass.isometry_of_norm (form X).ι (form X).norm_ι
    refine hι.comp_continuous_iff.1 ?_
    have h : (form X).ι ∘ (fun t => (form X).re (val X (show sub X from f) (line t, 0))) =
        fun t => val X (show sub X from f) (line t, 0) :=
      funext fun t => plane_fixed X (show sub X from f) (line t)
    rw [h]
    exact (show sub X from f).1.continuous.comp (line.continuous.prodMk continuous_const)
  zero_at_infty' := by
    refine squeeze_zero_norm (a := fun t => ‖val X (show sub X from f) (line t, 0)‖)
      (fun t => le_of_eq ?_) ?_
    · rw [← (form X).norm_ι, plane_fixed]
    · have h := ((show Tendsto (fun p => val X (show sub X from f) p) (cocompact (ℝ × ℝ)) (𝓝 0)
        from (show sub X from f).1.zero_at_infty').comp tendsto_lineEmbedding).norm
      rw [norm_zero] at h
      exact h

theorem evalFun_ι (f : (planeObj X).alg.carrier) (t : openCube 1) :
    (form X).ι (evalFun X f t) = val X (show sub X from f) (line t, 0) :=
  plane_fixed X (show sub X from f) (line t)

theorem evalFun_mul (f g : (planeObj X).alg.carrier) (t : openCube 1) :
    evalFun X (f * g) t = evalFun X f t * evalFun X g t :=
  (form X).ι_injective (by
    refine (evalFun_ι X (f * g) t).trans (Eq.trans ?_ ((map_mul (form X).ι _ _).symm))
    rw [evalFun_ι, evalFun_ι]
    rfl)

theorem evalFun_star (f : (planeObj X).alg.carrier) (t : openCube 1) :
    evalFun X (star f) t = star (evalFun X f t) :=
  (form X).ι_injective (by
    refine (evalFun_ι X (star f) t).trans (Eq.trans ?_ ((map_star (form X).ι _).symm))
    rw [evalFun_ι]
    rfl)

theorem evalFun_add (f g : (planeObj X).alg.carrier) (t : openCube 1) :
    evalFun X (f + g) t = evalFun X f t + evalFun X g t :=
  (form X).ι_injective (by
    refine (evalFun_ι X (f + g) t).trans (Eq.trans ?_ ((map_add (form X).ι _ _).symm))
    rw [evalFun_ι, evalFun_ι]
    rfl)

theorem evalFun_smul (r : ℝ) (f : (planeObj X).alg.carrier) (t : openCube 1) :
    evalFun X (r • f) t = r • evalFun X f t :=
  (form X).ι_injective (by
    refine (evalFun_ι X (r • f) t).trans (Eq.trans ?_ (((form X).ι_smul r _).symm))
    rw [evalFun_ι, ← Complex.coe_algebraMap, algebraMap_smul]
    rfl)

theorem evalFun_zero (t : openCube 1) : evalFun X 0 t = 0 :=
  (form X).ι_injective (by
    refine (evalFun_ι X 0 t).trans (Eq.trans ?_ ((map_zero (form X).ι).symm))
    rfl)

def evalHom : EquivHom (planeObj X) X.susp where
  toHom :=
    { toFun := fun f => evalFun X f
      map_smul' := fun r f => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
        evalFun_smul X r f t
      map_zero' := ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t => evalFun_zero X t
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
        evalFun_add X f g t
      map_mul' := fun f g => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
        evalFun_mul X f g t
      map_star' := fun f => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
        evalFun_star X f t }
  equivariant g f := ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t => by
    change evalFun X ((planeObj X).alg.action g f) t = X.alg.action g (evalFun X f t)
    refine (form X).ι_injective ((evalFun_ι X _ t).trans ?_)
    change (Complexify.obj X).alg.action g (val X (show sub X from f) (line t, 0)) = _
    rw [← evalFun_ι]
    exact compat X g _

theorem evalHom_surjective : Function.Surjective (evalHom X).toHom := by
  intro h
  let h' : C₀(openCube 1, X.alg.carrier) := h
  let b : ℝ → ℝ := fun y => (1 + y ^ 2)⁻¹
  have hb : Continuous b :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ fun y =>
      ne_of_gt (show (0 : ℝ) < 1 + y ^ 2 by positivity)
  let k : ℝ × ℝ → Cy X := fun p => (b p.2 : ℂ) • (form X).ι (h' (line.symm p.1))
  have hk : Continuous k :=
    (Complex.continuous_ofReal.comp (hb.comp continuous_snd)).smul
      ((AddMonoidHomClass.continuous_of_bound (form X).ι 1 fun c => by
          rw [one_mul, (form X).norm_ι]).comp
      (h'.continuous.comp (line.symm.continuous.comp continuous_fst)))
  have hzero : Tendsto k (cocompact (ℝ × ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun x => ‖h' (line.symm x)‖) (cocompact ℝ) (𝓝 0) := by
      have h₁ : Tendsto (fun x => h' (line.symm x)) (cocompact ℝ) (𝓝 0) :=
        (ZeroAtInftyContinuousMapClass.zero_at_infty h').comp
          line.symm.toCocompactMap.cocompact_tendsto'
      have h₂ := h₁.norm
      rw [norm_zero] at h₂
      exact h₂
    have hbz : Tendsto b (cocompact ℝ) (𝓝 0) := tendsto_inv_sq
    have hbn (y : ℝ) : 0 ≤ b y ∧ b y ≤ 1 :=
      ⟨inv_nonneg.2 (by positivity), inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])⟩
    have hnorm (p : ℝ × ℝ) : ‖k p‖ = b p.2 * ‖h' (line.symm p.1)‖ := by
      change ‖(b p.2 : ℂ) • (form X).ι (h' (line.symm p.1))‖ = _
      rw [norm_smul, (form X).norm_ι, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hbn p.2).1]
    have hle (p : ℝ × ℝ) : ‖k p‖ ≤ ‖h'‖ * b p.2 ∧ ‖k p‖ ≤ ‖h' (line.symm p.1)‖ := by
      rw [hnorm]
      constructor
      · rw [mul_comm ‖h'‖]
        exact mul_le_mul_of_nonneg_left (h'.toBCF.norm_coe_le_norm _) (hbn p.2).1
      · exact mul_le_of_le_one_left (norm_nonneg _) (hbn p.2).2
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h₁ : ∀ᶠ x in cocompact ℝ, ‖h' (line.symm x)‖ < ε := hh.eventually (gt_mem_nhds hε)
    have h₂ : ∀ᶠ y in cocompact ℝ, ‖h'‖ * b y < ε := by
      have h₃ := hbz.const_mul ‖h'‖
      rw [mul_zero] at h₃
      exact h₃.eventually (gt_mem_nhds hε)
    obtain ⟨K, hK, h₁'⟩ := hasBasis_cocompact.eventually_iff.mp h₁
    obtain ⟨L, hL, h₂'⟩ := hasBasis_cocompact.eventually_iff.mp h₂
    refine hasBasis_cocompact.eventually_iff.mpr ⟨K ×ˢ L, hK.prod hL, fun p hp => ?_⟩
    rw [dist_zero_right]
    by_cases hx : p.1 ∈ K
    · exact (hle p).1.trans_lt (h₂' fun hy => hp ⟨hx, hy⟩)
    · exact (hle p).2.trans_lt (h₁' hx)
  have hmem : (⟨⟨k, hk⟩, hzero⟩ : Amb X) ∈ sub X := fun x y => by
    change k (x, -y) = (form X).conj (k (x, y))
    have hc : (form X).conj (k (x, y)) = k (x, y) := by
      change (form X).conj ((b y : ℂ) • (form X).ι (h' (line.symm x))) = _
      rw [(form X).conj_smul, (form X).conj_ι, Complex.conj_ofReal]
    rw [hc]
    change (b (-y) : ℂ) • _ = (b y : ℂ) • _
    simp only [b, neg_sq]
  refine ⟨⟨_, hmem⟩, ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t => ?_⟩
  change (form X).re ((b 0 : ℂ) • (form X).ι (h' (line.symm (line t)))) = h' t
  have h0 : b 0 = 1 := by norm_num [b]
  rw [h0, Complex.ofReal_one, one_smul, (form X).re_ι, line.symm_apply_apply]

theorem evalHom_const (a : X.alg.carrier) (f : sub X) (g : X.susp.alg.carrier) :
    ((base X).step.rep a).val ((evalHom X).toHom f * g) =
      (evalHom X).toHom (show (planeObj X).alg.carrier from constElement X a f) * g :=
  ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t => by
    let f₀ : (planeObj X).alg.carrier := f
    let f₁ : (planeObj X).alg.carrier := constElement X a f
    have h : evalFun X f₁ t = a * evalFun X f₀ t :=
      (form X).ι_injective (by
        refine (evalFun_ι X f₁ t).trans (Eq.trans ?_ ((map_mul (form X).ι _ _).symm))
        rw [evalFun_ι]
        rfl)
    change a * (evalFun X f₀ t * (show C₀(openCube 1, X.alg.carrier) from g) t) =
      evalFun X f₁ t * (show C₀(openCube 1, X.alg.carrier) from g) t
    rw [h, mul_assoc]

def realBott : PUnit.{1} × ℝ →ᵇ ℝ := normalized coord₁ 0

theorem realBott_value (x : ℝ) : bottFunction.toFun (x, 0) = (realBott (PUnit.unit, x) : ℂ) := by
  have h : radial (x, 0) = (1 + x ^ 2)⁻¹ := by
    unfold radial
    rw [zero_pow two_ne_zero, add_zero]
  have hc : coordinate (x, 0) = (x : ℂ) := by simp [coordinate]
  have hr : realBott (PUnit.unit, x) = x / Real.sqrt (1 + x ^ 2) := by
    change normalized coord₁ 0 (PUnit.unit, x) = _
    rw [normalized_apply, Fin.sum_univ_one]
    rfl
  change (Real.sqrt (radial (x, 0)) : ℂ) * coordinate (x, 0) = _
  rw [h, hc, hr, Real.sqrt_inv, ← Complex.ofReal_mul, inv_mul_eq_div]

theorem evalHom_bott (m : Bott11.Multiplier)
    (hm : ∀ x : ℝ, m.toFun (x, 0) = (realBott (PUnit.unit, x) : ℂ)) (f : sub X)
    (g : X.susp.alg.carrier) :
    ((base X).step.mult realBott).val ((evalHom X).toHom f * g) =
      (evalHom X).toHom (show (planeObj X).alg.carrier from mulElement X m f) * g :=
  ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t => by
    let f₀ : (planeObj X).alg.carrier := f
    let f₁ : (planeObj X).alg.carrier := mulElement X m f
    have h : evalFun X f₁ t = realBott (PUnit.unit, line t) • evalFun X f₀ t :=
      (form X).ι_injective (by
        refine (evalFun_ι X f₁ t).trans (Eq.trans ?_ (((form X).ι_smul _ _).symm))
        rw [evalFun_ι]
        change val X (mulElement X m f) (line t, 0) =
          (realBott (PUnit.unit, line t) : ℂ) • val X f (line t, 0)
        rw [val_mulElement, hm])
    change realBott (PUnit.unit, line t) •
        (evalFun X f₀ t * (show C₀(openCube 1, X.alg.carrier) from g) t) =
      evalFun X f₁ t * (show C₀(openCube 1, X.alg.carrier) from g) t
    rw [h, smul_mul_assoc]

theorem sigma_split : sigma = upperMatrix + lowerMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma, upperMatrix, lowerMatrix]

theorem parity_gradingMatrix : parity = gradingMatrix := rfl

def evalWitness : KasparovCycle.PushWitness (bottCycle X).toKasparovCycle (evalHom X).toHom
    (eta X).toKasparovCycle where
  T := pushT (evalHom X)
  inner e e' c c' := pushT_inner (evalHom X) e e' c c'
  right e c c' := pushT_right (evalHom X) e c c'
  dense := dense_pushT (evalHom X) (evalHom_surjective X).denseRange
  rep a e c := by
    have h : ((eta X).representation a).comp ((pushT (evalHom X)).flip c) =
        ((pushT (evalHom X)).flip c).comp ((bottCycle X).representation a) := by
      refine ext_dense fun w f => ?_
      have h₁ : (bottCycle X).representation a (tm (planeObj X) (Fin 2) w f) =
          tm (planeObj X) (Fin 2) w (constElement X a f) :=
        lift_tm (κ := Fin 2) (Y := planeObj X) (constHom X a) w f
      change (eta X).representation a (pushT (evalHom X) (tm (planeObj X) (Fin 2) w f) c) =
        pushT (evalHom X) ((bottCycle X).representation a (tm (planeObj X) (Fin 2) w f)) c
      rw [h₁]
      exact (congrArg ((eta X).representation a) (pushT_tm (evalHom X) w f c)).trans
        ((representation_tm (base X).step a w ((evalHom X).toHom f * c)).trans
          ((congrArg (tm X.susp (Fin 2) w) (evalHom_const X a f c)).trans
            (pushT_tm (evalHom X) w (show (planeObj X).alg.carrier from constElement X a f) c).symm))
    exact DFunLike.congr_fun h e
  grading e c := by
    have h : (eta X).grading.val.comp ((pushT (evalHom X)).flip c) =
        ((pushT (evalHom X)).flip c).comp (bottCycle X).grading.val := by
      refine ext_dense fun w f => ?_
      have h₁ : (bottCycle X).grading.val (tm (planeObj X) (Fin 2) w f) =
          tm (planeObj X) (Fin 2) (matrixOp (Fin 2) gradingMatrix w) f :=
        amp_tm (Y := planeObj X) gradingMatrix w f
      change (eta X).grading.val (pushT (evalHom X) (tm (planeObj X) (Fin 2) w f) c) =
        pushT (evalHom X) ((bottCycle X).grading.val (tm (planeObj X) (Fin 2) w f)) c
      rw [h₁]
      exact (congrArg (eta X).grading.val (pushT_tm (evalHom X) w f c)).trans
        ((amp_tm (Y := X.susp) parity w _).trans
          (pushT_tm (evalHom X) (matrixOp (Fin 2) gradingMatrix w) f c).symm)
    exact DFunLike.congr_fun h e
  act g e c := by
    let a₁ := ((bottCycle X).E.act g).toLinearIsometry.toContinuousLinearMap
    let a₂ := ((eta X).E.act g).toLinearIsometry.toContinuousLinearMap
    have h : a₂.comp ((pushT (evalHom X)).flip c) =
        ((pushT (evalHom X)).flip (X.susp.alg.action g c)).comp a₁ := by
      refine ext_dense fun w f => ?_
      have h₁ : a₁ (tm (planeObj X) (Fin 2) w f) =
          tm (planeObj X) (Fin 2) w ((planeObj X).alg.action g f) :=
        act_tm (Y := planeObj X) g w f
      change a₂ (pushT (evalHom X) (tm (planeObj X) (Fin 2) w f) c) =
        pushT (evalHom X) (a₁ (tm (planeObj X) (Fin 2) w f)) (X.susp.alg.action g c)
      rw [h₁]
      exact (congrArg a₂ (pushT_tm (evalHom X) w f c)).trans
        ((act_tm (Y := X.susp) g w ((evalHom X).toHom f * c)).trans
          ((congrArg (tm X.susp (Fin 2) w)
            ((map_mul (X.susp.alg.action g) _ _).trans
              (congrArg (· * X.susp.alg.action g c) ((evalHom X).equivariant g f).symm))).trans
            (pushT_tm (evalHom X) w ((planeObj X).alg.action g f) (X.susp.alg.action g c)).symm))
    exact DFunLike.congr_fun h e
  operator e c := by
    let A : (thilb X.susp (Fin 2)).V →L[ℝ] (thilb X.susp (Fin 2)).V :=
      (operator (base X).step frame₁ (normalized coord₁)).val
    let B : (thilb (planeObj X) (Fin 2)).V →L[ℝ] (thilb (planeObj X) (Fin 2)).V :=
      (bottOperator X).val
    have h : A.comp ((pushT (evalHom X)).flip c) = ((pushT (evalHom X)).flip c).comp B := by
      refine ext_dense fun w f => ?_
      have h₁ : B (tm (planeObj X) (Fin 2) w f) =
          tm (planeObj X) (Fin 2) (matrixOp (Fin 2) upperMatrix w)
              (mulElement X bottFunction f) +
            tm (planeObj X) (Fin 2) (matrixOp (Fin 2) lowerMatrix w)
              (mulElement X bottFunction.conjugate f) :=
        congrArg₂ (· + ·)
          ((congrArg (Bott11.amp X upperMatrix).val (Bott11.lift_tm X (wOp X) w f)).trans
            (Bott11.amp_tm X upperMatrix w _))
          ((congrArg (Bott11.amp X lowerMatrix).val (Bott11.lift_tm X (wBarOp X) w f)).trans
            (Bott11.amp_tm X lowerMatrix w _))
      change A (pushT (evalHom X) (tm (planeObj X) (Fin 2) w f) c) =
        pushT (evalHom X) (B (tm (planeObj X) (Fin 2) w f)) c
      rw [h₁, map_add, _root_.add_apply]
      refine (congrArg A (pushT_tm (evalHom X) w f c)).trans (Eq.trans ?_ (congrArg₂ (· + ·)
        (pushT_tm (evalHom X) (matrixOp (Fin 2) upperMatrix w)
          (show (planeObj X).alg.carrier from mulElement X bottFunction f) c).symm
        (pushT_tm (evalHom X) (matrixOp (Fin 2) lowerMatrix w)
          (show (planeObj X).alg.carrier from mulElement X bottFunction.conjugate f) c).symm))
      refine (operator_tm (base X).step frame₁ (normalized coord₁) w
        ((evalHom X).toHom f * c)).trans ?_
      rw [Fin.sum_univ_one]
      have hop : matrixOp (Fin 2) (frame₁.gen 0) w =
          matrixOp (Fin 2) upperMatrix w + matrixOp (Fin 2) lowerMatrix w := by
        change matrixOp (Fin 2) sigma w = _
        rw [sigma_split, map_add]
        rfl
      have hbar (x : ℝ) : bottFunction.conjugate.toFun (x, 0) =
          (realBott (PUnit.unit, x) : ℂ) := by
        change (starRingEnd ℂ) (bottFunction.toFun (x, 0)) = _
        rw [realBott_value, Complex.conj_ofReal]
      have h₂ := evalHom_bott X bottFunction.conjugate hbar f c
      have h₃ := evalHom_bott X bottFunction realBott_value f c
      rw [hop]
      refine (show tm X.susp (Fin 2)
          (matrixOp (Fin 2) upperMatrix w + matrixOp (Fin 2) lowerMatrix w)
          (((base X).step.mult realBott).val ((evalHom X).toHom f * c)) =
        tm X.susp (Fin 2) (matrixOp (Fin 2) upperMatrix w)
            (((base X).step.mult realBott).val ((evalHom X).toHom f * c)) +
          tm X.susp (Fin 2) (matrixOp (Fin 2) lowerMatrix w)
            (((base X).step.mult realBott).val ((evalHom X).toHom f * c)) from ?_).trans ?_
      · exact DFunLike.congr_fun (map_add (HilbertTensor.tmul (Self X.susp) (Coord (Fin 2)))
          (matrixOp (Fin 2) upperMatrix w) (matrixOp (Fin 2) lowerMatrix w)) _
      · exact congrArg₂ (· + ·)
          (congrArg (tm X.susp (Fin 2) (matrixOp (Fin 2) upperMatrix w)) h₃)
          (congrArg (tm X.susp (Fin 2) (matrixOp (Fin 2) lowerMatrix w)) h₂)
    exact DFunLike.congr_fun h e

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem bott_eval : bottClass X ≫ ofHom (evalHom X) = cls (eta X) := by
  have h := Factorization.pushWitnessProduct (bottCycle X).toKasparovCycle (evalHom X).toHom
    (evalHom X).norm_le (evalHom X).equivariant
    (RealCStar.mem_closure_span_mul_star_rclike X.susp.admissible.2.1) (eta X).toKasparovCycle
    (star_bottOperator X) (star_operator (base X).step frame₁ (normalized coord₁))
    (evalWitness X)
  rw [ofHom_eq_cls_selfHomCycle]
  exact comp_eq_of_isKasparovProduct (bottCycle X) (selfHomCycle (evalHom X)) (eta X) h

def chi : X ⟶ X.susp := bottClass X ≫ ofHom (evalHom X)

theorem chi_cube : (chi X ≫ chi X.susp) ≫ chi X.susp.susp = 0 := by
  have h (Y : Obj.{u} ℝ G) : chi Y = cls (eta Y) := bott_eval Y
  rw [h, h, h]
  exact eta_cube X

end Bost.KK.CliffordTower
