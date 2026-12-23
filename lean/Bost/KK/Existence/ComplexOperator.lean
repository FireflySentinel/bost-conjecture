module

public import Bost.KK.Existence.ComplexModule
public import Bost.Analytic.HilbertModuleCompact

@[expose] public section

noncomputable section

namespace Bost.KK.Existence

open Complex Analytic

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B]
  [StarModule ℝ B]
  {B' : Type*} [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  (R : RealForm B B') (M : HilbertModule ℝ B)

namespace ComplexModule

open Cx

def module : HilbertModule ℂ B' := (preHilbert R M).toModule

def embed : Cx M.V →ₗ[ℂ] (module R M).V := (preHilbert R M).embed

omit [StarModule ℝ B] in
theorem inner_embed (z w : Cx M.V) :
    (module R M).inner (embed R M z) (embed R M w) = pairFun R M z w :=
  (preHilbert R M).inner_embed z w

omit [StarModule ℝ B] in
theorem right_embed (b : B') (z : Cx M.V) :
    (module R M).right b (embed R M z) = embed R M (rightFun R M b z) :=
  (preHilbert R M).right_embed b z

omit [StarModule ℝ B] in
theorem denseRange_embed : DenseRange (embed R M) := (preHilbert R M).denseRange_embed

omit [StarModule ℝ B] in
theorem norm_embed_sq (z : Cx M.V) : ‖embed R M z‖ ^ 2 = ‖pairFun R M z z‖ :=
  (preHilbert R M).norm_embed_sq z

omit [StarModule ℝ B] in
theorem ext_embed {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {F G : (module R M).V →L[ℂ] W} (h : ∀ z, F (embed R M z) = G (embed R M z)) : F = G :=
  (preHilbert R M).ext_embed h

omit [StarModule ℝ B] in
theorem mk_real_smul (r : ℝ) (x : M.V) : mk (r • x) (0 : M.V) = (r : ℂ) • mk x 0 := by
  ext <;> simp only [fst_smul, snd_smul, fst_mk, snd_mk, Complex.ofReal_re, Complex.ofReal_im,
    zero_smul, smul_zero, sub_zero, add_zero]

omit [StarModule ℝ B] in
theorem mk_eq (x y : M.V) : mk x y = mk x 0 + I • mk y 0 := by
  ext <;> simp

def realEmbed : M.V →ₗ[ℝ] (module R M).V where
  toFun x := embed R M (mk x 0)
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext <;> simp
  map_smul' r x := by
    rw [mk_real_smul, map_smul, RingHom.id_apply, Complex.coe_smul]

omit [StarModule ℝ B] in
theorem realEmbed_apply (x : M.V) : realEmbed R M x = embed R M (mk x 0) := rfl

omit [StarModule ℝ B] in
theorem embed_mk (x y : M.V) :
    embed R M (mk x y) = realEmbed R M x + I • realEmbed R M y := by
  rw [mk_eq, map_add, map_smul, realEmbed_apply, realEmbed_apply]

omit [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem pairFun_mk_mk (x y : M.V) :
    pairFun R M (mk x 0) (mk y 0) = R.ι (M.inner x y) := by
  simp [pairFun]

omit [StarModule ℝ B] in
theorem inner_realEmbed (x y : M.V) :
    (module R M).inner (realEmbed R M x) (realEmbed R M y) = R.ι (M.inner x y) := by
  rw [realEmbed_apply, realEmbed_apply, inner_embed, pairFun_mk_mk]

omit [StarModule ℝ B] in
theorem norm_realEmbed (x : M.V) : ‖realEmbed R M x‖ = ‖x‖ := by
  have h := norm_embed_sq R M (mk x 0)
  rw [pairFun_mk_mk, R.norm_ι, M.inner_norm, ← realEmbed_apply] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

omit [StarModule ℝ B] in
theorem right_realEmbed (b : B) (x : M.V) :
    (module R M).right (R.ι b) (realEmbed R M x) = realEmbed R M (M.right b x) := by
  rw [realEmbed_apply, right_embed, realEmbed_apply]
  congr 1
  ext <;> simp [R.re_ι, R.im_ι]

omit [StarModule ℝ B] in
theorem ι_inner_le (z : Cx M.V) :
    R.ι (M.inner (fst z) (fst z)) ≤ R.ι (R.re (pairFun R M z z)) ∧
      R.ι (M.inner (snd z) (snd z)) ≤ R.ι (R.re (pairFun R M z z)) := by
  rw [re_pairFun, map_add]
  exact ⟨le_add_of_nonneg_right (ι_inner_nonneg R M _), le_add_of_nonneg_left (ι_inner_nonneg R M _)⟩

omit [CStarRing B] [PartialOrder B'] [StarOrderedRing B'] in
omit [StarModule ℝ B] in
theorem norm_ι_re_le (p : B') : ‖R.ι (R.re p)‖ ≤ ‖p‖ := by
  rw [ι_re_eq, norm_smul]
  calc ‖(2⁻¹ : ℝ)‖ * ‖p + R.conj p‖ ≤ 2⁻¹ * (‖p‖ + ‖R.conj p‖) := by
        rw [Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖p‖ := by rw [R.norm_conj']; ring

omit [StarModule ℝ B] in
theorem norm_fst_sq_le (z : Cx M.V) : ‖fst z‖ ^ 2 ≤ ‖pairFun R M z z‖ := by
  rw [← M.inner_norm, ← R.norm_ι]
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (ι_inner_le R M z).1 (ι_inner_nonneg R M _)).trans
    (norm_ι_re_le R _)

omit [StarModule ℝ B] in
theorem norm_snd_sq_le (z : Cx M.V) : ‖snd z‖ ^ 2 ≤ ‖pairFun R M z z‖ := by
  rw [← M.inner_norm, ← R.norm_ι]
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (ι_inner_le R M z).2 (ι_inner_nonneg R M _)).trans
    (norm_ι_re_le R _)

omit [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem norm_pairFun_self_le (z : Cx M.V) :
    ‖pairFun R M z z‖ ≤ (‖fst z‖ + ‖snd z‖) ^ 2 := by
  rw [pairFun]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, R.norm_ι, R.norm_ι]
  have h₁ := M.inner_bound (fst z) (fst z)
  have h₂ := M.inner_bound (snd z) (snd z)
  have h₃ := M.inner_bound (fst z) (snd z)
  have h₄ := M.inner_bound (snd z) (fst z)
  calc ‖M.inner (fst z) (fst z) + M.inner (snd z) (snd z)‖ +
        ‖M.inner (fst z) (snd z) - M.inner (snd z) (fst z)‖
      ≤ (‖M.inner (fst z) (fst z)‖ + ‖M.inner (snd z) (snd z)‖) +
        (‖M.inner (fst z) (snd z)‖ + ‖M.inner (snd z) (fst z)‖) :=
        add_le_add (norm_add_le _ _) (norm_sub_le _ _)
    _ ≤ _ := by nlinarith [norm_nonneg (fst z), norm_nonneg (snd z)]

def opFun (T : M.V →L[ℝ] M.V) : Cx M.V →ₗ[ℂ] Cx M.V where
  toFun z := mk (T (fst z)) (T (snd z))
  map_add' z w := by ext <;> simp
  map_smul' c z := by ext <;> simp [map_smul]

omit [StarModule ℝ B] in
@[simp] theorem fst_opFun (T : M.V →L[ℝ] M.V) (z : Cx M.V) : fst (opFun M T z) = T (fst z) := rfl

omit [StarModule ℝ B] in
@[simp] theorem snd_opFun (T : M.V →L[ℝ] M.V) (z : Cx M.V) : snd (opFun M T z) = T (snd z) := rfl

omit [StarModule ℝ B] in
theorem opFun_bound (T : M.V →L[ℝ] M.V) (z : Cx M.V) :
    ‖pairFun R M (opFun M T z) (opFun M T z)‖ ≤ (2 * ‖T‖) ^ 2 * ‖pairFun R M z z‖ := by
  have hp := norm_nonneg (pairFun R M z z)
  have h₁ : ‖fst z‖ ≤ Real.sqrt ‖pairFun R M z z‖ := Real.le_sqrt_of_sq_le (norm_fst_sq_le R M z)
  have h₂ : ‖snd z‖ ≤ Real.sqrt ‖pairFun R M z z‖ := Real.le_sqrt_of_sq_le (norm_snd_sq_le R M z)
  have hs := Real.sq_sqrt hp
  refine (norm_pairFun_self_le R M _).trans ?_
  rw [fst_opFun, snd_opFun]
  have e₁ := T.le_opNorm (fst z)
  have e₂ := T.le_opNorm (snd z)
  have hT := norm_nonneg T
  have hsq := Real.sqrt_nonneg ‖pairFun R M z z‖
  have hsum : ‖T (fst z)‖ + ‖T (snd z)‖ ≤ ‖T‖ * (2 * Real.sqrt ‖pairFun R M z z‖) := by
    have a₁ := mul_le_mul_of_nonneg_left h₁ hT
    have a₂ := mul_le_mul_of_nonneg_left h₂ hT
    linarith
  calc (‖T (fst z)‖ + ‖T (snd z)‖) ^ 2 ≤ (‖T‖ * (2 * Real.sqrt ‖pairFun R M z z‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum 2
    _ = (2 * ‖T‖) ^ 2 * Real.sqrt ‖pairFun R M z z‖ ^ 2 := by ring
    _ = (2 * ‖T‖) ^ 2 * ‖pairFun R M z z‖ := by rw [hs]

def complexify (T : M.V →L[ℝ] M.V) : (module R M).V →L[ℂ] (module R M).V :=
  (preHilbert R M).extend (preHilbert R M) (opFun M T) (2 * ‖T‖) (by positivity) (opFun_bound R M T)

omit [StarModule ℝ B] in
theorem complexify_embed (T : M.V →L[ℝ] M.V) (z : Cx M.V) :
    complexify R M T (embed R M z) = embed R M (opFun M T z) :=
  (preHilbert R M).extend_embed _ _ _ _ _ z

omit [StarModule ℝ B] in
theorem complexify_realEmbed (T : M.V →L[ℝ] M.V) (x : M.V) :
    complexify R M T (realEmbed R M x) = realEmbed R M (T x) := by
  rw [realEmbed_apply, complexify_embed, realEmbed_apply]
  congr 1
  ext <;> simp

omit [StarModule ℝ B] in
theorem norm_complexify_le (T : M.V →L[ℝ] M.V) : ‖complexify R M T‖ ≤ 2 * ‖T‖ :=
  (preHilbert R M).norm_extend_le _ _ _ _ _

omit [StarModule ℝ B] in
theorem complexify_add (T S : M.V →L[ℝ] M.V) :
    complexify R M (T + S) = complexify R M T + complexify R M S :=
  ext_embed R M fun z => by
    rw [add_apply, complexify_embed, complexify_embed, complexify_embed,
      ← map_add]
    rfl

omit [StarModule ℝ B] in
theorem complexify_smul (r : ℝ) (T : M.V →L[ℝ] M.V) :
    complexify R M (r • T) = (r : ℂ) • complexify R M T :=
  ext_embed R M fun z => by
    rw [smul_apply, complexify_embed, complexify_embed, ← map_smul]
    congr 1
    ext <;> simp only [fst_opFun, snd_opFun, fst_smul, snd_smul, Complex.ofReal_re,
      Complex.ofReal_im, smul_apply, zero_smul, sub_zero, zero_add]

omit [StarModule ℝ B] in
theorem complexify_mul (T S : M.V →L[ℝ] M.V) :
    complexify R M (T * S) = complexify R M T * complexify R M S :=
  ext_embed R M fun z => by
    rw [mul_apply_eq_comp, complexify_embed, complexify_embed, complexify_embed]
    congr 1

omit [StarModule ℝ B] in
theorem complexify_one : complexify R M 1 = 1 :=
  ext_embed R M fun z => by
    rw [complexify_embed, one_apply_eq_self]
    congr 1

omit [StarModule ℝ B] in
theorem complexify_zero : complexify R M 0 = 0 :=
  ext_embed R M fun z => by
    rw [complexify_embed, zero_apply]
    rw [show opFun M (0 : M.V →L[ℝ] M.V) z = 0 by ext <;> simp, map_zero]

omit [StarModule ℝ B] in
theorem complexify_neg (T : M.V →L[ℝ] M.V) : complexify R M (-T) = -complexify R M T := by
  rw [← neg_one_smul ℝ T, complexify_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

omit [StarModule ℝ B] in
theorem complexify_sub (T S : M.V →L[ℝ] M.V) :
    complexify R M (T - S) = complexify R M T - complexify R M S := by
  rw [sub_eq_add_neg, complexify_add, complexify_neg, sub_eq_add_neg]

def complexifyL : (M.V →L[ℝ] M.V) →L[ℝ] ((module R M).V →L[ℂ] (module R M).V) :=
  LinearMap.mkContinuous
    { toFun := complexify R M
      map_add' := complexify_add R M
      map_smul' r T := by rw [complexify_smul, RingHom.id_apply, Complex.coe_smul] } 2
    (fun T => (norm_complexify_le R M T))

omit [StarModule ℝ B] in
@[simp] theorem complexifyL_apply (T : M.V →L[ℝ] M.V) : complexifyL R M T = complexify R M T := rfl

omit [StarModule ℝ B] in
theorem continuous_complexify : Continuous (complexify R M) := (complexifyL R M).continuous

omit [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem pairFun_opFun_adjoint {T S : M.V →L[ℝ] M.V} (h : M.IsAdjoint T S) (z w : Cx M.V) :
    pairFun R M (opFun M T z) w = pairFun R M z (opFun M S w) := by
  simp only [pairFun, fst_opFun, snd_opFun]
  rw [h, h, h, h]

omit [StarModule ℝ B] in
theorem complexify_isAdjoint {T S : M.V →L[ℝ] M.V} (h : M.IsAdjoint T S) :
    (module R M).IsAdjoint (complexify R M T) (complexify R M S) := fun v w =>
  (preHilbert R M).inner_extend_adjoint (preHilbert R M) (opFun M T) _ _ (opFun_bound R M T)
    (opFun M S) _ _ (opFun_bound R M S) (pairFun_opFun_adjoint R M h) v w

theorem complexify_mem_adjointable {T : M.V →L[ℝ] M.V} (hT : T ∈ M.adjointable) :
    complexify R M T ∈ (module R M).adjointable := by
  obtain ⟨S, hS⟩ := hT
  exact ⟨complexify R M S, complexify_isAdjoint R M hS⟩

def complexifyAdj (T : M.adjointable) : (module R M).adjointable :=
  ⟨complexify R M T.val, complexify_mem_adjointable R M T.property⟩

@[simp] theorem complexifyAdj_val (T : M.adjointable) :
    (complexifyAdj R M T).val = complexify R M T.val := rfl

omit [StarModule ℝ B] in
theorem complexify_rankOne (x y : M.V) :
    complexify R M (M.rankOne x y) = (module R M).rankOne (realEmbed R M x) (realEmbed R M y) :=
  ext_embed R M fun z => by
    rw [complexify_embed, HilbertModule.rankOne_apply, realEmbed_apply R M y, inner_embed,
      realEmbed_apply R M x, right_embed]
    congr 1
    ext <;> simp [re_pairFun, im_pairFun]

omit [StarModule ℝ B] in
theorem complexify_mem_compact {T : M.V →L[ℝ] M.V} (hT : T ∈ M.compactOperators) :
    complexify R M T ∈ (module R M).compactOperators := by
  let F := Submodule.span ℝ (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2)
  have hF : ∀ S ∈ F, complexify R M S ∈ (module R M).compactOperators := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hS
      rw [complexify_rankOne]
      exact (module R M).rankOne_mem_compact _ _
    | zero => rw [complexify_zero]; exact Submodule.zero_mem _
    | add S S' _ _ h h' => rw [complexify_add]; exact Submodule.add_mem _ h h'
    | smul r S _ h => rw [complexify_smul]; exact Submodule.smul_mem _ _ h
  exact closure_minimal hF ((module R M).isClosed_compactOperators.preimage
    (continuous_complexify R M)) hT

end ComplexModule

end Bost.KK.Existence
