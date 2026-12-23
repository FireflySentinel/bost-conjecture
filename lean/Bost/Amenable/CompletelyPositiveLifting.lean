module

public import OAI.Analysis.WeakInfiniteness.TensorFoundations
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange
public import OAI.Analysis.JiangSu.CentralSequences.QuasicentralFinite
public import Bost.Analytic.ClosedStarIdealQuotient
public import Bost.Analytic.CStarSqrtCommutator

@[expose] public noncomputable section

open Filter Topology TopologicalSpace OAI.WeakPureInfiniteness OAI.Pureness
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.Lifting

local instance liftingMatrixRealModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : Type*} [Fintype n] :
    Module ℝ (CStarMatrix n n A) := Module.complexToReal _

section Compression

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

omit [PartialOrder B] [StarOrderedRing B] in
theorem matrix_sum_apply {ι m n : Type*} [Fintype ι] (M : ι → CStarMatrix m n B) (i : m) (j : n) :
    (∑ k, M k) i j = ∑ k, M k i j :=
  map_sum (AddMonoidHom.mk' (fun N : CStarMatrix m n B => N i j) fun _ _ => rfl) M Finset.univ

theorem matrix_gram_nonneg {m : ℕ} {κ : Type*} [Fintype κ] (z : κ → Fin m → B) :
    0 ≤ (CStarMatrix.ofMatrix (fun a b => ∑ k, star (z k a) * z k b) :
      CStarMatrix (Fin m) (Fin m) B) := by
  rcases isEmpty_or_nonempty (Fin m) with _ | ⟨⟨a₀⟩⟩
  · exact le_of_eq (CStarMatrix.ext fun a => isEmptyElim a)
  let Z (k : κ) : CStarMatrix (Fin m) (Fin m) B :=
    CStarMatrix.ofMatrix fun r b => if r = a₀ then z k b else 0
  have he : (CStarMatrix.ofMatrix (fun a b => ∑ k, star (z k a) * z k b) :
      CStarMatrix (Fin m) (Fin m) B) = ∑ k, star (Z k) * Z k := by
    apply CStarMatrix.ext
    intro a b
    rw [matrix_sum_apply]
    change (∑ k, star (z k a) * z k b) = ∑ k, (star (Z k) * Z k) a b
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single a₀]
    · change _ = star (if a₀ = a₀ then z k a else 0) * (if a₀ = a₀ then z k b else 0)
      simp
    · intro r _ hr
      change star (if r = a₀ then z k a else 0) * (if r = a₀ then z k b else 0) = 0
      simp [hr]
    · simp
  rw [he]
  exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg _

variable {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  {I : Type*} [Fintype I] [DecidableEq I]

def singleHom (p : I) : B →⋆ₙₐ[ℂ] CStarMatrix I I B where
  toFun b := CStarMatrix.ofMatrix (Matrix.single p p b)
  map_zero' := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.single p p (0 : B) i j = 0
    simp
  map_add' a b := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.single p p (a + b) i j = Matrix.single p p a i j + Matrix.single p p b i j
    rw [Matrix.single_add]
    rfl
  map_smul' c a := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.single p p (c • a) i j = c • Matrix.single p p a i j
    rw [← Matrix.smul_single]
    rfl
  map_mul' a b := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.single p p (a * b) i j =
      (Matrix.single p p a * Matrix.single p p b : Matrix I I B) i j
    rw [Matrix.single_mul_single_same]
  map_star' a := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.single p p (star a) i j = star (Matrix.single p p a j i)
    simp only [Matrix.single_apply]
    by_cases h : p = i ∧ p = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), star_zero]

variable (π : D →⋆ₙₐ[ℂ] CStarMatrix I I B) (v : I → B)

def compressionValue (d : D) : B := ∑ i, ∑ j, star (v i) * π d i j * v j

omit [PartialOrder D] [StarOrderedRing D] in
theorem compressionValue_norm_le (d : D) :
    ‖compressionValue π v d‖ ≤ ‖∑ i, star (v i) * v i‖ * ‖d‖ := by
  rcases isEmpty_or_nonempty I with _ | ⟨⟨p⟩⟩
  · simp [compressionValue]
  let W : CStarMatrix I I B := CStarMatrix.ofMatrix fun i r => if r = p then v i else 0
  have he : (star W * π d * W) p p = compressionValue π v d := by
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    change (∑ i, ∑ j, star (if p = p then v i else 0) * π d i j *
      (if p = p then v j else 0)) = _
    simp [compressionValue]
  have hW : star W * W = singleHom p (∑ i, star (v i) * v i) := by
    apply CStarMatrix.ext
    intro a b
    change (∑ r, star (if a = p then v r else 0) * (if b = p then v r else 0)) =
      Matrix.single p p (∑ i, star (v i) * v i) a b
    by_cases ha : a = p <;> by_cases hb : b = p
    · subst a b
      simp
    · simp [hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]
    · simp [ha, hb, Ne.symm ha]
  have hWn : ‖W‖ * ‖W‖ ≤ ‖∑ i, star (v i) * v i‖ := by
    rw [← CStarRing.norm_star_mul_self, hW]
    exact NonUnitalStarAlgHom.norm_apply_le _ _
  rw [← he]
  calc
    ‖(star W * π d * W) p p‖ ≤ ‖star W * π d * W‖ := CStarMatrix.norm_entry_le_norm
    _ ≤ ‖star W‖ * ‖π d‖ * ‖W‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖W‖ * ‖W‖ * ‖π d‖ := by rw [norm_star]; ring
    _ ≤ _ := mul_le_mul hWn (NonUnitalStarAlgHom.norm_apply_le π d) (norm_nonneg _) (norm_nonneg _)

def compression : D →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := compressionValue π v
      map_add' := fun a b => by
        simp only [compressionValue, map_add, CStarMatrix.add_apply, mul_add, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [compressionValue, map_smul, CStarMatrix.smul_apply, mul_smul_comm,
          smul_mul_assoc, Finset.smul_sum, RingHom.id_apply] }
    ‖∑ i, star (v i) * v i‖ (compressionValue_norm_le π v)

omit [PartialOrder D] [StarOrderedRing D] in
theorem compression_apply (d : D) : compression π v d = ∑ i, ∑ j, star (v i) * π d i j * v j := rfl

omit [PartialOrder D] [StarOrderedRing D] in
theorem compression_norm_le (d : D) : ‖compression π v d‖ ≤ ‖∑ i, star (v i) * v i‖ * ‖d‖ :=
  compressionValue_norm_le π v d

theorem compression_completelyPositive : CompletelyPositive (compression π v) := by
  intro n x hx
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  let z (k : Fin n × I) (a : Fin n) : B := ∑ i, π (y k.1 a) k.2 i * v i
  have he : (CStarMatrix.ofMatrix fun a b => compression π v ((star y * y) a b)) =
      CStarMatrix.ofMatrix fun a b => ∑ k, star (z k a) * z k b := by
    congr 1
    funext a b
    have hab : (star y * y) a b = ∑ c, star (y c a) * y c b := by
      rw [CStarMatrix.mul_apply]
      rfl
    rw [hab, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hπ (i j : I) : π (star (y c a) * y c b) i j =
        ∑ l, star (π (y c a) l i) * π (y c b) l j := by
      rw [map_mul, map_star, CStarMatrix.mul_apply]
      rfl
    simp only [compression_apply, hπ, z, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    symm
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [he]
  exact matrix_gram_nonneg z

end Compression

section Operations

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [PartialOrder A] [StarOrderedRing A] [PartialOrder B]
  [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C]

theorem completelyPositive_comp {φ : B →L[ℂ] C} {ψ : A →L[ℂ] B} (hφ : CompletelyPositive φ)
    (hψ : CompletelyPositive ψ) : CompletelyPositive (φ.comp ψ) :=
  fun n x hx => hφ n _ (hψ n x hx)

theorem completelyPositive_add {φ ψ : A →L[ℂ] B} (hφ : CompletelyPositive φ)
    (hψ : CompletelyPositive ψ) : CompletelyPositive (φ + ψ) := by
  intro n x hx
  exact add_nonneg (hφ n x hx) (hψ n x hx)

theorem completelyPositive_of_starHom (f : A →⋆ₙₐ[ℂ] B) (φ : A →L[ℂ] B) (h : ∀ a, φ a = f a) :
    CompletelyPositive φ := by
  intro n x hx
  have he : (CStarMatrix.ofMatrix fun i j => φ (x i j)) = CStarMatrix.mapₙₐ f x := by
    apply CStarMatrix.ext
    intro i j
    exact h _
  rw [he]
  exact map_nonneg _ hx

theorem completelyPositive_of_tendsto {φ : A →L[ℂ] B} {f : ℕ → A →L[ℂ] B}
    (hf : ∀ n, CompletelyPositive (f n)) (h : ∀ a, Tendsto (fun n => f n a) atTop (𝓝 (φ a))) :
    CompletelyPositive φ := by
  intro m x hx
  have ht : Tendsto (fun n => (CStarMatrix.ofMatrix fun i j => f n (x i j) :
      CStarMatrix (Fin m) (Fin m) B)) atTop (𝓝 (CStarMatrix.ofMatrix fun i j => φ (x i j))) := by
    have hc : Continuous (CStarMatrix.ofMatrix : Matrix (Fin m) (Fin m) B → _) :=
      CStarMatrix.uniformEmbedding_ofMatrix.uniformContinuous.continuous
    exact (hc.tendsto _).comp (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h _)
  exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto ht (Eventually.of_forall fun n => hf n m x hx)

end Operations

section Matrix

variable {B C : Type*} [CStarAlgebra B] [CStarAlgebra C] [PartialOrder B] [StarOrderedRing B]
  [PartialOrder C] [StarOrderedRing C]

def blockHom (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin n × Fin n) (Fin n × Fin n) B where
  toFun x := CStarMatrix.ofMatrix fun p r => if p.1 = r.1 then algebraMap ℂ B (x p.2 r.2) else 0
  map_zero' := by
    apply CStarMatrix.ext
    intro p r
    change (if p.1 = r.1 then algebraMap ℂ B 0 else 0) = 0
    simp
  map_add' x y := by
    apply CStarMatrix.ext
    intro p r
    change (if p.1 = r.1 then algebraMap ℂ B (x p.2 r.2 + y p.2 r.2) else 0) =
      (if p.1 = r.1 then algebraMap ℂ B (x p.2 r.2) else 0) +
      (if p.1 = r.1 then algebraMap ℂ B (y p.2 r.2) else 0)
    split_ifs <;> simp
  map_smul' c x := by
    apply CStarMatrix.ext
    intro p r
    change (if p.1 = r.1 then algebraMap ℂ B (c * x p.2 r.2) else 0) =
      c • (if p.1 = r.1 then algebraMap ℂ B (x p.2 r.2) else 0)
    split_ifs <;> simp [Algebra.smul_def]
  map_mul' x y := by
    apply CStarMatrix.ext
    intro p r
    rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
    · change (if p.1 = r.1 then algebraMap ℂ B ((x * y) p.2 r.2) else 0) =
        ∑ l, (if p.1 = p.1 then algebraMap ℂ B (x p.2 l) else 0) *
          (if p.1 = r.1 then algebraMap ℂ B (y l r.2) else 0)
      rw [CStarMatrix.mul_apply]
      simp only [ite_true]
      split_ifs <;> simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      change (if p.1 = k then algebraMap ℂ B (x p.2 l) else 0) * _ = 0
      rw [ite_eq_right (Ne.symm hk), zero_mul]
    · simp
  map_star' x := by
    apply CStarMatrix.ext
    intro p r
    change (if p.1 = r.1 then algebraMap ℂ B (star (x r.2 p.2)) else 0) =
      star (if r.1 = p.1 then algebraMap ℂ B (x r.2 p.2) else 0)
    by_cases h : p.1 = r.1
    · rw [ite_eq_left h, ite_eq_left h.symm, algebraMap_star_comm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

omit [PartialOrder B] [StarOrderedRing B] in
theorem norm_one_le_one' : ‖(1 : B)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial B with _ | _
  · rw [Subsingleton.elim (1 : B) 0, norm_zero]
    exact zero_le_one
  · exact le_of_eq CStarRing.norm_one

theorem exists_matrix_lift (q : B →⋆ₐ[ℂ] C) (hq : Function.Surjective q) (n : ℕ)
    (β : CStarMatrix (Fin n) (Fin n) ℂ →L[ℂ] C) (hβ : CompletelyPositive β) (hn : ‖β‖ ≤ 1) :
    ∃ γ : CStarMatrix (Fin n) (Fin n) ℂ →L[ℂ] B, CompletelyPositive γ ∧ ‖γ‖ ≤ 1 ∧
      ∀ x, q (γ x) = β x := by
  let e (i j : Fin n) : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix (Matrix.single i j 1)
  have hsum (x : CStarMatrix (Fin n) (Fin n) ℂ) : x = ∑ i, ∑ j, x i j • e i j := by
    refine (Matrix.matrix_eq_sum_single (CStarMatrix.ofMatrix.symm x)).trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change Matrix.single i j (x i j) = x i j • Matrix.single i j (1 : ℂ)
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hsqrt : ∃ S : CStarMatrix (Fin n) (Fin n) C, ∀ i j, (star S * S) i j = β (e i j) := by
    rcases isEmpty_or_nonempty (Fin n) with _ | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => isEmptyElim i⟩
    have hE : (0 : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin n) (Fin n) ℂ)) ≤
        CStarMatrix.ofMatrix fun i j => e i j := by
      have h := matrix_gram_nonneg (B := CStarMatrix (Fin n) (Fin n) ℂ) (κ := Unit)
        (fun _ j => e i₀ j)
      have he : (CStarMatrix.ofMatrix fun a b => ∑ _k : Unit, star (e i₀ a) * e i₀ b) =
          CStarMatrix.ofMatrix fun i j => e i j := by
        congr 1
        funext a b
        rw [Fintype.sum_unique]
        apply CStarMatrix.ext
        intro r s
        rw [CStarMatrix.mul_apply, Finset.sum_eq_single i₀]
        · change star (Matrix.single i₀ a (1 : ℂ) i₀ r) * Matrix.single i₀ b (1 : ℂ) i₀ s =
            Matrix.single a b (1 : ℂ) r s
          by_cases hr : a = r <;> by_cases hs : b = s <;> simp [hr, hs]
        · intro t _ ht
          change star (Matrix.single i₀ a (1 : ℂ) t r) * Matrix.single i₀ b (1 : ℂ) t s = 0
          simp [Ne.symm ht]
        · simp
      exact he ▸ h
    obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hβ n _ hE)
    exact ⟨S, fun i j => (congrArg (fun M : CStarMatrix (Fin n) (Fin n) C => M i j) hS).symm⟩
  obtain ⟨S, hS⟩ := hsqrt
  choose R hR using fun k i => hq (S k i)
  set h : B := ∑ i, ∑ k, star (R k i) * R k i with hh
  have h0 : 0 ≤ h := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => star_mul_self_nonneg _
  let g : ℝ → ℝ := fun t => (Real.sqrt (max t 1))⁻¹
  have hg : Continuous g := by
    refine (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).inv₀ fun t => ?_
    exact (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).ne'
  set f : B := cfc g h with hf
  have hfs : star f = f := (cfc_predicate g h).star_eq
  let v (p : Fin n × Fin n) : B := R p.1 p.2 * f
  let γ := compression (blockHom (B := B) n) v
  have hv : ∑ p, star (v p) * v p = f * h * f := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [v, star_mul, hfs, hh, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hfhf : ‖f * h * f‖ ≤ 1 := by
    have hsa : IsSelfAdjoint h := IsSelfAdjoint.of_nonneg h0
    have he : f * h * f = cfc (fun t => g t * t * g t) h := by
      rw [cfc_mul (fun t => g t * t) g h (hg.mul continuous_id).continuousOn hg.continuousOn,
        cfc_mul g (fun t => t) h hg.continuousOn continuousOn_id, cfc_id' ℝ h]
    rw [he]
    refine norm_cfc_le zero_le_one fun t ht => ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg h0 ht
    have hm : 0 < max t 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hid : g t * t * g t = t / max t 1 := by
      have hss := Real.mul_self_sqrt hm.le
      simp only [g]
      rw [mul_right_comm, ← mul_inv, hss, inv_mul_eq_div]
    rw [hid, Real.norm_of_nonneg (div_nonneg ht0 hm.le)]
    exact (div_le_one hm).mpr (le_max_left _ _)
  refine ⟨γ, compression_completelyPositive _ _, ?_, fun x => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    exact (compression_norm_le _ _ x).trans
      (mul_le_mul_of_nonneg_right (hv ▸ hfhf) (norm_nonneg x))
  have hqN (i j : Fin n) : q (∑ k, star (R k i) * R k j) = β (e i j) := by
    rw [← hS, CStarMatrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_star, hR, hR]
    rfl
  have hqh : q h = β 1 := by
    have h1 : (1 : CStarMatrix (Fin n) (Fin n) ℂ) = ∑ i, e i i := by
      refine (hsum 1).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · rw [CStarMatrix.one_apply_eq, one_smul]
      · intro j _ hj
        rw [CStarMatrix.one_apply_ne (Ne.symm hj), zero_smul]
      · simp
    rw [hh, map_sum, h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => hqN i i
  have hb0 : 0 ≤ β 1 := map_nonneg hβ.toMap zero_le_one
  have hb1 : ‖β 1‖ ≤ 1 :=
    (β.le_opNorm 1).trans ((mul_le_mul hn norm_one_le_one' (norm_nonneg _) zero_le_one).trans
      (one_mul 1).le)
  have hqf : q f = 1 := by
    have hsa : IsSelfAdjoint h := IsSelfAdjoint.of_nonneg h0
    have hqc : Continuous q := map_continuous q
    rw [hf, StarAlgHom.map_cfc (S := ℂ) q g h hg.continuousOn hqc hsa (hsa.map q), hqh]
    have he : (spectrum ℝ (β 1)).EqOn g 1 := by
      intro t ht
      have htn : t ≤ 1 :=
        (Real.le_norm_self t).trans ((spectrum.norm_le_norm_mul_of_mem ht).trans
          ((mul_le_mul hb1 norm_one_le_one' (norm_nonneg _) zero_le_one).trans (one_mul 1).le))
      simp [g, max_eq_right htn]
    rw [cfc_congr he, cfc_one ℝ (β 1) (IsSelfAdjoint.of_nonneg hb0)]
  have hγ : γ x = ∑ i, ∑ j, x i j • (f * (∑ k, star (R k i) * R k j) * f) := by
    have hb (k i l j : Fin n) : blockHom (B := B) n x (k, i) (l, j) =
        if k = l then algebraMap ℂ B (x i j) else 0 := rfl
    simp only [γ, compression_apply, Fintype.sum_prod_type, hb, mul_ite, ite_mul, mul_zero,
      zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [v, star_mul, hfs, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, mul_assoc]
  conv_rhs => rw [hsum x]
  rw [hγ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, map_mul, map_mul, hqf, hqN, one_mul, mul_one]

omit [PartialOrder C] [StarOrderedRing C] in
theorem exists_quasicentral_step (q : B →⋆ₐ[ℂ] C) (X Y Z : Finset B) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : B, q e = 0 ∧ 0 ≤ e ∧ e ≤ 1 ∧
      (∀ x ∈ X, ‖CFC.sqrt e * x - x * CFC.sqrt e‖ < ε) ∧
      (∀ y ∈ Y, ‖CFC.sqrt (1 - e) * y - y * CFC.sqrt (1 - e)‖ < ε) ∧
      (∀ z ∈ Z, ‖z * (1 - e)‖ ≤ ‖q z‖ + ε) := by
  classical
  have hqc : Continuous q := map_continuous q
  let J : ClosedStarIdeal B :=
    { ideal := TwoSidedIdeal.ker q
      star_mem := fun {u} hu => by
        rw [TwoSidedIdeal.mem_ker] at hu ⊢
        rw [map_star, hu, star_zero]
      isClosed := by
        have he : (TwoSidedIdeal.ker q : Set B) = q ⁻¹' {0} := by
          ext u
          exact TwoSidedIdeal.mem_ker q
        rw [he]
        exact isClosed_singleton.preimage hqc }
  have hv (z : B) : ∃ v : B, q v = q z ∧ ‖v‖ ≤ ‖q z‖ + ε / 2 :=
    nonUnitalStarHom_exists_lift_norm_le q.toNonUnitalStarAlgHom z
      (add_pos_of_nonneg_of_pos (norm_nonneg _) (half_pos hε))
      (le_add_of_nonneg_right (half_pos hε).le)
  choose v hv hvn using hv
  choose δ hδ hsX using fun x : B => Bost.Analytic.exists_small_sqrt_commutator x hε
  let δ₀ : ℝ := (insert ε ((X ∪ Y).image δ)).min' (Finset.insert_nonempty _ _)
  have hδ₀ : 0 < δ₀ := by
    refine (Finset.lt_min'_iff _ _).mpr fun t ht => ?_
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hε
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
      exact hδ x
  have hle (x : B) (hx : x ∈ X ∪ Y) : δ₀ ≤ δ x :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  obtain ⟨e, heJ, he0, he1, heW, heF⟩ := OAI.Quasicentral.exists_quasicentral_contraction J (X ∪ Y)
    (Z.image fun z => star (z - v z)) (by
      intro w hw
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
      refine J.star_mem ((TwoSidedIdeal.mem_ker q).mpr ?_)
      rw [map_sub, hv, sub_self]) (lt_min hδ₀ (half_pos hε))
  have heq : q e = 0 := (TwoSidedIdeal.mem_ker q).mp heJ
  refine ⟨e, heq, he0, he1, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_⟩
  · have hx' : x ∈ X ∪ Y := Finset.mem_union_left _ hx
    refine hsX x e he0 he1 ((norm_sub_rev _ _).trans_lt ?_)
    exact (heF x hx').trans_le ((min_le_left _ _).trans (hle x hx'))
  · have hy' : y ∈ X ∪ Y := Finset.mem_union_right _ hy
    refine hsX y (1 - e) (sub_nonneg.mpr he1) (sub_le_self 1 he0) ?_
    have he : (1 - e) * y - y * (1 - e) = y * e - e * y := by noncomm_ring
    rw [he]
    exact (heF y hy').trans_le ((min_le_left _ _).trans (hle y hy'))
  · have hn1 : ‖1 - e‖ ≤ 1 := by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr he1)).mpr ?_
      exact sub_le_self 1 he0
    have hw : ‖(z - v z) * (1 - e)‖ ≤ ε / 2 := by
      have h := heW _ (Finset.mem_image_of_mem (fun z => star (z - v z)) hz)
      have hs : star ((z - v z) * (1 - e)) = star (z - v z) - e * star (z - v z) := by
        rw [star_mul, star_sub 1 e, star_one, (IsSelfAdjoint.of_nonneg he0).star_eq, sub_mul,
          one_mul]
      rw [← norm_star, hs]
      exact h.trans (min_le_right _ _)
    have hd : z * (1 - e) = v z * (1 - e) + (z - v z) * (1 - e) := by
      rw [← add_mul, add_sub_cancel]
    have hvz : ‖v z * (1 - e)‖ ≤ ‖q z‖ + ε / 2 :=
      (norm_mul_le _ _).trans
        ((mul_le_mul (hvn z) hn1 (norm_nonneg _)
          (add_nonneg (norm_nonneg _) (half_pos hε).le)).trans (mul_one _).le)
    rw [hd]
    exact (norm_add_le _ _).trans ((add_le_add hvz hw).trans (by linarith))

end Matrix

section Closed

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [CStarAlgebra C] [PartialOrder B] [StarOrderedRing B]
  [PartialOrder C] [StarOrderedRing C]

def IsLift (q : B →⋆ₐ[ℂ] C) (φ : A →L[ℂ] C) (ψ : A →L[ℂ] B) : Prop :=
  CompletelyPositive ψ ∧ ‖ψ‖ ≤ 1 ∧ ∀ a, q (ψ a) = φ a

theorem exists_glued_lift (q : B →⋆ₐ[ℂ] C) (φ φ' : A →L[ℂ] C) (ψ ψ' : A →L[ℂ] B)
    (hψ : IsLift q φ ψ) (hψ' : IsLift q φ' ψ') (F : Finset A) {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ a ∈ F, ‖φ' a - φ a‖ ≤ ε) :
    ∃ χ : A →L[ℂ] B, IsLift q φ' χ ∧ ∀ a ∈ F, ‖χ a - ψ a‖ ≤ 4 * ε := by
  classical
  obtain ⟨e, heq, he0, he1, hX, hY, hZ⟩ := exists_quasicentral_step q (F.image ψ) (F.image ψ')
    (F.image fun a => ψ' a - ψ a) hε
  set s : B := CFC.sqrt e with hs
  set t : B := CFC.sqrt (1 - e) with ht
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg _
  have ht0 : 0 ≤ t := CFC.sqrt_nonneg _
  have hss : s * s = e := CFC.sqrt_mul_sqrt_self e he0
  have htt : t * t = 1 - e := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr he1)
  have hsa : star s = s := (IsSelfAdjoint.of_nonneg hs0).star_eq
  have hta : star t = t := (IsSelfAdjoint.of_nonneg ht0).star_eq
  have hsn : ‖s‖ ≤ 1 := by
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ hs0).mpr ?_
    simpa only [hs, CFC.sqrt_one] using CFC.sqrt_le_sqrt e 1 he1
  have htn : ‖t‖ ≤ 1 := by
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ ht0).mpr ?_
    simpa only [ht, CFC.sqrt_one] using CFC.sqrt_le_sqrt (1 - e) 1 (sub_le_self 1 he0)
  let one (w : B) : B →L[ℂ] B :=
    compression (singleHom (B := B) (I := Unit) ()) (fun _ => w)
  have hone (w b : B) : one w b = star w * b * w := by
    simp only [one, compression_apply, Fintype.sum_unique]
    exact congrArg (fun m => star w * m * w) (Matrix.single_apply_same _ _ b)
  let χ : A →L[ℂ] B := (one s).comp ψ + (one t).comp ψ'
  have hχ (a : A) : χ a = s * ψ a * s + t * ψ' a * t := by
    change one s (ψ a) + one t (ψ' a) = _
    rw [hone, hone, hsa, hta]
  have hcp : CompletelyPositive χ :=
    completelyPositive_add (completelyPositive_comp (compression_completelyPositive _ _) hψ.1)
      (completelyPositive_comp (compression_completelyPositive _ _) hψ'.1)
  have hn : ‖χ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    let π : B × B →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) B :=
      { toFun := fun p => singleHom (0 : Fin 2) p.1 + singleHom (1 : Fin 2) p.2
        map_zero' := by simp
        map_add' := fun p r => by
          simp only [Prod.fst_add, Prod.snd_add, map_add]
          abel
        map_smul' := fun c p => by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, MonoidHom.id_apply]
        map_mul' := fun p r => by
          have h01 (x y : B) : singleHom (0 : Fin 2) x * singleHom (1 : Fin 2) y = 0 := by
            apply CStarMatrix.ext
            intro i j
            rw [CStarMatrix.mul_apply]
            refine Finset.sum_eq_zero fun l _ => ?_
            change Matrix.single (0 : Fin 2) 0 x i l * Matrix.single (1 : Fin 2) 1 y l j = 0
            by_cases h : (0 : Fin 2) = l
            · subst h
              simp [Matrix.single_apply]
            · simp [Matrix.single_apply, h]
          have h10 (x y : B) : singleHom (1 : Fin 2) x * singleHom (0 : Fin 2) y = 0 := by
            apply CStarMatrix.ext
            intro i j
            rw [CStarMatrix.mul_apply]
            refine Finset.sum_eq_zero fun l _ => ?_
            change Matrix.single (1 : Fin 2) 1 x i l * Matrix.single (0 : Fin 2) 0 y l j = 0
            by_cases h : (1 : Fin 2) = l
            · subst h
              simp [Matrix.single_apply]
            · simp [Matrix.single_apply, h]
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul, add_mul, mul_add, h01, h10, add_zero,
            zero_add]
        map_star' := fun p => by
          simp only [Prod.fst_star, Prod.snd_star, map_star, star_add] }
    let w : Fin 2 → B := ![s, t]
    have hw : ∑ i, star (w i) * w i = 1 := by
      rw [Fin.sum_univ_two]
      change star s * s + star t * t = 1
      rw [hsa, hta, hss, htt, add_sub_cancel]
    have hπ (p : B × B) (i j : Fin 2) : π p i j =
        Matrix.single (0 : Fin 2) 0 p.1 i j + Matrix.single (1 : Fin 2) 1 p.2 i j := rfl
    have he : χ a = compression π w (ψ a, ψ' a) := by
      rw [hχ, compression_apply]
      simp [Fin.sum_univ_two, hπ, w, hsa, hta, Matrix.single_apply]
    have hψn (f : A →L[ℂ] B) (hf : ‖f‖ ≤ 1) : ‖f a‖ ≤ ‖a‖ :=
      (f.le_opNorm a).trans ((mul_le_mul_of_nonneg_right hf (norm_nonneg a)).trans (one_mul _).le)
    rw [he, one_mul]
    refine (compression_norm_le π w _).trans ?_
    rw [hw]
    refine (mul_le_mul norm_one_le_one' (le_refl _) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact (Prod.norm_def _).trans_le (max_le (hψn ψ hψ.2.1) (hψn ψ' hψ'.2.1))
  have hqs : q s = 0 := by
    have h : star (q s) * q s = 0 := by
      rw [← map_star, ← map_mul, hsa, hss, heq]
    exact star_mul_self_eq_zero.mp h
  have hqt : q t = 1 := by
    have h1 : IsSelfAdjoint (q t) := (IsSelfAdjoint.of_nonneg ht0).map q
    have h2 : q t * q t = 1 := by rw [← map_mul, htt, map_sub, map_one, heq, sub_zero]
    have h3 : 0 ≤ q t := by
      obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ht0
      rw [hr, map_mul, map_star]
      exact star_mul_self_nonneg _
    calc q t = CFC.sqrt (q t * q t) := (CFC.sqrt_mul_self (q t) h3).symm
      _ = 1 := by rw [h2, CFC.sqrt_one]
  refine ⟨χ, ⟨hcp, hn, fun a => ?_⟩, fun a ha => ?_⟩
  · rw [hχ, map_add, map_mul, map_mul, map_mul, map_mul, hqs, hqt, hψ'.2.2]
    simp
  have hx := hX (ψ a) (Finset.mem_image_of_mem _ ha)
  have hy := hY (ψ' a) (Finset.mem_image_of_mem _ ha)
  have hz := hZ (ψ' a - ψ a) (Finset.mem_image_of_mem (fun a => ψ' a - ψ a) ha)
  have hd : χ a - ψ a = (s * ψ a - ψ a * s) * s + (t * ψ' a - ψ' a * t) * t +
      (ψ' a - ψ a) * (1 - e) := by
    have h1 : ψ a * s * s = ψ a * e := by rw [mul_assoc, hss]
    have h2 : ψ' a * t * t = ψ' a * (1 - e) := by rw [mul_assoc, htt]
    rw [hχ, sub_mul, sub_mul, h1, h2]
    noncomm_ring
  have hb (c w : B) (hw : ‖w‖ ≤ 1) (hc : ‖c‖ < ε) : ‖c * w‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_mul hc.le hw (norm_nonneg _) hε.le).trans (mul_one ε).le)
  have hz' : ‖(ψ' a - ψ a) * (1 - e)‖ ≤ 2 * ε := by
    refine hz.trans ?_
    rw [map_sub, hψ'.2.2, hψ.2.2, two_mul]
    exact add_le_add (hF a ha) le_rfl
  rw [hd]
  refine norm_add₃_le.trans ?_
  linarith [hb _ s hsn hx, hb _ t htn hy]

theorem exists_lift_of_tendsto [SeparableSpace A] (q : B →⋆ₐ[ℂ] C) (φ : A →L[ℂ] C)
    (f : ℕ → A →L[ℂ] C) (hf : ∀ n, ∃ ψ, IsLift q (f n) ψ)
    (ht : ∀ a, Tendsto (fun n => f n a) atTop (𝓝 (φ a))) : ∃ ψ, IsLift q φ ψ := by
  classical
  let d : ℕ → A := denseSeq A
  have hsub (k N : ℕ) : ∃ n, N ≤ n ∧ ∀ i ≤ k, ‖f n (d i) - φ (d i)‖ ≤ (1 / 2 : ℝ) ^ k / 2 := by
    have h : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k + 1),
        ‖f n (d i) - φ (d i)‖ ≤ (1 / 2 : ℝ) ^ k / 2 := by
      rw [eventually_all_finset]
      intro i _
      have h := Metric.tendsto_nhds.mp (ht (d i)) ((1 / 2 : ℝ) ^ k / 2) (by positivity)
      filter_upwards [h] with n hn
      rw [← dist_eq_norm]
      exact hn.le
    obtain ⟨n, hn, hN⟩ := (h.and (eventually_ge_atTop N)).exists
    exact ⟨n, hN, fun i hi => hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  choose m _ hm using hsub
  let g (k : ℕ) : A →L[ℂ] C := f (m k 0)
  have hg (k i : ℕ) (hi : i ≤ k) : ‖g k (d i) - φ (d i)‖ ≤ (1 / 2 : ℝ) ^ k / 2 := hm k 0 i hi
  have hgg (k : ℕ) (i : ℕ) (hi : i ≤ k) : ‖g (k + 1) (d i) - g k (d i)‖ ≤ (1 / 2 : ℝ) ^ k := by
    have h1 := hg (k + 1) i (hi.trans (Nat.le_succ k))
    have h2 := hg k i hi
    have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (g (k + 1) (d i)) (φ (d i)) (g k (d i))
    rw [norm_sub_rev (φ (d i))] at h4
    linarith
  have hstep (k : ℕ) (ψ : {ψ // IsLift q (g k) ψ}) : ∃ χ : {χ // IsLift q (g (k + 1)) χ},
      ∀ i ≤ k, ‖χ.1 (d i) - ψ.1 (d i)‖ ≤ 4 * (1 / 2 : ℝ) ^ k := by
    obtain ⟨ψ', hψ'⟩ := hf (m (k + 1) 0)
    obtain ⟨χ, hχ, h⟩ := exists_glued_lift q (g k) (g (k + 1)) ψ.1 ψ' ψ.2 hψ'
      ((Finset.range (k + 1)).image d) (ε := (1 / 2 : ℝ) ^ k) (by positivity) (by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact hgg k i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    exact ⟨⟨χ, hχ⟩, fun i hi => h _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩
  choose next hnext using hstep
  obtain ⟨ψ₀, hψ₀⟩ := hf (m 0 0)
  let Ψ (k : ℕ) : {ψ // IsLift q (g k) ψ} := Nat.rec ⟨ψ₀, hψ₀⟩ next k
  have hΨ (k i : ℕ) (hi : i ≤ k) : ‖(Ψ (k + 1)).1 (d i) - (Ψ k).1 (d i)‖ ≤
      4 * (1 / 2 : ℝ) ^ k := hnext k (Ψ k) i hi
  have hbound (k : ℕ) (a : A) : ‖(Ψ k).1 a‖ ≤ ‖a‖ :=
    ((Ψ k).1.le_opNorm a).trans
      ((mul_le_mul_of_nonneg_right (Ψ k).2.2.1 (norm_nonneg a)).trans (one_mul _).le)
  have hcd (i : ℕ) : CauchySeq fun k => (Ψ k).1 (d i) := by
    rw [← cauchySeq_shift i]
    refine cauchySeq_of_le_geometric (1 / 2) (4 * (1 / 2 : ℝ) ^ i) (by norm_num) fun k => ?_
    rw [dist_comm, dist_eq_norm, Nat.add_right_comm]
    refine (hΨ (k + i) i (Nat.le_add_left i k)).trans_eq ?_
    rw [pow_add]
    ring
  have hca (a : A) : CauchySeq fun k => (Ψ k).1 a := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨b, ⟨i, rfl⟩, hab⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq A a)
      (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcd i) (ε / 3) (by positivity)
    have hclose (k : ℕ) : dist ((Ψ k).1 a) ((Ψ k).1 (d i)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      exact (hbound k _).trans_lt ((dist_eq_norm a (d i)) ▸ hab)
    refine ⟨N, fun k hk l hl => ?_⟩
    have h := dist_triangle4 ((Ψ k).1 a) ((Ψ k).1 (d i)) ((Ψ l).1 (d i)) ((Ψ l).1 a)
    rw [dist_comm ((Ψ l).1 (d i))] at h
    linarith [hclose k, hclose l, hN k hk l hl]
  choose L hL using fun a => cauchySeq_tendsto_of_complete (hca a)
  let ψl : A →ₗ[ℂ] B := linearMapOfTendsto L (fun k => ((Ψ k).1 : A →ₗ[ℂ] B))
    (tendsto_pi_nhds.mpr hL)
  have hLn (a : A) : ‖L a‖ ≤ 1 * ‖a‖ := by
    rw [one_mul]
    exact le_of_tendsto (hL a).norm (Eventually.of_forall fun k => hbound k a)
  let ψ : A →L[ℂ] B := ψl.mkContinuous 1 hLn
  have hψ (a : A) : Tendsto (fun k => (Ψ k).1 a) atTop (𝓝 (ψ a)) := hL a
  refine ⟨ψ, completelyPositive_of_tendsto (fun k => (Ψ k).2.1) hψ,
    ψl.mkContinuous_norm_le zero_le_one hLn, fun a => ?_⟩
  have hqc : Continuous q := map_continuous q
  have h1 : Tendsto (fun k => g k a) atTop (𝓝 (q (ψ a))) := by
    have h := (hqc.tendsto (ψ a)).comp (hψ a)
    exact h.congr fun k => (Ψ k).2.2.2 a
  have h2 : Tendsto (fun k => g k a) atTop (𝓝 (φ a)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨b, ⟨i, rfl⟩, hab⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq A a)
      (ε / (2 * (‖φ‖ + 2))) (by positivity)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max N i, fun k hk => ?_⟩
    have hgn (x : A) : ‖g k x‖ ≤ ‖x‖ := by
      obtain ⟨χ, hχ⟩ := (⟨(Ψ k).1, (Ψ k).2⟩ : ∃ χ, IsLift q (g k) χ)
      rw [← hχ.2.2]
      refine (NonUnitalStarAlgHom.norm_apply_le q _).trans ?_
      exact (χ.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right hχ.2.1 (norm_nonneg x)).trans (one_mul _).le)
    have hab' : ‖a - d i‖ < ε / (2 * (‖φ‖ + 2)) := (dist_eq_norm a (d i)) ▸ hab
    have hsmall : (1 / 2 : ℝ) ^ k / 2 ≤ (1 / 2) ^ N / 2 := by
      gcongr ?_ / 2
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_left _ _).trans hk)
    have h3 := (hg k i ((le_max_right _ _).trans hk)).trans hsmall
    have h4 : ‖g k a - φ a‖ ≤ (‖φ‖ + 1) * ‖a - d i‖ + ‖g k (d i) - φ (d i)‖ := by
      have he : g k a - φ a = g k (a - d i) + (g k (d i) - φ (d i)) - φ (a - d i) := by
        rw [map_sub, map_sub]
        abel
      rw [he]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      linarith [hgn (a - d i), φ.le_opNorm (a - d i)]
    have h5 : (‖φ‖ + 1) * ‖a - d i‖ ≤ ε / 2 := by
      refine (mul_le_mul (by linarith : ‖φ‖ + 1 ≤ ‖φ‖ + 2) hab'.le (norm_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
    rw [dist_eq_norm]
    linarith
  exact tendsto_nhds_unique h1 h2

theorem exists_unital_completelyPositive_lift [SeparableSpace A] (hA : Nuclear A)
    (q : B →⋆ₐ[ℂ] C) (hq : Function.Surjective q) (φ : A →L[ℂ] C) (hφ : CompletelyPositive φ)
    (hn : ‖φ‖ ≤ 1) : ∃ ψ, IsLift q φ ψ := by
  classical
  let d : ℕ → A := denseSeq A
  have h (k : ℕ) := hA ((Finset.range (k + 1)).image d) ((1 / 2 : ℝ) ^ k) (by positivity)
  choose m _ α β hα hβ hαn hβn happ using h
  have hφβ (k : ℕ) : ‖φ.comp (β k)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have h1 : ‖β k x‖ ≤ ‖x‖ := ((β k).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (hβn k) (norm_nonneg x)).trans (one_mul _).le)
    exact (φ.le_opNorm _).trans
      ((mul_le_mul hn h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le)
  choose γ hγ hγn hγq using fun k => exists_matrix_lift q hq (m k) (φ.comp (β k))
    (completelyPositive_comp hφ (hβ k)) (hφβ k)
  refine exists_lift_of_tendsto q φ (fun k => (φ.comp (β k)).comp (α k))
    (fun k => ⟨(γ k).comp (α k), completelyPositive_comp (hγ k) (hα k), ?_, fun a => hγq k _⟩)
    fun a => ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have h1 : ‖α k x‖ ≤ ‖x‖ := ((α k).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (hαn k) (norm_nonneg x)).trans (one_mul _).le)
    exact ((γ k).le_opNorm _).trans
      ((mul_le_mul (hγn k) h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨b, ⟨i, rfl⟩, hab⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq A a)
    (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max N i, fun k hk => ?_⟩
  have hβα (x : A) : ‖β k (α k x)‖ ≤ ‖x‖ := by
    have h1 : ‖α k x‖ ≤ ‖x‖ := ((α k).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (hαn k) (norm_nonneg x)).trans (one_mul _).le)
    exact ((β k).le_opNorm _).trans
      ((mul_le_mul (hβn k) h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le)
  have hi : ‖β k (α k (d i)) - d i‖ < (1 / 2 : ℝ) ^ k :=
    happ k _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((le_max_right _ _).trans hk))))
  have hsmall : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_left _ _).trans hk)
  have hab' : ‖a - d i‖ < ε / 4 := (dist_eq_norm a (d i)) ▸ hab
  have hda : ‖β k (α k a) - a‖ < ε := by
    have he : β k (α k a) - a =
        β k (α k (a - d i)) + (β k (α k (d i)) - d i) - (a - d i) := by
      rw [map_sub, map_sub]
      abel
    have h1 := norm_sub_le (β k (α k (a - d i)) + (β k (α k (d i)) - d i)) (a - d i)
    have h2 := norm_add_le (β k (α k (a - d i))) (β k (α k (d i)) - d i)
    rw [he]
    linarith [hβα (a - d i)]
  rw [dist_eq_norm]
  change ‖φ (β k (α k a)) - φ a‖ < ε
  rw [← map_sub]
  exact ((φ.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (one_mul _).le)).trans_lt hda

end Closed

section NonUnital

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [PartialOrder B] [StarOrderedRing B]
  [PartialOrder C] [StarOrderedRing C]

theorem nonneg_of_map_nonneg {D E : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    (f : D →⋆ₙₐ[ℂ] E) (hf : Function.Injective f) {x : D} (hx : 0 ≤ f x) : 0 ≤ x := by
  have hsa : IsSelfAdjoint x := hf ((map_star f x).trans (IsSelfAdjoint.of_nonneg hx).star_eq)
  have hsub : x⁺ - x⁻ = x := CFC.posPart_sub_negPart x hsa
  have hp : (f x⁺) * (f x⁻) = 0 := by rw [← map_mul, CFC.posPart_mul_negPart, map_zero]
  have hfp : 0 ≤ f x⁺ := by
    obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.posPart_nonneg x)
    rw [hr, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hfn : 0 ≤ f x⁻ := by
    obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.negPart_nonneg x)
    rw [hr, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hfs : f x = f x⁺ - f x⁻ := by rw [← map_sub, hsub]
  have h := (CFC.posPart_negPart_unique hfs hp hfp hfn).2
  have h0 : (f x)⁻ = 0 := (CFC.negPart_eq_zero_iff (f x) (IsSelfAdjoint.of_nonneg hx)).mpr hx
  have hx0 : x⁻ = 0 := hf ((h.symm.trans h0).trans (map_zero f).symm)
  exact (CFC.negPart_eq_zero_iff x hsa).mp hx0

theorem exists_completelyPositive_lift [SeparableSpace A] (hA : Nuclear A)
    (q : B →⋆ₙₐ[ℂ] C) (hq : Function.Surjective q) (φ : A →L[ℂ] C) (hφ : CompletelyPositive φ)
    (hn : ‖φ‖ ≤ 1) :
    ∃ ψ : A →L[ℂ] B, CompletelyPositive ψ ∧ ‖ψ‖ ≤ 1 ∧ ∀ a, q (ψ a) = φ a := by
  let qu : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ C := Unitization.starMap q
  have hfst (x : Unitization ℂ B) : (qu x).fst = x.fst := by
    induction x using Unitization.ind with
    | inl_add_inr r b =>
      simp only [qu, map_add, Unitization.starMap_inl, Unitization.starMap_inr,
        Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr]
      rfl
  have hqu : Function.Surjective qu := by
    intro y
    induction y using Unitization.ind with
    | inl_add_inr r c =>
      obtain ⟨b, rfl⟩ := hq c
      exact ⟨Unitization.inl r + (b : Unitization ℂ B), by
        simp only [qu, map_add, Unitization.starMap_inl, Unitization.starMap_inr]
        rfl⟩
  let iC : C →⋆ₙₐ[ℂ] Unitization ℂ C := Unitization.inrNonUnitalStarAlgHom ℂ C
  let iCL : C →L[ℂ] Unitization ℂ C :=
    ⟨(iC : C →ₗ[ℂ] Unitization ℂ C), (Unitization.isometry_inr (𝕜 := ℂ)).continuous⟩
  have hiC : CompletelyPositive iCL := completelyPositive_of_starHom iC iCL fun _ => rfl
  have hnu : ‖iCL.comp φ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    change ‖(φ a : Unitization ℂ C)‖ ≤ 1 * ‖a‖
    rw [Unitization.norm_inr]
    exact (φ.le_opNorm a).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg a))
  obtain ⟨ψ, hψ, hψn, hψq⟩ := exists_unital_completelyPositive_lift hA qu hqu (iCL.comp φ)
    (completelyPositive_comp hiC hφ) hnu
  have hr (a : A) : ((ψ a).snd : Unitization ℂ B) = ψ a := by
    have h0 : (ψ a).fst = 0 := by
      rw [← hfst, hψq]
      rfl
    exact Unitization.ext (by rw [Unitization.fst_inr, h0]) rfl
  let iB : B →⋆ₙₐ[ℂ] Unitization ℂ B := Unitization.inrNonUnitalStarAlgHom ℂ B
  have hχn (a : A) : ‖(ψ a).snd‖ ≤ 1 * ‖a‖ := by
    rw [← Unitization.norm_inr (𝕜 := ℂ), hr]
    exact (ψ.le_opNorm a).trans (mul_le_mul_of_nonneg_right hψn (norm_nonneg a))
  let χl : A →ₗ[ℂ] B :=
    { toFun := fun a => (ψ a).snd
      map_add' := fun a b => by rw [map_add, Unitization.snd_add]
      map_smul' := fun c a => by rw [map_smul, Unitization.snd_smul, RingHom.id_apply] }
  let χ : A →L[ℂ] B := χl.mkContinuous 1 hχn
  refine ⟨χ, ?_, χl.mkContinuous_norm_le zero_le_one hχn, fun a => ?_⟩
  · intro n x hx
    refine nonneg_of_map_nonneg (CStarMatrix.mapₙₐ iB) ?_ ?_
    · intro M N h
      apply CStarMatrix.ext
      intro i j
      exact Unitization.inr_injective (R := ℂ)
        (congrArg (fun P : CStarMatrix (Fin n) (Fin n) (Unitization ℂ B) => P i j) h)
    have he : CStarMatrix.mapₙₐ iB (CStarMatrix.ofMatrix fun i j => χ (x i j)) =
        CStarMatrix.ofMatrix fun i j => ψ (x i j) := by
      apply CStarMatrix.ext
      intro i j
      exact hr (x i j)
    rw [he]
    exact hψ n x hx
  · refine Unitization.inr_injective (R := ℂ) ?_
    have h := hψq a
    rw [← hr] at h
    exact (Unitization.starMap_inr q _).symm.trans h

end NonUnital

end Bost.Amenable.HigsonKasparov.Lifting
