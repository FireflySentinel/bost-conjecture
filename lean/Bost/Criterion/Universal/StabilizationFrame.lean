module
public import Bost.Criterion.Haar.BasisDensity
public import Bost.KK.Existence.TensorFrame
public import Bost.KK.Existence.DominatedLimit

@[expose] public noncomputable section

open Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace Bost.Criterion.Universal

section StrongLimit
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace F]

omit [CompleteSpace F] in
private theorem cauchySeq_of_cauchy_on_dense (T : ℕ → E →L[𝕜] F) (hT : ∀ n, ‖T n‖ ≤ 1)
    {s : Set E} (hs : Dense s) (h : ∀ x ∈ s, CauchySeq fun n => T n x) (x : E) :
    CauchySeq fun n => T n x := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨y,hy,hyx⟩ := Metric.mem_closure_iff.mp (hs x) (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h y hy) (ε/3) (by positivity)
  have hb (n : ℕ) : dist (T n x) (T n y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((T n).le_opNorm (x-y)).trans ((mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _)).trans_eq (one_mul _))
  refine ⟨N,fun m hm n hn => ?_⟩
  have h₁ := dist_triangle (T m x) (T m y) (T n x)
  have h₂ := dist_triangle (T m y) (T n y) (T n x)
  have h₃ := hN m hm n hn
  have h₄ := hb m
  have h₅ := hb n
  rw [dist_comm (T n x) (T n y)] at h₅
  linarith

private theorem exists_contractive_strongLimit (T : ℕ → E →L[𝕜] F) (hT : ∀ n, ‖T n‖ ≤ 1)
    (h : ∀ x, CauchySeq fun n => T n x) :
    ∃ L : E →L[𝕜] F, ‖L‖ ≤ 1 ∧ ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (L x)) := by
  choose L hL using fun x => cauchySeq_tendsto_of_complete (h x)
  have hnorm (x : E) : ‖L x‖ ≤ 1*‖x‖ := le_of_tendsto (hL x).norm (Eventually.of_forall fun n =>
    ((T n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _)))
  let S := ({ toFun := L
              map_add' := fun x y => tendsto_nhds_unique (hL (x+y))
                (by simpa only [map_add] using (hL x).add (hL y))
              map_smul' := fun r x => tendsto_nhds_unique (hL (r • x))
                (by simpa only [map_smul, RingHom.id_apply] using tendsto_const_nhds.smul (hL x)) } : E →ₗ[𝕜] F).mkContinuous
    1 hnorm
  exact ⟨S,ContinuousLinearMap.opNorm_le_bound S zero_le_one hnorm,hL⟩

end StrongLimit

open KK Statement Analytic Bost.Criterion.Haar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G) (M : HilbertModule 𝕜 X.alg.carrier) (V : GHilbertSpace 𝕜 G)
  (b : HilbertBasis (ℕ × Fin 2) 𝕜 V.H) (w : ℕ × Fin 2 → M.V)

local notation "B" => X.alg.carrier
local notation "N" => hilb (𝕜 := 𝕜) B V.H
local notation "J" => (fun i => pointV V (dir V b i))

set_option backward.isDefEq.respectTransparency false

private def analysisTerm (i : ℕ × Fin 2) : M.V →L[𝕜] (N).V :=
  (create ((J) i) X).comp (M.innerCLM (w i))

private def synthesisTerm (i : ℕ × Fin 2) : (N).V →L[𝕜] M.V :=
  (M.right.flip (w i)).comp (annihilate ((J) i) X)

private theorem analysisTerm_adjoint (i : ℕ × Fin 2) (x : M.V) (y : (N).V) :
    (N).inner (analysisTerm X M V b w i x) y = M.inner x (synthesisTerm X M V b w i y) := by
  change (N).inner (create ((J) i) X (M.inner (w i) x)) y =
    M.inner x (M.right (annihilate ((J) i) X y) (w i))
  have he := create_adjoint ((J) i) X (M.inner (w i) x) y
  refine he.trans ?_
  rw [M.inner_star,M.inner_right]

private def frameIndices (n : ℕ) : Finset (ℕ × Fin 2) :=
  (Finset.range n) ×ˢ (Finset.univ : Finset (Fin 2))

private theorem mem_frameIndices (i : ℕ × Fin 2) (n : ℕ) : i ∈ frameIndices n ↔ i.1<n := by
  simp [frameIndices]

private def analysisPartial (n : ℕ) : M.V →L[𝕜] (N).V :=
  ∑ i ∈ frameIndices n, analysisTerm X M V b w i

private def synthesisPartial (n : ℕ) : (N).V →L[𝕜] M.V :=
  ∑ i ∈ frameIndices n, synthesisTerm X M V b w i

private theorem analysisPartial_adjoint (n : ℕ) (x : M.V) (y : (N).V) :
    (N).inner (analysisPartial X M V b w n x) y = M.inner x (synthesisPartial X M V b w n y) := by
  classical
  have left {ι : Type} (s : Finset ι) (f : ι → (N).V) :
      (N).inner (∑ i ∈ s, f i) y = ∑ i ∈ s, (N).inner (f i) y := by
    rw [← (N).inner_star]
    change star ((N).innerCLM y (∑ i ∈ s, f i)) = _
    simp only [map_sum,star_sum,HilbertModule.innerCLM_apply,HilbertModule.inner_star]
  have right {ι : Type} (s : Finset ι) (f : ι → M.V) :
      M.inner x (∑ i ∈ s, f i) = ∑ i ∈ s, M.inner x (f i) :=
    map_sum (M.innerCLM x) _ _
  simp only [analysisPartial,synthesisPartial,sum_apply,left,right,analysisTerm_adjoint]

private theorem synthesisTerm_analysisTerm (i j : ℕ × Fin 2) (x : M.V) :
    synthesisTerm X M V b w i (analysisTerm X M V b w j x) =
      if i=j then (M.adjointableRankOne (w i) (w i)).val x else 0 := by
  classical
  change M.right (annihilate ((J) i) X (create ((J) j) X (M.inner (w j) x))) (w i) = _
  rw [point_product]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,show ⟪(dir V b i).val,(dir V b i).val⟫_𝕜=1 by
      exact orthonormal_iff_ite.mp b.orthonormal i i |>.trans (ite_eq_left rfl),one_smul]
    rfl
  · rw [ite_eq_right h,show ⟪(dir V b i).val,(dir V b j).val⟫_𝕜=0 by
      exact orthonormal_iff_ite.mp b.orthonormal i j |>.trans (ite_eq_right h),zero_smul,map_zero,zero_apply]

private theorem synthesisPartial_analysisPartial (n m : ℕ) (x : M.V) :
    synthesisPartial X M V b w n (analysisPartial X M V b w m x) =
      ∑ i ∈ frameIndices (min n m), (M.adjointableRankOne (w i) (w i)).val x := by
  classical
  simp only [synthesisPartial,analysisPartial,sum_apply,map_sum,synthesisTerm_analysisTerm]
  have h (i : ℕ × Fin 2) :
      (∑ j ∈ frameIndices m, if i=j then (M.adjointableRankOne (w i) (w i)).val x else 0) =
        if i ∈ frameIndices m then (M.adjointableRankOne (w i) (w i)).val x else 0 := by
    by_cases hi : i ∈ frameIndices m
    · rw [ite_eq_left hi,Finset.sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
    · rw [ite_eq_right hi,Finset.sum_eq_zero]
      intro j hj
      have hji : i ≠ j := fun e => hi (e ▸ hj)
      simp [hji]
  rw [Finset.sum_comm]
  simp only [h]
  rw [← Finset.sum_filter]
  congr 1
  apply Finset.ext
  intro i
  rw [Finset.mem_filter]
  simp only [mem_frameIndices,lt_min_iff]

private def framePartial (n : ℕ) : M.adjointable :=
  ∑ i ∈ frameIndices n, M.adjointableRankOne (w i) (w i)

private theorem synthesisPartial_analysisPartial_frame (n m : ℕ) (x : M.V) :
    synthesisPartial X M V b w n (analysisPartial X M V b w m x) = (framePartial X M w (min n m)).val x := by
  rw [synthesisPartial_analysisPartial]
  unfold framePartial
  change _ = M.adjointable.val (∑ i ∈ frameIndices (min n m), M.adjointableRankOne (w i) (w i)) x
  rw [map_sum,sum_apply]
  rfl

private theorem analysisPartial_bound (n : ℕ) (h : ‖framePartial X M w n‖≤1) :
    ‖analysisPartial X M V b w n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have hh := analysisPartial_adjoint X M V b w n x (analysisPartial X M V b w n x)
  rw [synthesisPartial_analysisPartial_frame,min_self] at hh
  have h₁ : ‖analysisPartial X M V b w n x‖^2 ≤ ‖x‖^2 := calc
    _ = ‖M.inner x ((framePartial X M w n).val x)‖ := by rw [← hh,(N).inner_norm]
    _ ≤ ‖x‖*‖(framePartial X M w n).val x‖ := M.inner_bound _ _
    _ ≤ ‖x‖^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (((framePartial X M w n).val.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _))) (norm_nonneg _)
  rw [one_mul]
  exact le_of_sq_le_sq h₁ (norm_nonneg _)

private theorem synthesisPartial_bound (n : ℕ) (h : ‖analysisPartial X M V b w n‖≤1) :
    ‖synthesisPartial X M V b w n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  let z := synthesisPartial X M V b w n y
  have hh := analysisPartial_adjoint X M V b w n z y
  have hz :
      ‖z‖*‖z‖ ≤ ‖z‖*‖y‖ := calc
    _ = ‖(N).inner (analysisPartial X M V b w n z) y‖ := by rw [hh,M.inner_norm,pow_two]
    _ ≤ ‖analysisPartial X M V b w n z‖*‖y‖ := (N).inner_bound _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (((analysisPartial X M V b w n).le_opNorm z).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _))) (norm_nonneg _)
  rw [one_mul]
  change ‖z‖≤‖y‖
  by_contra! hbad
  exact (not_lt_of_ge hz) (mul_lt_mul_of_pos_left hbad (lt_of_le_of_lt (norm_nonneg _) hbad))

private theorem analysisPartial_cauchy
    (hFrame : ∀ x, Tendsto (fun n => (framePartial X M w n).val x) atTop (𝓝 x)) (x : M.V) :
    CauchySeq fun n => analysisPartial X M V b w n x := by
  let A (n : ℕ) := analysisPartial X M V b w n x
  let F (n : ℕ) := (framePartial X M w n).val x
  have hadj (m n : ℕ) : (N).inner (A m) (A n) = M.inner x (F (min m n)) := by
    rw [show (N).inner (A m) (A n) =
      M.inner x (synthesisPartial X M V b w m (analysisPartial X M V b w n x)) from
        analysisPartial_adjoint X M V b w m x (A n),synthesisPartial_analysisPartial_frame]
  have hnorm (n m : ℕ) (hnm : n ≤ m) : dist (A m) (A n)^2 ≤ ‖x‖*dist (F m) (F n) := by
    rw [dist_eq_norm,dist_eq_norm,← (N).inner_norm]
    have hl (a b c : (N).V) :
        (N).inner (a-b) c = (N).inner a c-(N).inner b c := by
      rw [← (N).inner_star,(N).inner_sub_right,star_sub,(N).inner_star,(N).inner_star]
    have he : (N).inner (A m-A n) (A m-A n) = M.inner x (F m-F n) := by
      rw [(N).inner_sub_right,hl,hl,hadj,hadj,hadj,hadj,
        min_self,min_eq_right hnm,min_eq_left hnm,min_self,M.inner_sub_right]
      abel
    rw [he]
    exact M.inner_bound _ _
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε^2/(‖x‖+1)
  have hδ : 0<δ := by unfold δ; positivity
  obtain ⟨j,hj⟩ := Metric.cauchySeq_iff.mp (hFrame x).cauchySeq δ hδ
  refine ⟨j,fun m hm n hn => ?_⟩
  wlog hmn : n ≤ m generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  have hb : (‖x‖+1)*dist (F m) (F n)<ε^2 := calc
    _ < (‖x‖+1)*δ := mul_lt_mul_of_pos_left (hj m hm n hn) (by positivity)
    _ = _ := by unfold δ; field_simp
  have hl := (hnorm n m hmn).trans_lt ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt hb)
  exact lt_of_not_ge (fun h => (not_le_of_gt hl) (pow_le_pow_left₀ hε.le h 2))

private theorem synthesisPartial_basis (i : ℕ × Fin 2) (a : B) (n : ℕ) (hin : i.1<n) :
    synthesisPartial X M V b w n (tmul (𝕜:=𝕜) B V.H (b i) a) = M.right a (w i) := by
  classical
  have hi : i ∈ frameIndices n := (mem_frameIndices i n).2 hin
  change synthesisPartial X M V b w n (create ((J) i) X a) = _
  simp only [synthesisPartial,sum_apply,synthesisTerm,ContinuousLinearMap.comp_apply]
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [point_product V X (dir V b i) (dir V b i) a,show ⟪(dir V b i).val,(dir V b i).val⟫_𝕜=1 from
      (orthonormal_iff_ite.mp b.orthonormal i i).trans (ite_eq_left rfl),one_smul]
    rfl
  · intro j hj hji
    rw [point_product V X (dir V b j) (dir V b i) a,show ⟪(dir V b j).val,(dir V b i).val⟫_𝕜=0 from
      (orthonormal_iff_ite.mp b.orthonormal j i).trans (ite_eq_right hji),zero_smul,map_zero]

private theorem synthesisPartial_on_dense (z : (N).V) (hz : z ∈ Submodule.span 𝕜 (basisVectors V X b)) :
    ∃ y, Tendsto (fun n => synthesisPartial X M V b w n z) atTop (𝓝 y) := by
  refine Submodule.span_induction (p := fun x _ => ∃ y,
    Tendsto (fun n => synthesisPartial X M V b w n x) atTop (𝓝 y)) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,a,rfl⟩
    refine ⟨M.right a (w i),tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (i.1+1)] with n hn
    exact (synthesisPartial_basis X M V b w i a n hn).symm
  · exact ⟨0,by simpa only [map_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:M.V)) atTop (𝓝 0))⟩
  · intro a d _ _ ha hd
    obtain ⟨a',ha⟩ := ha
    obtain ⟨d',hd⟩ := hd
    exact ⟨a'+d',by simpa only [map_add] using ha.add hd⟩
  · intro r a _ ha
    obtain ⟨a',ha⟩ := ha
    exact ⟨r • a',by simpa only [map_smul] using tendsto_const_nhds.smul ha⟩

include b in
private theorem exists_adjointable_isometry_of_frame
    (hBound : ∀ n, ‖framePartial X M w n‖≤1)
    (hFrame : ∀ x, Tendsto (fun n => (framePartial X M w n).val x) atTop (𝓝 x)) :
    ∃ (A : M.V →L[𝕜] (N).V) (S : (N).V →L[𝕜] M.V),
      (∀ x y, (N).inner (A x) y = M.inner x (S y)) ∧ Function.LeftInverse S A := by
  let Aₙ := analysisPartial X M V b w
  let Sₙ := synthesisPartial X M V b w
  have hAₙ (n : ℕ) : ‖Aₙ n‖≤1 := analysisPartial_bound X M V b w n (hBound n)
  have hSₙ (n : ℕ) : ‖Sₙ n‖≤1 := synthesisPartial_bound X M V b w n (hAₙ n)
  obtain ⟨A,_,hA⟩ := exists_contractive_strongLimit Aₙ hAₙ (analysisPartial_cauchy X M V b w hFrame)
  have hSc (z : (N).V) : CauchySeq fun n => Sₙ n z := by
    refine cauchySeq_of_cauchy_on_dense Sₙ hSₙ (dense_basisVectors V X b) (fun y hy => ?_) z
    obtain ⟨z,hz⟩ := synthesisPartial_on_dense X M V b w y hy
    exact hz.cauchySeq
  obtain ⟨S,_,hS⟩ := exists_contractive_strongLimit Sₙ hSₙ hSc
  refine ⟨A,S,fun x y => ?_,fun x => ?_⟩
  · have h₁ := ((N).continuous_inner_left y).continuousAt.tendsto.comp (hA x)
    have h₂ := (M.innerCLM x).continuous.continuousAt.tendsto.comp (hS y)
    exact tendsto_nhds_unique h₁ (h₂.congr fun n => (analysisPartial_adjoint X M V b w n x y).symm)
  · have ht : Tendsto (fun n => Sₙ n (Aₙ n x) - Sₙ n (A x)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
        (tendsto_iff_norm_sub_tendsto_zero.mp (hA x)))
      intro n
      rw [← map_sub (Sₙ n)]
      exact ((Sₙ n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hSₙ n) (norm_nonneg _)).trans_eq (one_mul _))
    have hSA : Tendsto (fun n => Sₙ n (Aₙ n x)) atTop (𝓝 (S (A x))) := by
      simpa only [sub_add_cancel,zero_add] using ht.add (hS (A x))
    apply tendsto_nhds_unique hSA
    exact (hFrame x).congr (fun n => by
      change (framePartial X M w n).val x = synthesisPartial X M V b w n (analysisPartial X M V b w n x)
      rw [synthesisPartial_analysisPartial_frame,min_self])

include b in
theorem exists_adjointable_isometry [SeparableSpace M.V] :
    ∃ (A : M.V →L[𝕜] (N).V) (S : (N).V →L[𝕜] M.V),
      (∀ x y, (N).inner (A x) y = M.inner x (S y)) ∧ Function.LeftInverse S A := by
  obtain ⟨x,y,hBound,hFrame⟩ := M.exists_realBlockFrame
  let w (i : ℕ × Fin 2) := if i.2=0 then x i.1 else y i.1
  have h (n : ℕ) : framePartial X M w n = M.frameBlock x y n := by
    unfold framePartial frameIndices HilbertModule.frameBlock
    rw [Finset.sum_product]
    simp [w,Fin.sum_univ_two]
  exact exists_adjointable_isometry_of_frame X M V b w
    (fun n => by rw [h]; exact M.norm_le_one_of_positive _ (hBound n).1 (hBound n).2)
    (fun z => by simpa only [h] using hFrame z)

end Bost.Criterion.Universal
