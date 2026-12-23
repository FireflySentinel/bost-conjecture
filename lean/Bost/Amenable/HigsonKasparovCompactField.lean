module

public import Bost.Amenable.HigsonKasparovConjugation
public import Bost.Analytic.C0CoefficientTensor
public import Definitions.Analytic.CrossedInvolution
public import Definitions.LocallyCompact.StronglyContinuous
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public noncomputable section

open Set Filter Topology Metric ContinuousLinearMap TopologicalSpace Bost.Analytic
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

theorem continuous_uncurry_of_norm {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedAddCommGroup F] (Φ : X → E → F) (hsub : ∀ x a b,Φ x (a-b)=Φ x a-Φ x b)
    (hn : ∀ x a,‖Φ x a‖=‖a‖) (hc : ∀ a,Continuous fun x => Φ x a) :
    Continuous fun p : X × E => Φ p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h₁ : Tendsto (fun q : X × E => ‖q.2-p.2‖) (𝓝 p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto p)
  have h₂ : Tendsto (fun q : X × E => ‖Φ q.1 p.2-Φ p.1 p.2‖) (𝓝 p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((hc p.2).comp continuous_fst).tendsto p)
  have h := h₁.add h₂
  rw [add_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Φ q.1 p.2) _).trans (add_le_add_left ?_ _)
  rw [← hsub,hn]

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def compactOps : NonUnitalStarSubalgebra ℂ (V →L[ℂ] V) where
  carrier := {T | IsCompactOperator T}
  zero_mem' := isCompactOperator_zero
  add_mem' := fun hx hy => hx.add hy
  mul_mem' := fun hx _ => hx.comp_clm _
  smul_mem' := fun c _ hx => hx.smul c
  star_mem' := Deformation.compact_star

theorem isClosed_compactOps : IsClosed (compactOps V : Set (V →L[ℂ] V)) :=
  isClosed_setOfPred_isCompactOperator

instance compactOpsNonUnitalCStarAlgebra : NonUnitalCStarAlgebra (compactOps V) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (compactOps V) (h_closed := isClosed_compactOps V)

instance compactOps_separable [SeparableSpace V] : SeparableSpace (compactOps V) := by
  obtain ⟨D,hDc,hD⟩ := exists_countable_dense V
  let S : Set (V →L[ℂ] V) := image2 (fun x y => InnerProductSpace.rankOne ℂ x y) D D
  let M : Submodule ℂ (V →L[ℂ] V) := Submodule.span ℂ S
  have hM : IsSeparable (closure (M : Set (V →L[ℂ] V))) :=
    ((hDc.image2 hDc _).isSeparable.span (R:=ℂ)).closure
  have hr (x y : V) : InnerProductSpace.rankOne ℂ x y ∈ closure (M : Set (V →L[ℂ] V)) := by
    have hleft (b : V) : Continuous fun a : V => InnerProductSpace.rankOne ℂ a b := by
      have he : (fun a : V => InnerProductSpace.rankOne ℂ a b)=
          fun a => ContinuousLinearMap.smulRightL ℂ V V (innerSL ℂ b) a :=
        funext fun a => ContinuousLinearMap.ext fun w => by
          rw [InnerProductSpace.rankOne_apply]
          rfl
      rw [he]
      exact (ContinuousLinearMap.smulRightL ℂ V V (innerSL ℂ b)).continuous
    have h₁ (a : V) (ha : a ∈ D) (b : V) :
        InnerProductSpace.rankOne ℂ a b ∈ closure (M : Set (V →L[ℂ] V)) :=
      map_mem_closure (f:=fun c => InnerProductSpace.rankOne ℂ a c)
        (InnerProductSpace.rankOne ℂ a).continuous (hD b)
        fun c hc => Submodule.subset_span (mem_image2_of_mem ha hc)
    rw [← closure_closure]
    exact map_mem_closure (f:=fun a => InnerProductSpace.rankOne ℂ a y) (hleft y) (hD x)
      fun a ha => h₁ a ha y
  have hsub : (compactOps V : Set (V →L[ℂ] V)) ⊆ closure (M : Set (V →L[ℂ] V)) := by
    intro T hT
    change IsCompactOperator T at hT
    rw [← closure_closure]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have hK : TotallyBounded (T '' closedBall 0 1) :=
      (hT.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
    obtain ⟨t,ht,hcov⟩ := Metric.totallyBounded_iff.mp hK (ε/2) (half_pos hε)
    let Y : Submodule ℂ V := Submodule.span ℂ t
    have : FiniteDimensional ℂ Y := FiniteDimensional.span_of_finite ℂ ht
    let e := stdOrthonormalBasis ℂ Y
    let P := ∑ k,InnerProductSpace.rankOne ℂ (e k : V) (adjoint T (e k : V))
    have hP : P ∈ closure (M : Set (V →L[ℂ] V)) := by
      change P ∈ M.topologicalClosure
      exact Submodule.sum_mem _ fun k _ => hr _ _
    refine ⟨P,hP,?_⟩
    have hPx (x : V) : P x=Y.starProjection (T x) := by
      change (∑ k,InnerProductSpace.rankOne ℂ (e k : V) (adjoint T (e k : V))) x=_
      rw [sum_apply,Submodule.starProjection_apply,e.orthogonalProjectionOnto_apply_eq_sum,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [InnerProductSpace.rankOne_apply,adjoint_inner_left]
      rfl
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    refine opNorm_le_of_unit_norm (half_pos hε).le fun x hx => ?_
    have hx' : T x ∈ T '' closedBall 0 1 := ⟨x,by rw [mem_closedBall_zero_iff,hx],rfl⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx')
    rw [mem_ball,dist_eq_norm] at hxy
    rw [sub_apply,hPx,Submodule.starProjection_minimal]
    exact (ciInf_le ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩
      (⟨y,Submodule.subset_span hy⟩ : Y)).trans hxy.le
  exact (hM.mono hsub).separableSpace

variable {V}

def compactConj (e : V ≃ₗᵢ[ℂ] V) (T : compactOps V) : compactOps V :=
  ⟨e.conjStarAlgEquiv T.val,by
    have h : IsCompactOperator T.val := T.property
    exact (h.comp_clm (e.symm.toContinuousLinearEquiv.toContinuousLinearMap)).clm_comp
      e.toContinuousLinearEquiv.toContinuousLinearMap⟩

theorem compactConj_val (e : V ≃ₗᵢ[ℂ] V) (T : compactOps V) :
    (compactConj e T).val=e.conjStarAlgEquiv T.val := rfl

theorem compactConj_add (e : V ≃ₗᵢ[ℂ] V) (S T : compactOps V) :
    compactConj e (S+T)=compactConj e S+compactConj e T :=
  Subtype.ext (map_add e.conjStarAlgEquiv S.val T.val)

theorem compactConj_sub (e : V ≃ₗᵢ[ℂ] V) (S T : compactOps V) :
    compactConj e (S-T)=compactConj e S-compactConj e T :=
  Subtype.ext (map_sub e.conjStarAlgEquiv S.val T.val)

theorem compactConj_mul (e : V ≃ₗᵢ[ℂ] V) (S T : compactOps V) :
    compactConj e (S*T)=compactConj e S*compactConj e T :=
  Subtype.ext (map_mul e.conjStarAlgEquiv S.val T.val)

theorem compactConj_smul (e : V ≃ₗᵢ[ℂ] V) (c : ℂ) (T : compactOps V) :
    compactConj e (c • T)=c • compactConj e T :=
  Subtype.ext (map_smul e.conjStarAlgEquiv c T.val)

theorem compactConj_star (e : V ≃ₗᵢ[ℂ] V) (T : compactOps V) :
    compactConj e (star T)=star (compactConj e T) :=
  Subtype.ext (map_star e.conjStarAlgEquiv T.val)

theorem norm_compactConj (e : V ≃ₗᵢ[ℂ] V) (T : compactOps V) : ‖compactConj e T‖=‖T‖ :=
  (StarAlgEquiv.isometry e.conjStarAlgEquiv).norm_map_of_map_zero (map_zero _) T.val

theorem compactConj_compact (e f : V ≃ₗᵢ[ℂ] V) (T : compactOps V) :
    compactConj e (compactConj f T)=compactConj (f.trans e) T :=
  Subtype.ext rfl

theorem compactConj_refl (T : compactOps V) : compactConj (LinearIsometryEquiv.refl ℂ V) T=T :=
  Subtype.ext rfl

def c0Conj (e : V ≃ₗᵢ[ℂ] V) (z : C₀(ℝ,compactOps V)) : C₀(ℝ,compactOps V) :=
  ⟨⟨fun s => compactConj e (z s),
    (show Isometry (compactConj e) from Isometry.of_dist_eq fun S T => by
      rw [dist_eq_norm,dist_eq_norm,← compactConj_sub,norm_compactConj]).continuous.comp
      z.continuous⟩,by
    have h : Tendsto (fun s => ‖compactConj e (z s)‖) (cocompact ℝ) (𝓝 0) := by
      simp only [norm_compactConj]
      simpa only [norm_zero] using (zero_at_infty z).norm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h⟩

theorem c0Conj_apply (e : V ≃ₗᵢ[ℂ] V) (z : C₀(ℝ,compactOps V)) (s : ℝ) :
    c0Conj e z s=compactConj e (z s) := rfl

theorem c0Conj_sub (e : V ≃ₗᵢ[ℂ] V) (z w : C₀(ℝ,compactOps V)) :
    c0Conj e (z-w)=c0Conj e z-c0Conj e w :=
  ZeroAtInftyContinuousMap.ext fun s => compactConj_sub e (z s) (w s)

theorem norm_c0Conj (e : V ≃ₗᵢ[ℂ] V) (z : C₀(ℝ,compactOps V)) : ‖c0Conj e z‖=‖z‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun s =>
      (norm_compactConj e (z s)).trans_le (z.toBCF.norm_coe_le_norm s)
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun s =>
      (norm_compactConj e (z s)).symm.trans_le ((c0Conj e z).toBCF.norm_coe_le_norm s)

theorem continuous_c0Conj {X : Type*} [TopologicalSpace X] (U : X → V ≃ₗᵢ[ℂ] V)
    (hU : ∀ v,Continuous fun x => U x v) :
    Continuous fun p : X × C₀(ℝ,compactOps V) => c0Conj (U p.1) p.2 := by
  refine continuous_uncurry_of_norm (fun x z => c0Conj (U x) z) (fun x => c0Conj_sub (U x))
    (fun x => norm_c0Conj (U x)) fun z => ?_
  have helem (φ : C₀(ℝ,ℂ)) (k : compactOps V) :
      Continuous fun x => c0Conj (U x) (scalarCoefficientSection φ k) := by
    have he (x : X) : c0Conj (U x) (scalarCoefficientSection φ k)=
        scalarCoefficientSection φ (compactConj (U x) k) :=
      ZeroAtInftyContinuousMap.ext fun s => compactConj_smul (U x) (φ s) k
    simp only [he]
    have hk : Continuous fun x => compactConj (U x) k :=
      (continuous_conj_compact U hU (fun _ => k.val) continuous_const
        (fun _ => k.property)).subtype_mk _
    have hl : LipschitzWith ‖φ‖₊ (fun a : compactOps V => scalarCoefficientSection φ a) :=
      LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_eq_norm,dist_eq_norm,coe_nnnorm,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun s => ?_
        change ‖φ s • a-φ s • b‖ ≤ _
        rw [← smul_sub,norm_smul]
        exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm s) (norm_nonneg _)
    exact hl.continuous.comp hk
  have hspan : ∀ w ∈ LinearMap.range
      (c0CoefficientTensor (𝕜:=ℂ) (X:=ℝ) (V:=compactOps V)),
      Continuous fun x => c0Conj (U x) w := by
    rintro _ ⟨u,rfl⟩
    have hadd (x : X) (a b : C₀(ℝ,compactOps V)) : c0Conj (U x) (a+b)=c0Conj (U x) a+c0Conj (U x) b :=
      ZeroAtInftyContinuousMap.ext fun s => compactConj_add (U x) (a s) (b s)
    induction u using TensorProduct.inductionOn with
    | tmul φ k =>
      rw [c0CoefficientTensor_tmul]
      exact helem φ k
    | add a b ha hb =>
      simp only [map_add,hadd]
      exact ha.add hb
  refine continuous_iff_continuousAt.mpr fun b => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp
    (denseRange_c0CoefficientTensor (𝕜:=ℂ) (X:=ℝ) (V:=compactOps V) z) (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp ((hspan _ ⟨u,rfl⟩).tendsto b) (ε/3) (by positivity)] with x hx
  have h₁ (y : X) : dist (c0Conj (U y) z) (c0Conj (U y) (c0CoefficientTensor u))<ε/3 := by
    rwa [dist_eq_norm,← c0Conj_sub,norm_c0Conj,← dist_eq_norm]
  have h₂ := dist_triangle4 (c0Conj (U x) z) (c0Conj (U x) (c0CoefficientTensor u))
    (c0Conj (U b) (c0CoefficientTensor u)) (c0Conj (U b) z)
  have h₃ := h₁ b
  rw [dist_comm] at h₃
  linarith [h₁ x]

theorem continuous_c0Conj_apply {X : Type*} [TopologicalSpace X] (U : X → V ≃ₗᵢ[ℂ] V)
    (hU : ∀ v,Continuous fun x => U x v) (z : C₀(ℝ,compactOps V)) :
    Continuous fun x => c0Conj (U x) z :=
  (continuous_c0Conj U hU).comp (continuous_id.prodMk (continuous_const (y:=z)))

def c0ConjEquiv (e : V ≃ₗᵢ[ℂ] V) : C₀(ℝ,compactOps V) ≃+* C₀(ℝ,compactOps V) where
  toFun := c0Conj e
  invFun := c0Conj e.symm
  left_inv z := ZeroAtInftyContinuousMap.ext fun s => by
    rw [c0Conj_apply,c0Conj_apply,compactConj_compact,LinearIsometryEquiv.self_trans_symm,
      compactConj_refl]
  right_inv z := ZeroAtInftyContinuousMap.ext fun s => by
    rw [c0Conj_apply,c0Conj_apply,compactConj_compact,LinearIsometryEquiv.symm_trans_self,
      compactConj_refl]
  map_mul' z w := ZeroAtInftyContinuousMap.ext fun s => compactConj_mul e (z s) (w s)
  map_add' z w := ZeroAtInftyContinuousMap.ext fun s => compactConj_add e (z s) (w s)

variable {G : Type*} [Group G] (U : G →* (V ≃ₗᵢ[ℂ] V))

def c0ConjAction : IsometricAction ℂ G C₀(ℝ,compactOps V) where
  toMonoidHom :=
    { toFun := fun g => c0ConjEquiv (U g)
      map_one' := RingEquiv.ext fun z => ZeroAtInftyContinuousMap.ext fun s => by
        change compactConj (U 1) (z s)=z s
        rw [map_one]
        exact compactConj_refl _
      map_mul' := fun g h => RingEquiv.ext fun z => ZeroAtInftyContinuousMap.ext fun s => by
        change compactConj (U (g*h)) (z s)=compactConj (U g) (compactConj (U h) (z s))
        rw [map_mul,compactConj_compact]
        rfl }
  norm_toMonoidHom g z := norm_c0Conj (U g) z
  smul_toMonoidHom g c z :=
    ZeroAtInftyContinuousMap.ext fun s => compactConj_smul (U g) c (z s)

theorem c0ConjAction_apply (g : G) (z : C₀(ℝ,compactOps V)) :
    c0ConjAction U g z=c0Conj (U g) z := rfl

instance c0ConjAction_preservesStar : (c0ConjAction U).PreservesStar where
  map_star g z := ZeroAtInftyContinuousMap.ext fun s => compactConj_star (U g) (z s)

theorem c0ConjAction_stronglyContinuous [TopologicalSpace G] (hU : ∀ v,Continuous fun g => U g v) :
    (c0ConjAction U).StronglyContinuous where
  continuous_orbit z := by
    refine (continuous_c0Conj_apply (fun g => U g) hU z).congr fun g => ?_
    exact (c0ConjAction_apply U g z).symm

end Bost.Amenable.HigsonKasparov
