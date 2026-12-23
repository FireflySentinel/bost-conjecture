module

public import Bost.Amenable.HigsonKasparovAffineStrongContinuity
public import Bost.Amenable.HigsonKasparovCompression

@[expose] public noncomputable section

open Set Filter Topology Submodule
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def AffineIsometryGroup := H ≃ᵃⁱ[ℝ] H

namespace AffineIsometryGroup

instance : Group (AffineIsometryGroup H) := inferInstanceAs (Group (H ≃ᵃⁱ[ℝ] H))

variable {H}

def apply (g : AffineIsometryGroup H) (x : H) : H := (show H ≃ᵃⁱ[ℝ] H from g) x

instance : TopologicalSpace (AffineIsometryGroup H) :=
  TopologicalSpace.induced (fun g x => g.apply x) inferInstance

theorem continuous_apply_fixed (x : H) : Continuous fun g : AffineIsometryGroup H => g.apply x :=
  (continuous_apply x).comp continuous_induced_dom

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → AffineIsometryGroup H) :
    Continuous f ↔ ∀ x,Continuous fun t => (f t).apply x := by
  rw [continuous_induced_rng,continuous_pi_iff]
  rfl

theorem dist_apply (g : AffineIsometryGroup H) (x y : H) : dist (g.apply x) (g.apply y)=dist x y :=
  (show H ≃ᵃⁱ[ℝ] H from g).dist_map x y

theorem mul_apply (g h : AffineIsometryGroup H) (x : H) : (g*h).apply x=g.apply (h.apply x) := rfl

theorem apply_inv_apply (g : AffineIsometryGroup H) (x : H) : g.apply (g⁻¹.apply x)=x :=
  (show H ≃ᵃⁱ[ℝ] H from g).apply_symm_apply x

instance : IsTopologicalGroup (AffineIsometryGroup H) where
  continuous_mul := by
    refine (continuous_iff _).mpr fun x => continuous_iff_continuousAt.mpr fun p => ?_
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have h₁ : Tendsto (fun q : AffineIsometryGroup H × AffineIsometryGroup H =>
        dist (q.2.apply x) (p.2.apply x)+dist (q.1.apply (p.2.apply x)) (p.1.apply (p.2.apply x)))
        (𝓝 p) (𝓝 0) := by
      have h₂ := tendsto_iff_dist_tendsto_zero.mp
        (((continuous_apply_fixed x).comp continuous_snd).tendsto p)
      have h₃ := tendsto_iff_dist_tendsto_zero.mp
        (((continuous_apply_fixed (p.2.apply x)).comp continuous_fst).tendsto p)
      have h₄ := h₂.add h₃
      rw [add_zero] at h₄
      exact h₄
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h₁
    change dist (q.1.apply (q.2.apply x)) (p.1.apply (p.2.apply x)) ≤ _
    refine (dist_triangle _ (q.1.apply (p.2.apply x)) _).trans (add_le_add ?_ le_rfl)
    rw [dist_apply]
  continuous_inv := by
    refine (continuous_iff _).mpr fun x => continuous_iff_continuousAt.mpr fun g => ?_
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have h₁ := tendsto_iff_dist_tendsto_zero.mp
      ((continuous_apply_fixed (g⁻¹.apply x)).tendsto g)
    refine h₁.congr fun k => ?_
    change dist (k.apply (g⁻¹.apply x)) (g.apply (g⁻¹.apply x))=dist (k⁻¹.apply x) (g⁻¹.apply x)
    rw [apply_inv_apply,← dist_apply k (k⁻¹.apply x),apply_inv_apply,dist_comm]

variable (H) in
def data : AffineData H (AffineIsometryGroup H) where
  linear :=
    { toFun := fun g => (show H ≃ᵃⁱ[ℝ] H from g).linearIsometryEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  cocycle g := g.apply 0
  cocycle_mul g h := by
    change g.apply (h.apply 0)=(show H ≃ᵃⁱ[ℝ] H from g).linearIsometryEquiv (h.apply 0)+g.apply 0
    have h₁ := (show H ≃ᵃⁱ[ℝ] H from g).map_vadd 0 (h.apply 0)
    rw [vadd_eq_add,vadd_eq_add,add_zero] at h₁
    exact h₁

theorem data_linear_apply (g : AffineIsometryGroup H) (x : H) :
    (data H).linear g x=g.apply x-g.apply 0 := by
  change (show H ≃ᵃⁱ[ℝ] H from g).linearIsometryEquiv x=_
  have h₁ := (show H ≃ᵃⁱ[ℝ] H from g).map_vadd 0 x
  rw [vadd_eq_add,vadd_eq_add,add_zero] at h₁
  change g.apply x=(show H ≃ᵃⁱ[ℝ] H from g).linearIsometryEquiv x+g.apply 0 at h₁
  rw [h₁,add_sub_cancel_right]

theorem continuous_linear (x : H) :
    Continuous fun g : AffineIsometryGroup H => (data H).linear g x := by
  simp only [data_linear_apply]
  exact (continuous_apply_fixed x).sub (continuous_apply_fixed 0)

theorem continuous_cocycle : Continuous (data H).cocycle := continuous_apply_fixed (0:H)

end AffineIsometryGroup

variable {H}

def rotation (a w : H) : H ≃ₗᵢ[ℝ] H :=
  (ℝ ∙ a)ᗮ.reflection.trans (ℝ ∙ (a+w))ᗮ.reflection

theorem reflection_congr {K K' : Submodule ℝ H} [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] (h : K=K') (x : H) : K.reflection x=K'.reflection x := by
  subst h
  rfl

theorem rotation_apply_left {a w : H} (ha : ‖a‖=1) (hw : ‖w‖=1) : rotation a w a=w := by
  change (ℝ ∙ (a+w))ᗮ.reflection ((ℝ ∙ a)ᗮ.reflection a)=w
  have h : (ℝ ∙ (a+w))ᗮ=(ℝ ∙ ((-a)-w))ᗮ := by
    rw [← span_neg ({(-a)-w} : Set H),neg_singleton,show -((-a)-w)=a+w by abel]
  rw [reflection_orthogonalComplement_singleton_eq_neg,reflection_congr h]
  exact reflection_sub (by rw [norm_neg,ha,hw])

theorem rotation_fix {a w v : H} (ha : ⟪a,v⟫_ℝ=0) (hw : ⟪w,v⟫_ℝ=0) : rotation a w v=v := by
  change (ℝ ∙ (a+w))ᗮ.reflection ((ℝ ∙ a)ᗮ.reflection v)=v
  have h₁ : v ∈ (ℝ ∙ a)ᗮ := mem_orthogonal_singleton_iff_inner_right.mpr ha
  have h₂ : v ∈ (ℝ ∙ (a+w))ᗮ :=
    mem_orthogonal_singleton_iff_inner_right.mpr (by rw [inner_add_left,ha,hw,add_zero])
  rw [reflection_mem_subspace_eq_self h₁,reflection_mem_subspace_eq_self h₂]

theorem reflection_orthogonal_singleton {c : H} (hc : ‖c‖=1) (x : H) :
    (ℝ ∙ c)ᗮ.reflection x=x-(2*⟪c,x⟫_ℝ) • c := by
  rw [reflection_orthogonal_apply,reflection_singleton_apply,hc]
  simp only [RCLike.ofReal_one,one_pow,div_one]
  rw [mul_smul,two_smul,two_smul]
  abel

theorem norm_rotation_sub_le {a w : H} (ha : ‖a‖=1) (hd : ‖w-a‖<1) (x : H) :
    ‖rotation a w x-x‖ ≤ 4*‖w-a‖*‖x‖ := by
  let μ : H := (1/2 : ℝ) • (a+w)
  have hμa : ‖μ-a‖=‖w-a‖/2 := by
    rw [show μ-a=(1/2 : ℝ) • (w-a) by
      simp only [μ]
      module,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have hμ : 0<‖μ‖ := by
    have h := norm_le_norm_add_norm_sub' a μ
    rw [ha,norm_sub_rev a μ,hμa] at h
    linarith
  let c : H := ‖μ‖⁻¹ • μ
  have hc : ‖c‖=1 := by
    rw [show ‖c‖=‖‖μ‖⁻¹ • μ‖ from rfl,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hμ.ne']
  have hspan : ℝ ∙ (a+w)=ℝ ∙ c := by
    have h₁ : c=(‖μ‖⁻¹*(1/2)) • (a+w) := by
      simp only [c,μ,smul_smul]
    rw [h₁,span_singleton_smul_eq]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hμ.ne') (by norm_num))
  have hca : ‖c-a‖ ≤ ‖w-a‖ := by
    have h₁ : ‖c-μ‖=|1-‖μ‖| := by
      rw [show c-μ=(‖μ‖⁻¹-1) • μ by
        simp only [c]
        module,norm_smul,Real.norm_eq_abs]
      calc
        |‖μ‖⁻¹-1| * ‖μ‖=|‖μ‖⁻¹-1| * |‖μ‖| := by rw [abs_of_pos hμ]
        _=|(‖μ‖⁻¹-1)*‖μ‖| := (abs_mul _ _).symm
        _=|1-‖μ‖| := by rw [sub_mul,inv_mul_cancel₀ hμ.ne',one_mul]
    have h₂ : |1-‖μ‖| ≤ ‖μ-a‖ := by
      rw [← ha,norm_sub_rev μ a]
      exact abs_norm_sub_norm_le a μ
    have h₃ := norm_sub_le_norm_sub_add_norm_sub c μ a
    rw [h₁] at h₃
    linarith [norm_nonneg (w-a)]
  have h₁ : rotation a w x-x=
      (ℝ ∙ (a+w))ᗮ.reflection ((ℝ ∙ a)ᗮ.reflection x-(ℝ ∙ (a+w))ᗮ.reflection x) := by
    rw [map_sub,reflection_reflection]
    rfl
  have h₂ : (ℝ ∙ a)ᗮ.reflection x-(ℝ ∙ (a+w))ᗮ.reflection x=
      (2*⟪c,x⟫_ℝ) • (c-a)+(2*⟪c-a,x⟫_ℝ) • a := by
    simp only [hspan,reflection_orthogonal_singleton ha,reflection_orthogonal_singleton hc,
      inner_sub_left]
    module
  rw [h₁,LinearIsometryEquiv.norm_map,h₂]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,ha,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_two]
  have h₃ : |⟪c,x⟫_ℝ| ≤ ‖x‖ := by
    have h := abs_real_inner_le_norm c x
    rwa [hc,one_mul] at h
  have h₄ : |⟪c-a,x⟫_ℝ| ≤ ‖w-a‖*‖x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hca (norm_nonneg _))
  have h₅ : 2*|⟪c,x⟫_ℝ| * ‖c-a‖ ≤ 2*‖x‖*‖w-a‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₃ two_pos.le) hca (norm_nonneg _)
      (mul_nonneg two_pos.le (norm_nonneg _))
  linarith

theorem exists_rotation_into {D : Submodule ℝ H} (hD : Dense (D : Set H)) :
    ∀ (k : ℕ) (v : Fin k → H),Orthonormal ℝ v → ∀ ε>0,∃ u : H ≃ₗᵢ[ℝ] H,
      (∀ i,u (v i) ∈ D) ∧ ∀ x,‖u x-x‖ ≤ ε*‖x‖ := by
  intro k
  induction k with
  | zero =>
    intro v _ ε hε
    refine ⟨LinearIsometryEquiv.refl ℝ H,fun i => i.elim0,fun x => ?_⟩
    change ‖x-x‖ ≤ ε*‖x‖
    rw [sub_self,norm_zero]
    positivity
  | succ k ih =>
    intro v hv ε hε
    obtain ⟨u,hu,hux⟩ := ih (v ∘ Fin.castSucc) (hv.comp _ (Fin.castSucc_injective k))
      (ε/2) (half_pos hε)
    let a : H := u (v (Fin.last k))
    let e : Fin k → H := fun i => u (v i.castSucc)
    have he : Orthonormal ℝ e := by
      refine ⟨fun i => ?_,fun i j hij => ?_⟩
      · rw [LinearIsometryEquiv.norm_map,hv.1]
      · change ⟪e i,e j⟫_ℝ=0
        rw [LinearIsometryEquiv.inner_map_map]
        exact hv.2 fun h => hij (Fin.castSucc_injective k h)
    have ha : ‖a‖=1 := by rw [LinearIsometryEquiv.norm_map,hv.1]
    have hae (i : Fin k) : ⟪a,e i⟫_ℝ=0 := by
      rw [LinearIsometryEquiv.inner_map_map]
      exact hv.2 (Fin.castSucc_lt_last i).ne'
    let δ : ℝ := min (ε/32) (1/8)
    have hδ : 0<δ := lt_min (by positivity) (by norm_num)
    obtain ⟨z,hz,hza⟩ := Metric.mem_closure_iff.mp (hD a) δ hδ
    let p : H := ∑ i,⟪e i,z⟫_ℝ • e i
    let q : H := z-p
    have hq : q ∈ D := D.sub_mem hz (D.sum_mem fun i _ => D.smul_mem _ (hu i))
    have hqe (i : Fin k) : ⟪q,e i⟫_ℝ=0 := by
      have h₁ : ⟪e i,p⟫_ℝ=⟪e i,z⟫_ℝ := he.inner_right_fintype (fun j => ⟪e j,z⟫_ℝ) i
      rw [real_inner_comm,inner_sub_right,h₁,sub_self]
    have hqa : ‖q-a‖ ≤ δ := by
      have h₁ : ⟪q-a,p⟫_ℝ=0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_right,inner_sub_left,hqe,hae,sub_zero,mul_zero]
      have h₂ : z-a=(q-a)+p := by
        simp only [q]
        abel
      have h₃ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₁
      rw [← h₂] at h₃
      have h₄ : ‖z-a‖<δ := by rwa [← dist_eq_norm,dist_comm]
      have h₅ : ‖q-a‖*‖q-a‖ ≤ δ*δ := by
        nlinarith [mul_self_nonneg ‖p‖,mul_self_lt_mul_self (norm_nonneg (z-a)) h₄]
      exact (mul_self_le_mul_self_iff (norm_nonneg _) hδ.le).mpr h₅
    have hδ8 : δ ≤ 1/8 := min_le_right _ _
    have hq0 : 0<‖q‖ := by
      have h := norm_le_norm_add_norm_sub' a q
      rw [ha,norm_sub_rev a q] at h
      linarith
    let w : H := ‖q‖⁻¹ • q
    have hw : ‖w‖=1 := by
      rw [show ‖w‖=‖‖q‖⁻¹ • q‖ from rfl,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hq0.ne']
    have hwD : w ∈ D := D.smul_mem _ hq
    have hwe (i : Fin k) : ⟪w,e i⟫_ℝ=0 := by
      rw [show ⟪w,e i⟫_ℝ=‖q‖⁻¹*⟪q,e i⟫_ℝ from real_inner_smul_left _ _ _,hqe,mul_zero]
    have hwa : ‖w-a‖ ≤ 2*δ := by
      have h₁ : ‖w-q‖=|1-‖q‖| := by
        rw [show w-q=(‖q‖⁻¹-1) • q by
          simp only [w]
          module,norm_smul,Real.norm_eq_abs]
        calc
          |‖q‖⁻¹-1| * ‖q‖=|‖q‖⁻¹-1| * |‖q‖| := by rw [abs_of_pos hq0]
          _=|(‖q‖⁻¹-1)*‖q‖| := (abs_mul _ _).symm
          _=|1-‖q‖| := by rw [sub_mul,inv_mul_cancel₀ hq0.ne',one_mul]
      have h₂ : |1-‖q‖| ≤ ‖q-a‖ := by
        rw [← ha,norm_sub_rev q a]
        exact abs_norm_sub_norm_le a q
      have h₃ := norm_sub_le_norm_sub_add_norm_sub w q a
      rw [h₁] at h₃
      linarith
    have hwa1 : ‖w-a‖<1 := lt_of_le_of_lt hwa (by linarith)
    refine ⟨u.trans (rotation a w),fun i => ?_,fun x => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · change rotation a w a ∈ D
        rw [rotation_apply_left ha hw]
        exact hwD
      · change rotation a w (e i) ∈ D
        rw [rotation_fix (hae i) (hwe i)]
        exact hu i
    · change ‖rotation a w (u x)-x‖ ≤ ε*‖x‖
      have h₁ := norm_rotation_sub_le ha hwa1 (u x)
      rw [LinearIsometryEquiv.norm_map] at h₁
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (rotation a w (u x)) (u x) x
      have h₃ : 4*‖w-a‖ ≤ ε/2 := by
        have h₄ : δ ≤ ε/32 := min_le_left _ _
        linarith
      have h₅ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg x)
      linarith [hux x]

theorem exists_isometry_into {D : Submodule ℝ H} (hD : Dense (D : Set H))
    (P : FiniteAffineStage H) :
    (1 : AffineIsometryGroup H) ∈ closure
      {g : AffineIsometryGroup H | ∀ x ∈ P.val,g.apply x ∈ D} := by
  let m := finiteAffineDim H P
  let b := stdOrthonormalBasis ℝ P.val.direction
  let v : Fin m → H := fun i => (b i : H)
  have hv : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry P.val.direction.subtypeₗᵢ
  let o : H := (finiteAffineOrigin H P : H)
  choose u hu hux using fun n : ℕ => exists_rotation_into hD m v hv (1/(n+1)) (by positivity)
  choose z hz hzo using fun n : ℕ => Metric.mem_closure_iff.mp (hD (u n o)) (1/(n+1)) (by positivity)
  let g (n : ℕ) : AffineIsometryGroup H :=
    (u n).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ H (z n-u n o))
  have hg (n : ℕ) (x : H) : (g n).apply x=(z n-u n o)+u n x := rfl
  have hmem (n : ℕ) : ∀ x ∈ P.val,(g n).apply x ∈ D := by
    intro x hx
    have h₁ : x-o ∈ P.val.direction :=
      P.val.vsub_mem_direction hx (finiteAffineOrigin H P).property
    have h₂ : u n (x-o) ∈ D := by
      have h₃ := congrArg (fun y : P.val.direction => (y:H)) (b.sum_repr ⟨x-o,h₁⟩)
      simp only [Submodule.coe_sum,Submodule.coe_smul] at h₃
      rw [← h₃,map_sum]
      refine D.sum_mem fun i _ => ?_
      rw [map_smul]
      exact D.smul_mem _ (hu n i)
    have h₄ : (g n).apply x=z n+u n (x-o) := by
      rw [hg,map_sub]
      abel
    rw [h₄]
    exact D.add_mem (hz n) h₂
  have hlim : Tendsto g atTop (𝓝 (1 : AffineIsometryGroup H)) := by
    rw [nhds_induced,tendsto_comap_iff,tendsto_pi_nhds]
    intro x
    change Tendsto (fun n => (g n).apply x) atTop (𝓝 x)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h₁ : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)*(‖x‖+1)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const (‖x‖+1)
      rwa [zero_mul] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h₁
    have h₂ : (g n).apply x-x=(z n-u n o)+(u n x-x) := by
      rw [hg]
      abel
    rw [h₂,mul_add,mul_one,add_comm (1/((n:ℝ)+1)*‖x‖)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hux n x))
    rw [← dist_eq_norm,dist_comm]
    exact (hzo n).le
  exact mem_closure_of_tendsto hlim (.of_forall hmem)

theorem dense_hilbertStageIncludes_of_dense {D : Submodule ℝ H} (hD : Dense (D : Set H)) :
    Dense (⋃ P : {P : FiniteAffineStage H // (P.val : Set H) ⊆ D},
      range (hilbertStageInclude H P.val)) := by
  let S := ⋃ P : {P : FiniteAffineStage H // (P.val : Set H) ⊆ D},range (hilbertStageInclude H P.val)
  let A := AffineIsometryGroup.data H
  have h₁ (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
      hilbertStageInclude H P f ∈ closure S := by
    have h := continuousAt_hilbertStage_orbit_one A AffineIsometryGroup.continuous_linear
      AffineIsometryGroup.continuous_cocycle P f
    have h₂ := mem_closure_image h (exists_isometry_into hD P)
    rw [show hilbertAlgebraAction A 1 (hilbertStageInclude H P f)=hilbertStageInclude H P f from
      (hilbertAlgebraAction A).one_apply _] at h₂
    refine closure_mono ?_ h₂
    rintro _ ⟨g,hg,rfl⟩
    change hilbertAlgebraAction A g (hilbertStageInclude H P f) ∈ S
    rw [hilbertAlgebraAction_stage]
    have hm : ((finiteAffineMove A g P).val : Set H) ⊆ D := by
      rintro y ⟨x,hx,rfl⟩
      change (AffineIsometryGroup.data H).linear g x+(AffineIsometryGroup.data H).cocycle g ∈ D
      rw [AffineIsometryGroup.data_linear_apply]
      change g.apply x-g.apply 0+g.apply 0 ∈ D
      rw [sub_add_cancel]
      exact hg x hx
    exact mem_iUnion.mpr ⟨⟨finiteAffineMove A g P,hm⟩,_,rfl⟩
  have h₂ : closure (⋃ P,range (hilbertStageInclude H P)) ⊆ closure S :=
    closure_minimal (iUnion_subset fun P => range_subset_iff.mpr (h₁ P)) isClosed_closure
  exact fun a => h₂ (dense_hilbertStageIncludes H a)

end Bost.Amenable.HigsonKasparov
