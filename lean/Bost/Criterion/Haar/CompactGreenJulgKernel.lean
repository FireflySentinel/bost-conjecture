module

public import Bost.Analytic.CrossedInvolution
public import Bost.Analytic.HilbertModuleComplete

public import Bost.LocallyCompact.HaarAssociativity
public import Bost.LocallyCompact.KasparovCycle
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open LocallyCompact MeasureTheory MeasureTheory.Measure

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] (α : IsometricAction 𝕜 G B) [α.StronglyContinuous]

def greenInvariantKernel (f : C(G,B)) : C(G × G,B) where
  toFun p := α p.1⁻¹ (f (p.1 * p.2⁻¹))
  continuous_toFun := α.continuous_uncurry.comp ((continuous_fst.inv).prodMk
    (f.continuous.comp (continuous_fst.mul continuous_snd.inv)))

@[simp] theorem greenInvariantKernel_apply (f : C(G,B)) (s t : G) :
    greenInvariantKernel α f (s,t) = α s⁻¹ (f (s*t⁻¹)) := rfl

theorem greenInvariantKernel_covariant (f : C(G,B)) (s t k : G) :
    greenInvariantKernel α f (s*k,t*k) = α k⁻¹ (greenInvariantKernel α f (s,t)) := by
  simp only [greenInvariantKernel_apply, mul_inv_rev, ← α.mul_apply]
  have h : s * k * (k⁻¹ * t⁻¹) = s*t⁻¹ := by group
  rw [h]

def greenRecoverCoefficient (K : C(G × G,B)) : C(G,B) where
  toFun t := α t (K (t,1))
  continuous_toFun := α.continuous_uncurry.comp
    (continuous_id.prodMk (K.continuous.comp (continuous_id.prodMk continuous_const)))

omit [IsTopologicalGroup G] in
@[simp] theorem greenRecoverCoefficient_apply (K : C(G × G,B)) (g : G) :
    greenRecoverCoefficient α K g = α g (K (g,1)) := rfl

theorem greenRecoverCoefficient_left (f : C(G,B)) :
    greenRecoverCoefficient α (greenInvariantKernel α f) = f := by
  apply ContinuousMap.ext
  intro g
  simp

theorem greenRecoverCoefficient_right (K : C(G × G,B))
    (hK : ∀ s t k : G, K (s*k,t*k) = α k⁻¹ (K (s,t))) :
    greenInvariantKernel α (greenRecoverCoefficient α K)=K := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  simp only [greenInvariantKernel_apply,greenRecoverCoefficient_apply,← α.mul_apply,
    inv_mul_cancel_left]
  simpa only [mul_assoc,inv_mul_cancel,mul_one,one_mul] using (hK (s*t⁻¹) 1 t).symm

def greenKernelEquiv : C(G,B) ≃ {K : C(G×G,B) // ∀ s t k : G, K (s*k,t*k) = α k⁻¹ (K (s,t))} where
  toFun f := ⟨greenInvariantKernel α f,greenInvariantKernel_covariant α f⟩
  invFun K := greenRecoverCoefficient α K.val
  left_inv := greenRecoverCoefficient_left α
  right_inv K := Subtype.ext (greenRecoverCoefficient_right α K.val K.property)

section Adjoint

variable [StarRing B] [α.PreservesStar]

theorem greenKernel_adjoint (f : C(G,B)) (s t : G) :
    α s⁻¹ (α (s*t⁻¹) (star (f (t*s⁻¹)))) = star (greenInvariantKernel α f (t,s)) := by
  rw [← α.mul_apply,inv_mul_cancel_left,greenInvariantKernel_apply,IsometricAction.PreservesStar.map_star]

end Adjoint

section Product

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace B]
    [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    (μ : Measure G) [IsHaarMeasure μ] [IsInvInvariant μ]

theorem greenKernel_convolution (f h : C(G,B)) (s t : G) :
    α s⁻¹ (∫ r, f r * α r (h (r⁻¹*(s*t⁻¹))) ∂μ) =
      ∫ z, greenInvariantKernel α f (s,z) * greenInvariantKernel α h (z,t) ∂μ := by
  let k := fun r : G => f r * α r (h (r⁻¹*(s*t⁻¹)))
  have hk : Continuous k := f.continuous.mul
    (α.continuous_uncurry.comp (continuous_id.prodMk
      (h.continuous.comp (continuous_inv.mul continuous_const))))
  have hI : Integrable k μ := hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L := (α.toContinuousLinearMap s⁻¹).restrictScalars ℝ
  change L (∫ r, k r ∂μ) = _
  rw [← L.integral_comp_comm hI]
  have h₁ := integral_mul_left_eq_self (μ := μ) (fun r => L (k r)) s
  have h₂ := integral_inv_eq_self (fun z => L (k (s*z))) μ
  refine h₁.symm.trans (h₂.symm.trans (integral_congr_ae (Filter.Eventually.of_forall ?_)))
  intro z
  change α s⁻¹ (f (s*z⁻¹) * α (s*z⁻¹) (h ((s*z⁻¹)⁻¹*(s*t⁻¹)))) =
    greenInvariantKernel α f (s,z) * greenInvariantKernel α h (z,t)
  have he : (s*z⁻¹)⁻¹*(s*t⁻¹) = z*t⁻¹ := by group
  rw [he,map_mul,← α.mul_apply,inv_mul_cancel_left,greenInvariantKernel_apply,greenInvariantKernel_apply]

end Product

section CrossedVectors

def greenCrossedVector (b : C(G,B)) : C(G,B) where
  toFun g := α g (b g)
  continuous_toFun := α.continuous_uncurry.comp (continuous_id.prodMk b.continuous)

def greenCrossedVectorEquiv : C(G,B) ≃ C(G,B) where
  toFun := greenCrossedVector α
  invFun b := ⟨fun g => α g⁻¹ (b g), α.continuous_uncurry.comp (continuous_inv.prodMk b.continuous)⟩
  left_inv b := ContinuousMap.ext fun g => by
    change α g⁻¹ (α g (b g)) = b g
    rw [← α.mul_apply,inv_mul_cancel,α.one_apply]
  right_inv b := ContinuousMap.ext fun g => by
    change α g (α g⁻¹ (b g)) = b g
    rw [← α.mul_apply,mul_inv_cancel,α.one_apply]

variable [StarRing B] [α.PreservesStar] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace B] [NormedSpace ℝ B] (μ : Measure G) [IsInvInvariant μ]

omit [CompactSpace G] [CompleteSpace B] in
theorem greenCrossedVector_inner (b d : C(G,B)) (g : G) :
    (∫ r, α r (star (greenCrossedVector α b r⁻¹)) *
        α r (greenCrossedVector α d (r⁻¹*g)) ∂μ) =
      ∫ t, star (b t) * α g (d (t*g)) ∂μ := by
  refine (integral_inv_eq_self _ μ).symm.trans ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  change α t⁻¹ (star (α (t⁻¹)⁻¹ (b (t⁻¹)⁻¹))) *
    α t⁻¹ (α ((t⁻¹)⁻¹*g) (d ((t⁻¹)⁻¹*g))) = star (b t) * α g (d (t*g))
  rw [inv_inv,← IsometricAction.PreservesStar.map_star,← α.mul_apply,
    inv_mul_cancel,α.one_apply,← α.mul_apply,inv_mul_cancel_left]

end CrossedVectors

section FixedSections

open Analytic

variable [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    (E : EquivariantHilbertModule α) [E.StronglyContinuous]

def greenFixedSection (x : E.hilbert.V) : C(G,E.hilbert.V) :=
  ⟨fun g => E.act g x, EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) x⟩

omit [IsTopologicalGroup G] [α.StronglyContinuous] [StarModule 𝕜 B] in
@[simp] theorem greenFixedSection_apply (x : E.hilbert.V) (g : G) :
    greenFixedSection α E x g = E.act g x := rfl

omit [IsTopologicalGroup G] [α.StronglyContinuous] [StarModule 𝕜 B] in
theorem greenFixedSection_fixed (x : E.hilbert.V) (g t : G) :
    E.act g (greenFixedSection α E x (g⁻¹*t)) = greenFixedSection α E x t := by
  rw [greenFixedSection_apply,greenFixedSection_apply,← E.act_mul,mul_inv_cancel_left]

def greenFixedSectionEquiv : E.hilbert.V ≃
    {f : C(G,E.hilbert.V) // ∀ g t, E.act g (f (g⁻¹*t)) = f t} where
  toFun x := ⟨greenFixedSection α E x,greenFixedSection_fixed α E x⟩
  invFun f := f.val 1
  left_inv x := E.act_one x
  right_inv f := Subtype.ext (ContinuousMap.ext fun t => by
    simpa only [greenFixedSection_apply,inv_mul_cancel] using f.property t t)

omit [TopologicalSpace G] [IsTopologicalGroup G] [α.StronglyContinuous] [StarModule 𝕜 B] [E.StronglyContinuous] in
theorem greenModuleKernel_inner (x y : E.hilbert.V) (b d : B) (s t : G) :
    E.hilbert.inner (E.hilbert.right b (E.act s⁻¹ x))
      (E.hilbert.right d (E.act t⁻¹ y)) =
      star b * α s⁻¹ (E.hilbert.inner x (E.act (s*t⁻¹) y)) * d := by
  rw [E.hilbert.inner_right,E.hilbert.inner_right_left]
  congr 2
  rw [E.act_mul,← E.act_inner,← E.act_mul,inv_mul_cancel,E.act_one]

variable [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [NormedSpace ℝ B] [CompleteSpace B]

omit [IsTopologicalGroup G] [α.StronglyContinuous] [StarModule 𝕜 B] in
theorem greenFixedSection_inner (x y : E.hilbert.V) (t : G) :
    (∫ s, α s⁻¹ (E.hilbert.inner (greenFixedSection α E x s)
      (greenFixedSection α E y (s*t))) ∂μ) = E.hilbert.inner x (E.act t y) := by
  have h (s : G) : α s⁻¹ (E.hilbert.inner (greenFixedSection α E x s)
      (greenFixedSection α E y (s*t))) = E.hilbert.inner x (E.act t y) := by
    simp only [greenFixedSection_apply,E.act_mul,E.act_inner,← α.mul_apply,inv_mul_cancel,α.one_apply]
  calc
    _ = ∫ _s : G, E.hilbert.inner x (E.act t y) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall h)
    _ = _ := by rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

end FixedSections

section TensorIntegral

open Analytic ContinuousLinearMap Filter Set

variable [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B]
  [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  (E : EquivariantHilbertModule α) [E.StronglyContinuous]
  [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasure μ]

def greenTensorSection (x : E.hilbert.V) (b : C(G,B)) : C(G,E.hilbert.V) where
  toFun t := E.hilbert.right (b t) (E.act t⁻¹ x)
  continuous_toFun := (E.hilbert.right.continuous.comp b.continuous).clm_apply
    ((EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) x).comp continuous_inv)

def greenTensorValue (x : E.hilbert.V) (b : C(G,B)) : E.hilbert.V :=
  ∫ t, greenTensorSection α E x b t ∂μ

def greenTensorValueLeft (b : C(G,B)) : E.hilbert.V →L[𝕜] E.hilbert.V :=
  ({ toFun := fun x => greenTensorValue α E μ x b
     map_add' x y := by
       have hi (z) : Integrable (greenTensorSection α E z b) μ :=
         (greenTensorSection α E z b).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
       rw [greenTensorValue,greenTensorValue,greenTensorValue,← integral_add (hi x) (hi y)]
       exact integral_congr_ae (ae_of_all _ fun t => by
         change E.hilbert.right (b t) (E.act t⁻¹ (x+y)) =
           E.hilbert.right (b t) (E.act t⁻¹ x) + E.hilbert.right (b t) (E.act t⁻¹ y)
         rw [map_add,map_add])
     map_smul' r x := by
       let : SMulCommClass ℝ 𝕜 E.hilbert.V := ⟨fun t z y => by
         rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) t (z • y),
           RCLike.real_smul_eq_coe_smul (K := 𝕜) t y,smul_comm]⟩
       rw [greenTensorValue,greenTensorValue,← integral_smul]
       exact integral_congr_ae (ae_of_all _ fun t => by
         change E.hilbert.right (b t) (E.act t⁻¹ (r • x)) = r • E.hilbert.right (b t) (E.act t⁻¹ x)
         rw [map_smul,map_smul]) } : E.hilbert.V →ₗ[𝕜] E.hilbert.V).mkContinuous
    (μ.real Set.univ * ‖b‖) (fun x => by
      change ‖∫ t, greenTensorSection α E x b t ∂μ‖ ≤ _
      calc
        _ ≤ ∫ _ : G, ‖b‖ * ‖x‖ ∂μ := norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun t => by
          change ‖E.hilbert.right (b t) (E.act t⁻¹ x)‖ ≤ ‖b‖ * ‖x‖
          exact (E.hilbert.right_bound _ _).trans (by
            rw [(E.act t⁻¹).norm_map]
            exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm t) (norm_nonneg _)))
        _ = _ := by rw [integral_const,smul_eq_mul,mul_assoc])

private def greenInnerLeft (y : E.hilbert.V) : E.hilbert.V →L[ℝ] B where
  toFun x := E.hilbert.inner x y
  map_add' x z := E.hilbert.inner_add_left x z y
  map_smul' r x := by
    rw [RingHom.id_apply,RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜),E.hilbert.inner_smul_left,
      RCLike.star_def,RCLike.conj_ofReal]
  cont := E.hilbert.continuous_inner_left y

omit [α.StronglyContinuous] in
theorem greenTensorValue_inner (x y : E.hilbert.V) (b d : C(G,B)) :
    E.hilbert.inner (greenTensorValue α E μ x b) (greenTensorValue α E μ y d) =
      ∫ s, ∫ t, star (b s) * α s⁻¹ (E.hilbert.inner x (E.act (s*t⁻¹) y)) * d t ∂μ ∂μ := by
  let u := greenTensorSection α E x b
  let v := greenTensorSection α E y d
  have hu : Integrable u μ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : Integrable v μ := v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ s, E.hilbert.inner (u s) (∫ t, v t ∂μ) ∂μ :=
      ((greenInnerLeft α E (∫ t, v t ∂μ)).integral_comp_comm hu).symm
    _ = ∫ s, ∫ t, E.hilbert.inner (u s) (v t) ∂μ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun s =>
        (((E.hilbert.innerCLM (u s)).restrictScalars ℝ).integral_comp_comm hv).symm)
    _ = _ := integral_congr_ae (Eventually.of_forall fun s =>
      integral_congr_ae (Eventually.of_forall fun t => greenModuleKernel_inner α E x y (b s) (d t) s t))

def greenRegularRightTranslate (g : G) (b : C(G,B)) : C(G,B) where
  toFun t := α g (b (t*g))
  continuous_toFun := (α.continuous g).comp (b.continuous.comp (continuous_id.mul continuous_const))

omit [α.StronglyContinuous] [StarModule 𝕜 B] [CompleteSpace B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] in
theorem greenTensorValue_equivariant [IsMulRightInvariant μ] (g : G) (x : E.hilbert.V) (b : C(G,B)) :
    E.act g (greenTensorValue α E μ x b) =
      greenTensorValue α E μ x (greenRegularRightTranslate α g b) := by
  let u := greenTensorSection α E x b
  let L := (E.act g).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hu : Integrable u μ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change L (∫ t, u t ∂μ) = _
  rw [← L.integral_comp_comm hu]
  refine (integral_mul_right_eq_self (μ := μ) (fun t => L (u t)) g).symm.trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change E.act g (E.hilbert.right (b (t*g)) (E.act (t*g)⁻¹ x)) =
    E.hilbert.right (α g (b (t*g))) (E.act t⁻¹ x)
  rw [E.act_right,← E.act_mul,mul_inv_rev,mul_inv_cancel_left]

omit [α.StronglyContinuous] [StarModule 𝕜 B] [CompleteSpace B] in
theorem greenTensorValue_right_mem_closure [T2Space G] [IsOpenPosMeasure μ] (x : E.hilbert.V) (a : B) :
    E.hilbert.right a x ∈ closure (range (greenTensorValue α E μ x)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let z := E.hilbert.right a x
  let w := greenTensorSection α E x (ContinuousMap.const G a)
  let O := {t : G | ‖w t-z‖ < ε/2}
  have hw : w 1 = z := by
    change E.hilbert.right a (E.act (1 : G)⁻¹ x) = E.hilbert.right a x
    rw [inv_one,E.act_one]
  have ho : IsOpen O := isOpen_lt (w.continuous.sub continuous_const).norm continuous_const
  have h1 : (1 : G) ∈ O := by simpa only [O,mem_ofPred_eq,hw,sub_self,norm_zero] using half_pos hε
  obtain ⟨f,hf,hf1,hf01⟩ := exists_tsupport_one_of_isOpen_isClosed ho
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)) isClosed_singleton
    (singleton_subset_iff.mpr h1)
  have hfI : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let c := ∫ t, f t ∂μ
  have hfOne := hf1 (mem_singleton (1 : G))
  change f 1 = 1 at hfOne
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero (x := (1 : G)) f.continuous hfI
    (fun t => (hf01 t).1) (by rw [hfOne]; exact one_ne_zero)
  let ψ : C(G,ℝ) := c⁻¹ • f
  have hψ : ∀ t, 0 ≤ ψ t := fun t => mul_nonneg (inv_nonneg.mpr hc.le) (hf01 t).1
  have hψI : Integrable ψ μ := ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψmass : (∫ t, ψ t ∂μ) = 1 := by
    change (∫ t, c⁻¹ • f t ∂μ) = 1
    rw [integral_smul,smul_eq_mul,inv_mul_cancel₀ hc.ne']
  have hψz : ∀ t ∉ O, ψ t = 0 := by
    intro t ht
    have hft : f t = 0 := by
      by_contra hn
      exact ht (hf (subset_closure hn))
    change c⁻¹ * f t = 0
    rw [hft,mul_zero]
  let b : C(G,B) := ⟨fun t => ψ t • a,ψ.continuous.smul continuous_const⟩
  refine ⟨greenTensorValue α E μ x b,⟨b,rfl⟩,?_⟩
  have hT : greenTensorValue α E μ x b = ∫ t, ψ t • w t ∂μ := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    change E.hilbert.right (ψ t • a) (E.act t⁻¹ x) = ψ t • E.hilbert.right a (E.act t⁻¹ x)
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜),map_smul,_root_.smul_apply,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hz : (∫ t, ψ t • z ∂μ) = z := by rw [integral_smul_const,hψmass,one_smul]
  have hwI : Integrable (fun t => ψ t • w t) μ :=
    (ψ.continuous.smul w.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzI : Integrable (fun t => ψ t • z) μ := hψI.smul_const z
  have hbound : ∀ t, ‖ψ t • (w t-z)‖ ≤ ψ t * (ε/2) := by
    intro t
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hψ t)]
    by_cases ht : t ∈ O
    · exact mul_le_mul_of_nonneg_left (le_of_lt ht) (hψ t)
    · rw [hψz t ht,zero_mul,zero_mul]
  rw [dist_comm,dist_eq_norm]
  calc
    _ = ‖(∫ t, ψ t • w t ∂μ) - (∫ t, ψ t • z ∂μ)‖ := congrArg norm (congrArg₂ (· - ·) hT hz.symm)
    _ = ‖∫ t, ψ t • (w t-z) ∂μ‖ := by simp only [smul_sub,integral_sub hwI hzI]
    _ ≤ ∫ t, ψ t * (ε/2) ∂μ := norm_integral_le_of_norm_le (hψI.mul_const _) (Eventually.of_forall hbound)
    _ = ε/2 := by rw [integral_mul_const,hψmass,one_mul]
    _ < ε := half_lt_self hε

omit [α.StronglyContinuous] [StarModule 𝕜 B] [CompleteSpace B] in
theorem greenTensorValue_denseSpan [T2Space G] [IsOpenPosMeasure μ]
    (hE : E.hilbert.CountablyGenerated) : Dense
      (Submodule.span 𝕜 (range fun p : E.hilbert.V × C(G,B) => greenTensorValue α E μ p.1 p.2) : Set E.hilbert.V) := by
  obtain ⟨x,hx⟩ := hE
  let S := Submodule.span 𝕜 (range fun p : E.hilbert.V × C(G,B) => greenTensorValue α E μ p.1 p.2)
  have hr (n : ℕ) (b : B) : E.hilbert.right b (x n) ∈ S.topologicalClosure := by
    apply closure_mono _ (greenTensorValue_right_mem_closure α E μ (x n) b)
    rintro _ ⟨f,rfl⟩
    exact Submodule.subset_span ⟨(x n,f),rfl⟩
  have hspan : Submodule.span 𝕜 {z | ∃ n b, E.hilbert.right b (x n)=z} ≤ S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,b,rfl⟩
    exact hr n b
  exact fun y => closure_minimal hspan S.isClosed_topologicalClosure (hx y)

variable [IsMulLeftInvariant μ] [IsInvInvariant μ]

omit [StarModule 𝕜 B] in
omit [α.StronglyContinuous] [CompleteSpace B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] in
theorem greenAverageSection_value (b : C(G,E.hilbert.V)) (t : G) :
    (∫ g, E.act g (b (g⁻¹*t)) ∂μ) = E.act t (∫ h, E.act h⁻¹ (b h) ∂μ) := by
  let f := fun g : G => E.act g (b (g⁻¹*t))
  let L := (E.act t).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hI : Integrable (fun h : G => E.act h⁻¹ (b h)) μ :=
    (E.continuous_act.comp (continuous_inv.prodMk b.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ g, f g ∂μ) = L (∫ h, E.act h⁻¹ (b h) ∂μ)
  rw [← L.integral_comp_comm hI]
  refine (integral_mul_left_eq_self (μ := μ) f t).symm.trans
    ((integral_inv_eq_self (fun g => f (t*g)) μ).symm.trans ?_)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro g
  change E.act (t*g⁻¹) (b ((t*g⁻¹)⁻¹*t)) = E.act t (E.act g⁻¹ (b g))
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,E.act_mul]

end TensorIntegral

end Bost.Criterion.Haar
