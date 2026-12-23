module

public import Bost.LocallyCompact.HaarCrossedProduct
public import Bost.LocallyCompact.HaarModular
public import Mathlib.Tactic.Group

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A]

def cornerTranslate (s t : G) : G ≃ᵐ G :=
  (MeasurableEquiv.mulLeft s).trans (MeasurableEquiv.mulRight t⁻¹)

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] in
@[simp] theorem cornerTranslate_apply (s t g : G) : cornerTranslate s t g = s * g * t⁻¹ := rfl

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] in
@[simp] theorem cornerTranslate_symm_apply (s t g : G) :
    (cornerTranslate s t).symm g = s⁻¹ * g * t := by
  change s⁻¹ * (g * (t⁻¹)⁻¹) = s⁻¹ * g * t
  rw [inv_inv, mul_assoc]

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularCharacter_ne_zero (g : G) : modularCharacter g ≠ 0 := by
  intro h
  have hm := (modularCharacter (G := G)).map_mul g g⁻¹
  rw [mul_inv_cancel, map_one, h, zero_mul] at hm
  exact one_ne_zero hm

variable (α : IsometricAction 𝕜 G A) (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegular]

omit [SecondCountableTopology G] [T2Space G] in
theorem map_cornerTranslate (s t : G) :
    μ.map (cornerTranslate s t) = modularCharacter t⁻¹ • μ := by
  change map ((fun x => x * t⁻¹) ∘ (fun x => s * x)) μ = _
  rw [← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
    (measurePreserving_mul_left μ s).map_eq]
  exact map_right_mul_eq_modularCharacterFun_smul μ t⁻¹

omit [SecondCountableTopology G] [T2Space G] in
theorem quasiMeasurePreserving_cornerTranslate (s t : G) :
    QuasiMeasurePreserving (cornerTranslate s t) μ μ := by
  refine ⟨(cornerTranslate s t).measurable, ?_⟩
  rw [map_cornerTranslate]
  exact Measure.smul_absolutelyContinuous

omit [SecondCountableTopology G] [T2Space G] in
theorem quasiMeasurePreserving_cornerTranslate_symm (s t : G) :
    QuasiMeasurePreserving (cornerTranslate s t).symm μ μ := by
  have he : ⇑(cornerTranslate s t).symm = ⇑(cornerTranslate s⁻¹ t⁻¹) := by
    funext g
    simp
  rw [he]
  exact quasiMeasurePreserving_cornerTranslate μ _ _

def cornerDensity (s t : G) (f : G → A) (g : G) : A :=
  (modularCharacter t⁻¹ : ℝ) • α s (f ((cornerTranslate s t).symm g))

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [SecondCountableTopology G] [T2Space G] in
theorem integrable_cornerDensity (s t : G) {f : G → A} (hf : Integrable f μ) :
    Integrable (cornerDensity α s t f) μ := by
  have hf' : Integrable (fun g => α s (f g)) μ := hf.mono
    ((α.continuous s).comp_aestronglyMeasurable hf.1) (ae_of_all _ fun g => (α.norm_apply s (f g)).le)
  have hmap := (cornerTranslate s t).measurableEmbedding.integrable_map_iff.mpr
    (show Integrable ((fun g => α s (f ((cornerTranslate s t).symm g))) ∘ cornerTranslate s t) μ from by
      simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hf')
  rw [map_cornerTranslate] at hmap
  have hscale : Integrable (fun g => α s (f ((cornerTranslate s t).symm g))) μ :=
    (integrable_smul_measure (μ := μ) (c := (modularCharacter t⁻¹ : ℝ≥0∞))
      (by exact_mod_cast modularCharacter_ne_zero t⁻¹) ENNReal.coe_ne_top).mp hmap
  exact hscale.smul (modularCharacter t⁻¹ : ℝ)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [SecondCountableTopology G] [T2Space G] in
theorem setIntegral_cornerDensity (s t : G) (f : G → A) {E : Set G} (hE : MeasurableSet E) :
    (∫ g in E, cornerDensity α s t f g ∂μ) =
      ∫ x in (cornerTranslate s t) ⁻¹' E, α s (f x) ∂μ := by
  let e := cornerTranslate s t
  let F : G → A := fun g => α s (f (e.symm g))
  rw [← integral_indicator hE, ← integral_indicator (e.measurable hE)]
  have he : E.indicator (cornerDensity α s t f) =
      fun g => (modularCharacter t⁻¹ : ℝ) • E.indicator F g := by
    funext g
    by_cases hg : g ∈ E <;> simp [hg, cornerDensity, F, e]
  rw [he, integral_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← map_cornerTranslate]
  rw [e.measurableEmbedding.integral_map]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change E.indicator F (e x) = (e ⁻¹' E).indicator (fun y => α s (f y)) x
  by_cases hx : e x ∈ E
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ e ⁻¹' E from hx)]
    simp only [F, MeasurableEquiv.symm_apply_apply]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ e ⁻¹' E from hx)]

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [SecondCountableTopology G] [T2Space G] in
theorem integral_norm_cornerDensity (s t : G) (f : G → A) :
    (∫ g, ‖cornerDensity α s t f g‖ ∂μ) = ∫ g, ‖f g‖ ∂μ := by
  let e := cornerTranslate s t
  have he (g : G) : ‖cornerDensity α s t f g‖ =
      (modularCharacter t⁻¹ : ℝ) • ‖f (e.symm g)‖ := by
    rw [cornerDensity, norm_smul, α.norm_apply, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    rfl
  simp only [he]
  rw [integral_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← map_cornerTranslate]
  rw [e.measurableEmbedding.integral_map]
  simp only [MeasurableEquiv.symm_apply_apply]

omit [SecondCountableTopology G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem cornerDensity_congr (s t : G) {f k : G → A} (h : f =ᵐ[μ] k) :
    cornerDensity α s t f =ᵐ[μ] cornerDensity α s t k := by
  filter_upwards [(quasiMeasurePreserving_cornerTranslate_symm μ s t).ae h] with g hfg
  simp only [cornerDensity, hfg]

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [SecondCountableTopology G] [T2Space G] in
@[simp] theorem cornerDensity_one (f : G → A) : cornerDensity α 1 1 f = f := by
  funext h
  simp [cornerDensity]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [SecondCountableTopology G] [T2Space G] in
theorem cornerDensity_comp (s t u v : G) (f : G → A) :
    cornerDensity α s t (cornerDensity α u v f) = cornerDensity α (s*u) (t*v) f := by
  funext h
  have hm (g : G) (a : ℝ) (x : A) : α g (a • x) = a • α g x :=
    ((α.toContinuousLinearMap g).restrictScalars ℝ).map_smul a x
  simp only [cornerDensity, cornerTranslate_symm_apply, hm, ← α.mul_apply, smul_smul, mul_inv_rev,
    map_mul, NNReal.coe_mul]
  rw [mul_comm (modularCharacter t⁻¹ : ℝ) (modularCharacter v⁻¹ : ℝ)]
  congr 2
  group

variable [α.StronglyContinuous] [SFinite μ]

omit [T2Space G] in
theorem convolution_cornerDensity (s t r : G) {f k : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ) :
    twistedConvolution α μ (cornerDensity α s t f) (cornerDensity α t r k) =ᵐ[μ]
      cornerDensity α s r (twistedConvolution α μ f k) := by
  have hg := (integrable_convolutionKernel α μ hf hk).prod_left_ae
  filter_upwards [(quasiMeasurePreserving_cornerTranslate_symm μ s r).ae hg] with h hh
  let e := cornerTranslate s t
  let K := fun y => convolutionKernel α (cornerDensity α s t f) (cornerDensity α t r k) (y,h)
  let J := fun x => convolutionKernel α f k (x,(cornerTranslate s r).symm h)
  let T : ℝ := modularCharacter t⁻¹
  let R : ℝ := modularCharacter r⁻¹
  have hT : T ≠ 0 := by
    dsimp only [T]
    exact_mod_cast modularCharacter_ne_zero t⁻¹
  have hm (g : G) (a : ℝ) (x : A) : α g (a • x) = a • α g x :=
    ((α.toContinuousLinearMap g).restrictScalars ℝ).map_smul a x
  have hK (x : G) : K (e x) = T • R • α s (J x) := by
    have harg : (cornerTranslate t r).symm ((e x)⁻¹ * h) = x⁻¹ * (cornerTranslate s r).symm h := by
      simp only [e, cornerTranslate_apply, cornerTranslate_symm_apply]
      group
    have hact : e x * t = s * x := by simp [e, mul_assoc]
    dsimp only [K, J, convolutionKernel, productKernel, cornerDensity, Prod.fst, Prod.snd]
    rw [MeasurableEquiv.symm_apply_apply, harg, hm, ← α.mul_apply, hact, α.mul_apply,
      smul_mul_assoc, mul_smul_comm, ← map_mul]
  apply smul_right_injective A hT
  change T • (∫ y, K y ∂μ) = T • R • α s (∫ x, J x ∂μ)
  calc
    _ = ∫ y, K y ∂μ.map e := by
      rw [show μ.map e = modularCharacter t⁻¹ • μ from map_cornerTranslate μ s t,
        integral_smul_nnreal_measure, NNReal.smul_def]
    _ = ∫ x, K (e x) ∂μ := e.measurableEmbedding.integral_map K
    _ = _ := by
      simp only [hK, integral_smul]
      exact congrArg (fun a => T • R • a) ((α.toContinuousLinearMap s).integral_comp_comm hh)

namespace HaarCrossedProduct

def changeFrame (s t : G) (f : HaarCrossedProduct α μ) : HaarCrossedProduct α μ :=
  ofIntegrable _ (integrable_cornerDensity α μ s t f.integrable)

omit [SecondCountableTopology G] [T2Space G] in
omit [α.StronglyContinuous] [SFinite μ] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_changeFrame (s t : G) (f : HaarCrossedProduct α μ) :
    changeFrame α μ s t f =ᵐ[μ] cornerDensity α s t f := coe_ofIntegrable _ _

omit [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem norm_changeFrame (s t : G) (f : HaarCrossedProduct α μ) :
    ‖changeFrame α μ s t f‖ = ‖f‖ := by
  rw [norm_eq, norm_eq f, ← integral_norm_cornerDensity α μ s t f]
  exact integral_congr_ae ((coe_changeFrame α μ s t f).mono fun _ h => congrArg norm h)

omit [SecondCountableTopology G] [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
omit [α.StronglyContinuous] [SFinite μ] in
@[simp] theorem changeFrame_one (f : HaarCrossedProduct α μ) : changeFrame α μ 1 1 f = f := by
  apply ext
  simpa using coe_changeFrame α μ 1 1 f

omit [SecondCountableTopology G] [T2Space G] in
omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
omit [α.StronglyContinuous] [SFinite μ] in
theorem changeFrame_comp (s t u v : G) (f : HaarCrossedProduct α μ) :
    changeFrame α μ s t (changeFrame α μ u v f) = changeFrame α μ (s*u) (t*v) f := by
  apply ext
  have he := (coe_changeFrame α μ s t _).trans (cornerDensity_congr α μ s t (coe_changeFrame α μ u v f))
  rw [cornerDensity_comp] at he
  exact he.trans (coe_changeFrame α μ (s*u) (t*v) f).symm

omit [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem changeFrame_add (s t : G) (f k : HaarCrossedProduct α μ) :
    changeFrame α μ s t (f+k) = changeFrame α μ s t f + changeFrame α μ s t k := by
  apply ext
  filter_upwards [coe_changeFrame α μ s t (f+k), coe_changeFrame α μ s t f, coe_changeFrame α μ s t k,
    coe_add (changeFrame α μ s t f) (changeFrame α μ s t k),
    (quasiMeasurePreserving_cornerTranslate_symm μ s t).ae (coe_add f k)] with h hab ha hb hs hh
  rw [hab, hs]
  simp only [Pi.add_apply, cornerDensity, hh, map_add, smul_add] at *
  rw [ha, hb]

omit [T2Space G] in
theorem changeFrame_smul (s t : G) (c : 𝕜) (f : HaarCrossedProduct α μ) :
    changeFrame α μ s t (c • f) = c • changeFrame α μ s t f := by
  apply ext
  filter_upwards [coe_changeFrame α μ s t (c • f), coe_changeFrame α μ s t f,
    coe_smul c (changeFrame α μ s t f),
    (quasiMeasurePreserving_cornerTranslate_symm μ s t).ae (coe_smul c f)] with h hab hf hs hh
  rw [hab, hs]
  simp only [Pi.smul_apply, cornerDensity, hh, α.map_smul] at *
  rw [hf, smul_comm]

def changeFrameEquiv (s t : G) : HaarCrossedProduct α μ ≃ₗᵢ[𝕜] HaarCrossedProduct α μ where
  toFun := changeFrame α μ s t
  invFun := changeFrame α μ s⁻¹ t⁻¹
  left_inv f := by rw [changeFrame_comp, inv_mul_cancel, inv_mul_cancel, changeFrame_one]
  right_inv f := by rw [changeFrame_comp, mul_inv_cancel, mul_inv_cancel, changeFrame_one]
  map_add' := changeFrame_add α μ s t
  map_smul' := changeFrame_smul α μ s t
  norm_map' := norm_changeFrame α μ s t

omit [T2Space G] in
theorem changeFrame_mul (s t r : G) (f k : HaarCrossedProduct α μ) :
    changeFrame α μ s t f * changeFrame α μ t r k = changeFrame α μ s r (f * k) := by
  apply ext
  calc
    _ =ᵐ[μ] twistedConvolution α μ (cornerDensity α s t f) (cornerDensity α t r k) :=
      (coe_mul _ _).trans (twistedConvolution_congr α μ (coe_changeFrame α μ s t f) (coe_changeFrame α μ t r k))
    _ =ᵐ[μ] cornerDensity α s r (twistedConvolution α μ f k) :=
      convolution_cornerDensity α μ s t r f.integrable k.integrable
    _ =ᵐ[μ] _ := ((coe_changeFrame α μ s r (f * k)).trans
      (cornerDensity_congr α μ s r (coe_mul f k))).symm

end HaarCrossedProduct
end Bost.LocallyCompact
