module

public import Bost.Lafforgue.Descent.Doubling
public import Bost.LocallyCompact.HaarWeightedCycle
public import Bost.LocallyCompact.HaarRegularPairCoordinate
public import Bost.LocallyCompact.HaarWeightedK
public import Bost.Analytic.NonUnitalKFunctoriality
public import Bost.Lafforgue.Descent.HaarNaturality
public import Bost.LocallyCompact.HaarWeightedPath

@[expose] public section

noncomputable section
open scoped Topology
open MeasureTheory MeasureTheory.Measure Filter WithLp ContinuousLinearMap Bost.Analytic
  Bost.Analytic.BanachPair Bost.LocallyCompact Bost.LocallyCompact.WeightedPairedCovariance Bost.TopK Bost.Spec

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

universe u w

variable {G : Type u} {A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [CompleteSpace B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} [α.StronglyContinuous]
  [β.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ] {L : ContinuousLength G}

def sourceLength (L : ContinuousLength G) : ContinuousLength G :=
  ContinuousLength.zero.add (L.scale 3 (by norm_num))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem sourceLength_le (L : ContinuousLength G) (g : G) :
    (ContinuousLength.zero : ContinuousLength G) g ≤ sourceLength L g := by
  change (0 : ℝ) ≤ 0 + 3 * L g
  exact add_nonneg le_rfl (mul_nonneg (by norm_num) (L.nonneg g))

omit [T2Space G] in
theorem continuous_weightInclusion {L M : ContinuousLength G} (hle : ∀ g, L g ≤ M g) :
    Continuous (WeightedHaarCrossedProduct.weightInclusion (α := β) (μ := μ) hle) := by
  let f := WeightedHaarCrossedProduct.weightInclusion (α := β) (μ := μ) hle
  let f' : WeightedHaarCrossedProduct β μ M →ₗ[ℂ] WeightedHaarCrossedProduct β μ L :=
    { toFun := f, map_add' := f.map_add, map_smul' := f.map_smul }
  exact (f'.mkContinuous 1 fun x => by
    rw [one_mul]
    exact WeightedHaarCrossedProduct.weightInclusion_norm_le hle x).continuous

local instance realSpaceOfComplex (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

local instance realTowerOfComplex (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local instance realMulTowerOfComplex (V : Type*) [NonUnitalNormedRing V] [NormedSpace ℂ V]
    [IsScalarTower ℂ V V] : IsScalarTower ℝ V V where
  smul_assoc r b c := by
    change ((r : ℂ) • b) * c = (r : ℂ) • (b * c)
    exact smul_mul_assoc _ _ _

local instance realMulCommOfComplex (V : Type*) [NonUnitalNormedRing V] [NormedSpace ℂ V]
    [SMulCommClass ℂ V V] : SMulCommClass ℝ V V where
  smul_comm r b c := by
    change (r : ℂ) • (b * c) = b * ((r : ℂ) • c)
    exact (mul_smul_comm _ _ _).symm

def BanachCycle.desc (x : BanachCycle.{w} α β L) :
    DescCycle.{max u w} (WeightedHaarCrossedProduct α μ (sourceLength L))
      (WeightedHaarCrossedProduct β μ ContinuousLength.zero) := by
  letI : CompleteSpace x.E.compactOperators := x.E.isClosed_compactOperators.completeSpace_coe
  let M : ContinuousLength G := ContinuousLength.zero
  let D := haarDescendedBanachPair β μ M x.E
  let hle : ∀ g, (M.add L) g ≤ sourceLength L g := haarCommutatorLength_le (L := L) M
  let inc : WeightedHaarCrossedProduct α μ (sourceLength L) →ₙₐ[ℂ]
      WeightedHaarCrossedProduct α μ (M.add L) :=
    WeightedHaarCrossedProduct.weightInclusion (α := α) (μ := μ) hle
  let incL : WeightedHaarCrossedProduct α μ (sourceLength L) →L[ℂ]
      WeightedHaarCrossedProduct α μ (M.add L) :=
    LinearMap.mkContinuous
      { toFun := inc, map_add' := inc.map_add, map_smul' := inc.map_smul } 1
      (fun a => by rw [one_mul]; exact WeightedHaarCrossedProduct.weightInclusion_norm_le hle a)
  let rep0 : WeightedHaarCrossedProduct α μ (M.add L) →L[ℂ] D.Operator :=
    (x.cov.haarSourceLeftKernel.convolution μ M).flip.prod
      (x.cov.right.haarActionKernel.convolution μ M)
  let H := haarDescendedBanachOperator β μ M x.E
  have hcomp (T S : x.E.Operator) : H (composeOperator T S) =
      composeOperator (H T) (H S) := haarDescendedBanachOperator_compose β μ M x.E T S
  have hid : H (operatorId x.E) = operatorId D :=
    haarDescendedBanachOperator_id β μ M x.E
  have hsub (T S : x.E.Operator) : H (T - S) = H T - H S :=
    haarDescendedBanachOperator_sub β μ M x.E T S
  have hz : H 0 = 0 := by
    have h := hsub x.op x.op
    simpa using h
  have hneg (T : x.E.Operator) : H (-T) = -H T := by
    have h := hsub 0 T
    simpa only [zero_sub, hz] using h
  have hl (g : G) (z : x.E.Left) :
      x.grading.1 (x.cov.group.leftAction.action g z) =
        x.cov.group.leftAction.action g (x.grading.1 z) := by
    have hinv : x.cov.group.leftAction.action g⁻¹ (x.cov.group.leftAction.action g z) = z := by
      change (x.cov.group.leftAction.action g⁻¹ * x.cov.group.leftAction.action g) z = z
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have he := congrArg (fun T : x.E.Operator => T.1 (x.cov.group.leftAction.action g z)) (x.grading_translate g)
    rw [WeightedBanachPairAction.translate_left, hinv] at he
    exact he.symm
  have hr (g : G) (z : x.E.Right) :
      x.grading.2 (x.cov.group.rightAction.action g z) =
        x.cov.group.rightAction.action g (x.grading.2 z) := by
    have hinv : x.cov.group.rightAction.action g⁻¹ (x.cov.group.rightAction.action g z) = z := by
      change (x.cov.group.rightAction.action g⁻¹ * x.cov.group.rightAction.action g) z = z
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have he := congrArg (fun T : x.E.Operator => T.2 (x.cov.group.rightAction.action g z)) (x.grading_translate g)
    rw [WeightedBanachPairAction.translate_right, hinv] at he
    exact he.symm
  exact
    { Z := D
      rep := rep0.comp incL
      rep_module := fun a => x.cov.haarPairedRepresentation_isModuleOperator μ M (inc a)
      rep_mul := fun a b => by
        change x.cov.haarPairedRepresentation μ M (inc (a * b)) =
          composeOperator (x.cov.haarPairedRepresentation μ M (inc a))
            (x.cov.haarPairedRepresentation μ M (inc b))
        rw [show inc (a * b) = inc a * inc b from map_mul inc a b]
        exact Prod.ext (x.cov.haarPairedRepresentation_mul_left μ M _ _)
          (x.cov.haarPairedRepresentation_mul_right μ M _ _)
      grading := H x.grading
      grading_module := haarDescendedBanachOperator_isModuleOperator β μ M x.E x.grading_module
      grading_sq := (hcomp _ _).symm.trans ((congrArg H x.grading_sq).trans hid)
      grading_rep := fun a => x.cov.haarCommute_of_invariant μ M x.grading x.grading_source hl hr (inc a)
      op := H x.op
      op_module := haarDescendedBanachOperator_isModuleOperator β μ M x.E x.op_module
      op_odd := by rw [← hcomp, ← hcomp, x.op_odd, hneg]
      commutator := fun a => x.cov.haarPairedCommutator_mem_compact μ M x.defects a
      square := fun a => x.cov.haarSquareDefect_mem_compact μ M x.op x.square (inc a) }



section DescHom

variable {B₂ : Type*} [NonUnitalNormedRing B₂] [NormedSpace ℂ B₂] [IsScalarTower ℂ B₂ B₂]
  [SMulCommClass ℂ B₂ B₂] [CompleteSpace B₂]
  {β₂ : IsometricAction ℂ G B₂} [β₂.StronglyContinuous]

def BanachCycle.descHom (x : BanachCycle.{w} α β L) (y : BanachCycle.{w} α β₂ L)
    (θ : B →ₙₐ[ℂ] B₂) (hθ : Continuous θ) (hs : Function.Surjective θ)
    (he : ∀ g b, θ (β g b) = β₂ g (θ b))
    (f : x.E.Left →L[ℂ] y.E.Left) (g : x.E.Right →L[ℂ] y.E.Right) (hg : Function.Surjective g)
    (hcoeff : ∀ b z, g (x.E.right b z) = y.E.right (θ b) (g z))
    (hpair : ∀ ξ z, y.E.pairing (f ξ) (g z) = θ (x.E.pairing ξ z))
    (hgroup : ∀ r z, g (x.cov.group.rightAction.action r z) = y.cov.group.rightAction.action r (g z))
    (hrep : ∀ b z, g (x.cov.right.representation b z) = y.cov.right.representation b (g z))
    (hgrade : ∀ z, g (x.grading.2 z) = y.grading.2 (g z))
    (hop : ∀ z, g (x.op.2 z) = y.op.2 (g z)) : (x.desc μ).Hom (y.desc μ) := by
  let M : ContinuousLength G := ContinuousLength.zero
  let Θ := WeightedHaarCrossedProduct.mapCoefficients (α := β) (β := β₂) (μ := μ) (L := M) θ hθ he
  let F := WeightedHaarCrossedProduct.coefficientLinearMap θ hθ
  let inc := WeightedHaarCrossedProduct.weightInclusion (α := α) (μ := μ) (haarCommutatorLength_le (L := L) M)
  refine
    { θ := Θ
      continuous_θ := WeightedHaarCrossedProduct.continuous_mapCoefficients θ hθ he
      surjective_θ := compLpL_one_surjective μ F hs
      left := f.compLpL 1 μ
      right := g.compLpL 1 μ
      right_surjective := compLpL_one_surjective μ g hg
      right_coeff := ?_
      pairing := ?_
      right_rep := ?_
      right_grading := ?_
      right_op := ?_ }
  · intro b z
    change g.compLpL 1 μ ((haarRightKernel β x.E).convolution μ M z b) =
      (haarRightKernel β₂ y.E).convolution μ M (g.compLpL 1 μ z) (F.compLpL 1 μ b)
    apply convolution_map μ M _ _ g F g
    intro r s v b
    change g (x.E.right (β r b) v) = y.E.right (β₂ r (θ b)) (g v)
    rw [hcoeff, he]
  · intro ξ z
    change (haarPairKernel β₂ y.E).convolution μ M (f.compLpL 1 μ ξ) (g.compLpL 1 μ z) =
      F.compLpL 1 μ ((haarPairKernel β x.E).convolution μ M ξ z)
    symm
    apply convolution_map μ M _ _ f g F
    intro r s u v
    change θ (β r (x.E.pairing u v)) = β₂ r (y.E.pairing (f u) (g v))
    rw [he, hpair]
  · intro b z
    change g.compLpL 1 μ (x.cov.right.haarActionKernel.convolution μ M (inc b) z) =
      y.cov.right.haarActionKernel.convolution μ M (inc b) (g.compLpL 1 μ z)
    have h := convolution_map μ M x.cov.right.haarActionKernel y.cov.right.haarActionKernel
      (ContinuousLinearMap.id ℂ A) g g (fun r s a z => by
        change g ((L.weight r)⁻¹ • x.cov.right.representation a (x.cov.right.action.action r z)) =
          (L.weight r)⁻¹ • y.cov.right.representation a (y.cov.right.action.action r (g z))
        rw [x.cov.right_group, y.cov.right_group, map_smul_of_tower g, hrep, hgroup]) (inc b) z
    rw [compLpL_id_apply] at h
    exact h
  · exact compLpL_intertwine μ g _ _ hgrade
  · exact compLpL_intertwine μ g _ _ hop

end DescHom


section HaarEvaluation

local notation "I" => unitInterval

def haarEvaluation (t : I) : WeightedHaarCrossedProduct (sectionAction (J := I) β) μ ContinuousLength.zero →ₙₐ[ℂ]
    WeightedHaarCrossedProduct β μ ContinuousLength.zero :=
  WeightedHaarCrossedProduct.pathEvaluationAt t

omit [T2Space G] in
theorem continuous_haarEvaluation (t : I) : Continuous (haarEvaluation (β := β) μ t) :=
  WeightedHaarCrossedProduct.continuous_pathEvaluationAt.comp (continuous_const.prodMk continuous_id)

omit [T2Space G] in
theorem joint_haarEvaluation : Continuous fun z : I × WeightedHaarCrossedProduct (sectionAction (J := I) β) μ ContinuousLength.zero =>
    haarEvaluation (β := β) μ z.1 z.2 := WeightedHaarCrossedProduct.continuous_pathEvaluationAt

def BanachCycle.Evaluation.descHom {z : BanachCycle.{w} α (sectionAction (J := I) β) L} {t : I}
    {x : BanachCycle.{w} α β L} (h : z.Evaluation t x) : (z.desc μ).Hom (x.desc μ) :=
  z.descHom μ x (WeightedHaarCrossedProduct.pathEvalAlgHom t)
    (WeightedHaarCrossedProduct.continuous_pathEvalFamily.comp (continuous_const.prodMk continuous_id))
    (fun b => ⟨ContinuousMap.const I b, rfl⟩) (fun _ _ => rfl)
    h.left h.right h.right_surjective h.right_coeff h.pairing h.right_group h.right_source h.right_grading h.right_op

end HaarEvaluation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℤ} {a : ℕ}

theorem BanachCycle.desc_sigma_iso {x y : BanachCycle.{w} α β L} (i : x.Iso y)
    (p : Cubes (BanachUnitization ℂ (WeightedHaarCrossedProduct α μ (sourceLength L))) ι
      (axis ℂ j (a+1))) :
    (x.desc μ).sigma p = (y.desc μ).sigma p := by
  let d := x.descHom μ y (NonUnitalAlgHom.id ℂ B) continuous_id Function.surjective_id
    (fun _ _ => rfl) i.left.toContinuousLinearMap i.right.toContinuousLinearMap i.right.surjective
    i.right_coeff i.pairing i.right_group i.right_source i.right_grading i.right_op
  have hθ : d.θ = NonUnitalAlgHom.id ℂ _ := by
    apply NonUnitalAlgHom.ext
    intro b
    change (ContinuousLinearMap.id ℂ B).compLpL 1 μ b = b
    exact compLpL_id_apply μ b
  have he : unitizedComparisonContinuous d.θ d.continuous_θ = ContinuousAlgHom.id ℂ _ := by
    apply ContinuousAlgHom.ext
    intro z
    apply ofLp_injective 1
    change ofLp (unitizedComparison d.θ z) = ofLp z
    rw [unitizedComparison_apply, hθ]
    rfl
  have h := d.map_sigma p
  rw [he, TopK.map_id, AddMonoidHom.id_apply] at h
  exact h

theorem BanachCycle.desc_sigma_homotopy {x y : BanachCycle.{w} α β L} (h : BanachHomotopy x y)
    (p : Cubes (BanachUnitization ℂ (WeightedHaarCrossedProduct α μ (sourceLength L))) ι
      (axis ℂ j (a+1))) :
    (x.desc μ).sigma p = (y.desc μ).sigma p := by
  let Φ (t : unitInterval) := unitizedComparisonContinuous (haarEvaluation (β := β) μ t) (continuous_haarEvaluation μ t)
  have hΦ : Continuous fun z : unitInterval × _ => Φ z.1 z.2 :=
    continuous_unitizedComparison_family (haarEvaluation (β := β) μ) (joint_haarEvaluation μ)
  have he := ((h.path.desc μ).problem p).map_cls_homotopy Φ hΦ
  exact (h.start.descHom μ |>.map_sigma p).symm.trans (he.trans (h.finish.descHom μ |>.map_sigma p))

theorem BanachCycle.desc_sigma_zero
    (p : Cubes (BanachUnitization ℂ (WeightedHaarCrossedProduct α μ (sourceLength L))) ι
      (axis ℂ j (a+1))) :
    ((BanachCycle.zero.{w} α β L).desc μ).sigma p = 0 := by
  have : Subsingleton (BanachCycle.zero.{w} α β L).E.Left := zeroPair_left_subsingleton
  have : Subsingleton (BanachCycle.zero.{w} α β L).E.Right := zeroPair_right_subsingleton
  let c := (BanachCycle.zero.{w} α β L).desc μ
  change (c.problem p).cls = 0
  apply IndexProblem.cls_zero
  intro x
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro z
    apply PiLp.ext
    intro i
    apply MeasureTheory.Lp.ext
    exact Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _
  · apply ContinuousLinearMap.ext
    intro z
    funext i
    apply MeasureTheory.Lp.ext
    exact Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
theorem BanachCycle.desc_unit_rep (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)
    (a : WeightedHaarCrossedProduct β μ (sourceLength L)) :
    (haarRegularPairCoordinates β μ ContinuousLength.zero).transportOperator (((BanachCycle.unit β L hl hr).desc μ).rep a) =
      regularOperator ℂ _ (WeightedHaarCrossedProduct.weightInclusion (sourceLength_le L) a) := by
  let M : ContinuousLength G := ContinuousLength.zero
  let P := regularWeightedCovariance β L
  let P₀ := regularWeightedCovariance β M
  let b := WeightedHaarCrossedProduct.weightInclusion (haarCommutatorLength_le (L := L) M) a
  let d := WeightedHaarCrossedProduct.weightInclusion (sourceLength_le L) a
  have he : WeightedHaarCrossedProduct.unweightedAlgHom b = WeightedHaarCrossedProduct.unweightedAlgHom d :=
    (WeightedHaarCrossedProduct.weightInclusion_unweighted _ _).trans
      (WeightedHaarCrossedProduct.weightInclusion_unweighted _ _).symm
  have hd : (fun g => (L.weight g)⁻¹ • b g) =ᵐ[μ] d := by
    have hb := WeightedHaarCrossedProduct.toUnweighted_coe b
    have hD := WeightedHaarCrossedProduct.toUnweighted_coe d
    filter_upwards [hb, hD] with g h₁ h₂
    change (WeightedHaarCrossedProduct.unweightedAlgHom b) g = _ at h₁
    change (WeightedHaarCrossedProduct.unweightedAlgHom d) g = _ at h₂
    rw [he] at h₁
    change _ = WeightedHaarCrossedProduct.unweight (M.add L) b g at h₁
    change _ = WeightedHaarCrossedProduct.unweight M d g at h₂
    simpa [WeightedHaarCrossedProduct.unweight, M, ContinuousLength.weight_add, ContinuousLength.weight_zero] using h₁.symm.trans h₂
  have hP : P.haarPairedRepresentation μ M b = P₀.haarPairedRepresentation μ M d := by
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
    · change Lp B 1 μ at z
      let K := P.haarSourceLeftKernel
      let K₀ := P₀.haarSourceLeftKernel
      change K.convolution μ M z b = K₀.convolution μ M z d
      apply Lp.ext
      refine (K.convolution_ae μ M z b).trans ?_
      refine EventuallyEq.trans ?_ ((K₀.convolution_ae μ M z d).trans
        (haarWeightedBilinear_congr μ M K₀.eval EventuallyEq.rfl hd.symm)).symm
      apply ae_of_all
      intro t
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      change haarWeightRatio M g (g⁻¹*t) • ((L.weight (g⁻¹*t))⁻¹ • β (g⁻¹*t)⁻¹ (z g * b (g⁻¹*t))) =
        haarWeightRatio M g (g⁻¹*t) • ((M.weight (g⁻¹*t))⁻¹ • β (g⁻¹*t)⁻¹ (z g * ((L.weight (g⁻¹*t))⁻¹ • b (g⁻¹*t))))
      rw [ContinuousLength.weight_zero, inv_one, one_smul, mul_smul_comm]
      rw [show ∀ r : ℝ, β (g⁻¹*t)⁻¹ (r • (z g * b (g⁻¹*t))) = r • β (g⁻¹*t)⁻¹ (z g * b (g⁻¹*t)) from
        fun r => map_smul_of_tower (β.toContinuousLinearMap (g⁻¹*t)⁻¹) r _]
    · change Lp B 1 μ at z
      let K := P.right.haarActionKernel
      let K₀ := P₀.right.haarActionKernel
      change K.convolution μ M b z = K₀.convolution μ M d z
      apply Lp.ext
      refine (K.convolution_ae μ M b z).trans ?_
      refine EventuallyEq.trans ?_ ((K₀.convolution_ae μ M d z).trans
        (haarWeightedBilinear_congr μ M K₀.eval hd.symm EventuallyEq.rfl)).symm
      apply ae_of_all
      intro t
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      change haarWeightRatio M g (g⁻¹*t) • ((L.weight g)⁻¹ • (b g * β g (z (g⁻¹*t)))) =
        haarWeightRatio M g (g⁻¹*t) • ((M.weight g)⁻¹ • (((L.weight g)⁻¹ • b g) * β g (z (g⁻¹*t))))
      rw [ContinuousLength.weight_zero, inv_one, one_smul, smul_mul_assoc]
  change (haarRegularPairCoordinates β μ M).transportOperator (P.haarPairedRepresentation μ M b) = _
  rw [hP]
  exact haarRegularUnit_transportOperator β μ M d

theorem BanachCycle.desc_sigma_unit
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)
    (p : Cubes (BanachUnitization ℂ (WeightedHaarCrossedProduct β μ (sourceLength L))) ι
      (axis ℂ j (a+1)))
    (hp : IsNormalized (scalarQuotient ℂ
      (I := WeightedHaarCrossedProduct β μ (sourceLength L))) p) :
    ((BanachCycle.unit β L hl hr).desc μ).sigma p =
      TopK.map (unitizedComparisonContinuous
        (WeightedHaarCrossedProduct.weightInclusion (sourceLength_le L))
        (continuous_weightInclusion μ (sourceLength_le L))) j (classAt a p) := by
  let c := (BanachCycle.unit β L hl hr).desc μ
  let e := haarRegularPairCoordinates β μ ContinuousLength.zero
  let ψ := WeightedHaarCrossedProduct.weightInclusion (α := β) (μ := μ) (sourceLength_le L)
  have hψ : Continuous ψ := continuous_weightInclusion μ (sourceLength_le L)
  have hrep (a : WeightedHaarCrossedProduct β μ (sourceLength L)) :
      e.transportOperator (c.rep a) = regularOperator ℂ _ (ψ a) := desc_unit_rep μ hl hr a
  have ho : c.op = 0 := by
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
    all_goals
      change Lp B 1 μ at z
      change (0 : B →L[ℂ] B).compLpL 1 μ z = 0
      apply Lp.ext
      filter_upwards [(0 : B →L[ℂ] B).coeFn_compLpL z, Lp.coeFn_zero (E := B) (p := 1) (μ := μ)] with r h₁ h₂
      rw [h₁, h₂]
      rfl
  have hg : c.grading = operatorId c.Z := by
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z <;> exact compLpL_id_apply μ z
  have hc (a : WeightedHaarCrossedProduct β μ (sourceLength L)) :
      regularOperator ℂ _ (ψ a) ∈ (regularPair ℂ (WeightedHaarCrossedProduct β μ ContinuousLength.zero)).compactOperators := by
    rw [← hrep]
    apply e.transportOperator_mem_compact
    have hs := c.square a
    rw [ho, compose_zero_left, zero_sub] at hs
    have he : composeOperator (-operatorId c.Z) (c.rep a) = -(c.rep a) := by
      apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z <;> simp [composeOperator, operatorId, mul_apply_eq_comp]
    rw [he] at hs
    exact neg_mem_iff.mp hs
  let c' := regularDesc ψ hψ hc
  let d : c.Hom c' :=
    { θ := NonUnitalAlgHom.id ℂ _
      continuous_θ := continuous_id
      surjective_θ := Function.surjective_id
      left := e.left.toLinearIsometry.toContinuousLinearMap
      right := e.right.toLinearIsometry.toContinuousLinearMap
      right_surjective := e.right.surjective
      right_coeff := e.right_action
      pairing := e.pairing
      right_rep := fun a z => by
        have h := e.transportOperator_right (c.rep a) z
        rw [hrep a] at h
        exact h.symm
      right_grading := fun z => by rw [hg]; rfl
      right_op := fun z => by
        rw [ho]
        change e.right.toLinearIsometry.toContinuousLinearMap 0 = 0
        exact map_zero _ }
  have hd := d.map_sigma p
  change TopK.map (unitizedComparisonContinuous (NonUnitalAlgHom.id ℂ _) continuous_id) j (c.sigma p) = c'.sigma p at hd
  have hi := unitizedComparisonContinuous_id (𝕜 := ℂ) (A := WeightedHaarCrossedProduct β μ ContinuousLength.zero) continuous_id
  rw [hi, TopK.map_id, AddMonoidHom.id_apply] at hd
  exact hd.trans (regularDesc_sigma ψ hψ hc p hp)

open scoped Classical

theorem normalizedClass_zero_of_banachKK (M : ContinuousLength G)
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)
    (h : (BanachCycle.unit β M hl hr).toKK = (BanachCycle.zero β β M).toKK)
    {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℤ} {a : ℕ}
    (p : Cubes (BanachUnitization ℂ (WeightedHaarCrossedProduct β μ (sourceLength M))) ι (axis ℂ j (a+1)))
    (hp : IsNormalized (scalarQuotient ℂ (I := WeightedHaarCrossedProduct β μ (sourceLength M))) p) :
    TopK.map (unitizedComparisonContinuous (WeightedHaarCrossedProduct.weightInclusion (sourceLength_le M))
      (continuous_weightInclusion μ (sourceLength_le M))) j (classAt a p) = 0 := by
  let f (x : BanachCycle β β M) : TopK.K ℂ (BanachUnitization ℂ (WeightedHaarCrossedProduct β μ ContinuousLength.zero)) j :=
    (x.desc μ).sigma (j := j) (a := a) p
  have hrel : f (BanachCycle.unit β M hl hr) = f (BanachCycle.zero β β M) :=
    BanachCycle.eq_of_toKK_eq f
      (fun x y hxy => BanachCycle.desc_sigma_homotopy (j := j) (a := a) μ hxy p)
      (fun x y hxy => BanachCycle.desc_sigma_iso (j := j) (a := a) μ hxy p) h
  exact (BanachCycle.desc_sigma_unit (L := M) (j := j) (a := a) μ hl hr p hp).symm.trans
    (hrel.trans (BanachCycle.desc_sigma_zero (L := M) (j := j) (a := a) μ p))

theorem normalizedFamily_zero_of_banachKK (M : ContinuousLength G)
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)
    (h : (BanachCycle.unit β M hl hr).toKK = (BanachCycle.zero β β M).toKK)
    (j : ℤ) (a : ℕ)
    (p : Family ℂ (BanachUnitization ℂ (WeightedHaarCrossedProduct β μ (sourceLength M))) j a)
    (hp : IsNormalized (𝕜 := ℂ) (ι := Bost.Telescope.Width ℂ a) (N := axis ℂ j (a+1))
      (scalarQuotient ℂ (I := WeightedHaarCrossedProduct β μ (sourceLength M))) p) :
    TopK.map (unitizedComparisonContinuous (WeightedHaarCrossedProduct.weightInclusion (sourceLength_le M))
      (continuous_weightInclusion μ (sourceLength_le M))) j (classAt (𝕜 := ℂ) (j := j) a p) = 0 :=
  normalizedClass_zero_of_banachKK (ι := Bost.Telescope.Width ℂ a) (j := j) (a := a) μ M hl hr h p hp

theorem normalizedFamily_forget_zero_of_banachKK (M : ContinuousLength G)
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)
    (h : (BanachCycle.unit β M hl hr).toKK = (BanachCycle.zero β β M).toKK) (j : ℤ) :
    NormalizedFamilyVanish (weightedForget (α := β) (μ := μ) (sourceLength M)) j := by
  intro a p hp
  let S := sourceLength M
  let g := WeightedHaarCrossedProduct.weightInclusion (α := β) (μ := μ) (sourceLength_le M)
  have hg : Continuous g := continuous_weightInclusion μ (sourceLength_le M)
  let k := WeightedHaarCrossedProduct.unweightedAlgHom (α := β) (μ := μ) (L := ContinuousLength.zero)
  have hk : Continuous k := WeightedHaarCrossedProduct.forgetWeight.continuous
  let l := WeightedHaarCrossedProduct.unweightedAlgHom (α := β) (μ := μ) (L := S)
  let gu := unitizedComparisonContinuous g hg
  let ku := unitizedComparisonContinuous k hk
  have hcomp : ku.comp gu = weightedForget (α := β) (μ := μ) (sourceLength M) := by
    apply ContinuousAlgHom.ext
    intro x
    apply ofLp_injective 1
    change ofLp (unitizedComparison k (unitizedComparison g x)) = ofLp (unitizedComparison l x)
    simp only [unitizedComparison_apply]
    exact Unitization.ext rfl (WeightedHaarCrossedProduct.weightInclusion_unweighted (sourceLength_le M) (ofLp x).snd)
  have hz := normalizedFamily_zero_of_banachKK μ M hl hr h j a p hp
  change TopK.map gu j (classAt (𝕜 := ℂ) (j := j) a p) = 0 at hz
  rw [← hcomp, TopK.map_comp, AddMonoidHom.comp_apply, hz, map_zero]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem sourceLength_divided (L : ContinuousLength G) (n : ℕ) :
    sourceLength (dividedLength L (3*n+2)) = dividedLength L n := by
  have h (g : G) : sourceLength (dividedLength L (3*n+2)) g = dividedLength L n g := by
    change 0 + 3 * dividedLength L (3*n+2) g = dividedLength L n g
    rw [zero_add, dividedLength_apply, dividedLength_apply]
    push_cast
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have he : 3 * (n : ℝ) + 2 + 1 = 3 * ((n : ℝ) + 1) := by ring
    rw [he]
    field_simp [ne_of_gt hn]
  generalize hu : sourceLength (dividedLength L (3*n+2)) = u at h ⊢
  generalize hv : dividedLength L n = v at h ⊢
  cases u
  cases v
  congr
  exact funext h

theorem nonUnitalK_subsingleton_of_banachKK (L : ContinuousLength G)
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)
    (h : ∀ n, (BanachCycle.unit β (dividedLength L n) hl hr).toKK =
      (BanachCycle.zero β β (dividedLength L n)).toKK) (j : ℤ) :
    Subsingleton (NonUnitalK ℂ (I := HaarCrossedProduct β μ) j) := by
  refine nonUnitalK_subsingleton_of_normalized_family_lift (𝕜 := ℂ)
    (B := HaarCrossedProduct β μ) (fun n => WeightedHaarCrossedProduct β μ (dividedLength L n))
    (fun n => weightedForget (α := β) (μ := μ) (dividedLength L n))
    (fun n => ContinuousAlgHom.ext (unitizedComparison_square
      (WeightedHaarCrossedProduct.unweightedAlgHom (α := β) (μ := μ) (L := dividedLength L n)))) j ?_ ?_
  · intro a p
    exact exists_weightedFamily (𝕜 := ℂ) (α := β) (μ := μ) (j := j) (a := a) L p
  · intro n
    have hz := normalizedFamily_forget_zero_of_banachKK μ (dividedLength L (3*n+2)) hl hr (h (3*n+2)) j
    exact (congrArg (fun M => NormalizedFamilyVanish (weightedForget (α := β) (μ := μ) M) j)
      (sourceLength_divided L n)).mp hz

end Bost.Lafforgue
