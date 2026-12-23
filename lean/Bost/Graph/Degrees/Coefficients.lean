module

public import Bost.Graph.Reduction
public import Bost.LocallyCompact.HaarSuspensionK
public import Bost.KTheory.Suspension
public import Bost.Analytic.C0OpenClosed

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open scoped ZeroAtInfty unitInterval Bost.LocallyCompact.HaarCrossedProduct
open MeasureTheory MeasureTheory.Measure Topology WithLp Bost.TopK Bost.Analytic Bost.LocallyCompact Bost.LocallyCompact.HaarCrossedProduct
  Bost.KTheory

namespace Bost.Graph.Degrees

section Sections

variable {A : Type*} [NonUnitalCStarAlgebra A]

instance suspensionStar : Star ↥(suspensionSections (𝕜 := ℂ) (A := A)) where
  star x := ⟨star x.val, by
    have h := x.property
    change x.val 0 = 0 ∧ x.val 1 = 0 at h
    change star (x.val 0) = 0 ∧ star (x.val 1) = 0
    rw [h.1, h.2, star_zero]
    exact ⟨rfl, rfl⟩⟩

instance suspensionCStarAlgebra : NonUnitalCStarAlgebra ↥(suspensionSections (𝕜 := ℂ) (A := A)) where
  star_involutive x := Subtype.ext (star_star x.val)
  star_mul x y := Subtype.ext (star_mul x.val y.val)
  star_add x y := Subtype.ext (star_add x.val y.val)
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val
  star_smul r x := Subtype.ext (star_smul r x.val)

instance suspensionSeparable [TopologicalSpace.SeparableSpace A] :
    TopologicalSpace.SeparableSpace ↥(suspensionSections (𝕜 := ℂ) (A := A)) := by
  have : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  infer_instance

variable {G : Type*} [Group G] [TopologicalSpace G]

instance suspensionAction_preservesStar (α : IsometricAction ℂ G A) [α.PreservesStar] :
    (suspensionAction α).PreservesStar where
  map_star g a := Subtype.ext (ContinuousMap.ext fun t =>
    IsometricAction.PreservesStar.map_star (α := α) g (a.val t))

end Sections


section Maps

variable {D F : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
    [SMulCommClass ℂ D D] [NonUnitalNormedRing F] [NormedSpace ℂ F] [IsScalarTower ℂ F F]
    [SMulCommClass ℂ F F] (f : D →ₙₐ[ℂ] F) (g : F →ₙₐ[ℂ] D) (hf : Continuous f) (hg : Continuous g)

theorem scalarQuotient_continuousComparison (x : BanachUnitization ℂ D) :
    scalarQuotient ℂ (unitizedComparisonContinuous f hf x) = scalarQuotient ℂ x :=
  unitizedComparison_square f x

theorem comparison_right_inverse (h : ∀ x, f (g x) = x) (x : BanachUnitization ℂ F) :
    unitizedComparisonContinuous f hf (unitizedComparisonContinuous g hg x) = x := by
  apply ofLp_injective 1
  change ofLp (unitizedComparison f (unitizedComparison g x)) = ofLp x
  rw [unitizedComparison_apply, unitizedComparison_apply]
  exact Unitization.ext rfl (h _)

theorem comparison_inverse_cubes (h : ∀ x, f (g x) = x) {N ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (BanachUnitization ℂ F) ι N) :
    onCubes (unitizedComparisonContinuous f hf) (onCubes (unitizedComparisonContinuous g hg) p) = p :=
  GenLoop.ext _ _ fun x => Subtype.ext
    (Matrix.ext fun i j => comparison_right_inverse f g hf hg h ((p x).val i j))

end Maps

theorem pullSubsingleton {D F : Type*} {f : D → F} (hf : Function.Injective f) :
    Subsingleton F → Subsingleton D := fun _ => hf.subsingleton

section Cell

variable {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E]

def cellPoint (t : I) : Fin 1 → I := fun _ => t

theorem cellPoint_boundary {t : I} (h : cellPoint t ∉ cubeInterior (Fin 1)) : t = 0 ∨ t = 1 := by
  obtain ⟨i, hi⟩ := mem_boundary_of_notMem h
  exact hi

def toCellFun (a : ↥(suspensionSections (𝕜 := ℂ) (A := E))) : C(Fin 1 → I, E) :=
  a.val.comp ⟨fun w => w 0, continuous_apply 0⟩

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem toCellFun_boundary (a : ↥(suspensionSections (𝕜 := ℂ) (A := E))) (w : Fin 1 → I)
    (hw : w ∉ cubeInterior (Fin 1)) : toCellFun a w = 0 := by
  obtain ⟨i, hi⟩ := mem_boundary_of_notMem hw
  have h := a.property
  change a.val 0 = 0 ∧ a.val 1 = 0 at h
  change a.val (w 0) = 0
  rw [Subsingleton.elim (0 : Fin 1) i]
  rcases hi with hi | hi
  · rw [hi, h.1]
  · rw [hi, h.2]

def toCell (a : ↥(suspensionSections (𝕜 := ℂ) (A := E))) : C₀(cubeInterior (Fin 1), E) :=
  restrictSupportedC0 (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (toCellFun a)) (toCellFun_boundary a)

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem toCell_apply (a : ↥(suspensionSections (𝕜 := ℂ) (A := E))) (w : cubeInterior (Fin 1)) :
    toCell a w = a.val (w.val 0) := rfl

def fromCellFun (g : C₀(cubeInterior (Fin 1), E)) : C(I, E) :=
  ⟨fun t => extendZeroC0 (isOpen_cubeInterior (Fin 1)) g (cellPoint t),
    (extendZeroC0 (isOpen_cubeInterior (Fin 1)) g).continuous.comp
      (continuous_pi fun _ => continuous_id)⟩

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem fromCellFun_mem (g : C₀(cubeInterior (Fin 1), E)) :
    fromCellFun g ∈ suspensionSections (𝕜 := ℂ) (A := E) := by
  change fromCellFun g 0 = 0 ∧ fromCellFun g 1 = 0
  constructor
  · exact extendZeroC0_apply_of_notMem (isOpen_cubeInterior (Fin 1)) g _
      (notMem_cubeInterior ⟨0, Or.inl rfl⟩)
  · exact extendZeroC0_apply_of_notMem (isOpen_cubeInterior (Fin 1)) g _
      (notMem_cubeInterior ⟨0, Or.inr rfl⟩)

def fromCell (g : C₀(cubeInterior (Fin 1), E)) : ↥(suspensionSections (𝕜 := ℂ) (A := E)) :=
  ⟨fromCellFun g, fromCellFun_mem g⟩

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem fromCell_apply (g : C₀(cubeInterior (Fin 1), E)) (t : I) :
    (fromCell g).val t = extendZeroC0 (isOpen_cubeInterior (Fin 1)) g (cellPoint t) := rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem fromCell_toCell (a : ↥(suspensionSections (𝕜 := ℂ) (A := E))) : fromCell (toCell a) = a := by
  apply Subtype.ext
  ext t
  rw [fromCell_apply]
  by_cases h : cellPoint t ∈ cubeInterior (Fin 1)
  · rw [extendZeroC0_apply_of_mem _ _ _ h, toCell_apply]
    rfl
  · rw [extendZeroC0_apply_of_notMem _ _ _ h]
    have ha := a.property
    change a.val 0 = 0 ∧ a.val 1 = 0 at ha
    rcases cellPoint_boundary h with ht | ht
    · rw [ht, ha.1]
    · rw [ht, ha.2]

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem toCell_fromCell (g : C₀(cubeInterior (Fin 1), E)) : toCell (fromCell g) = g := by
  ext w
  rw [toCell_apply, fromCell_apply]
  have hw : cellPoint (w.val 0) = w.val := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hm : cellPoint (w.val 0) ∈ cubeInterior (Fin 1) := hw ▸ w.property
  rw [extendZeroC0_apply_of_mem _ _ _ hm]
  exact congrArg g (Subtype.ext hw)

def toCellHom : ↥(suspensionSections (𝕜 := ℂ) (A := E)) →ₙₐ[ℂ] C₀(cubeInterior (Fin 1), E) where
  toFun := toCell
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def fromCellHom : C₀(cubeInterior (Fin 1), E) →ₙₐ[ℂ] ↥(suspensionSections (𝕜 := ℂ) (A := E)) where
  toFun := fromCell
  map_smul' c g := by
    apply Subtype.ext
    ext t
    by_cases h : cellPoint t ∈ cubeInterior (Fin 1) <;> simp [fromCell_apply, h]
  map_zero' := by
    apply Subtype.ext
    ext t
    by_cases h : cellPoint t ∈ cubeInterior (Fin 1) <;> simp [fromCell_apply, h]
  map_add' f g := by
    apply Subtype.ext
    ext t
    by_cases h : cellPoint t ∈ cubeInterior (Fin 1) <;> simp [fromCell_apply, h]
  map_mul' f g := by
    apply Subtype.ext
    ext t
    by_cases h : cellPoint t ∈ cubeInterior (Fin 1) <;> simp [fromCell_apply, h]

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem norm_toCell_le (a : ↥(suspensionSections (𝕜 := ℂ) (A := E))) : ‖toCell a‖ ≤ ‖a‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun w => ?_
  exact ContinuousMap.norm_coe_le_norm a.val (w.val 0)

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem norm_fromCell_le (g : C₀(cubeInterior (Fin 1), E)) : ‖fromCell g‖ ≤ ‖g‖ := by
  change ‖fromCellFun g‖ ≤ ‖g‖
  refine (ContinuousMap.norm_le (fromCellFun g) (norm_nonneg g)).mpr fun t => ?_
  change ‖extendZeroC0 (isOpen_cubeInterior (Fin 1)) g (cellPoint t)‖ ≤ ‖g‖
  by_cases h : cellPoint t ∈ cubeInterior (Fin 1)
  · rw [extendZeroC0_apply_of_mem _ _ _ h, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm g.toBCF ⟨cellPoint t, h⟩
  · rw [extendZeroC0_apply_of_notMem _ _ _ h, norm_zero]
    exact norm_nonneg _

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem continuous_toCellHom : Continuous (toCellHom (E := E)) :=
  AddMonoidHomClass.continuous_of_bound (toCellHom (E := E)) 1 fun a => by
    rw [one_mul]
    exact norm_toCell_le a

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem continuous_fromCellHom : Continuous (fromCellHom (E := E)) :=
  AddMonoidHomClass.continuous_of_bound (fromCellHom (E := E)) 1 fun g => by
    rw [one_mul]
    exact norm_fromCell_le g

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem isEmbedding_toCellHom : IsEmbedding (toCellHom (E := E)) :=
  Function.LeftInverse.isEmbedding (f := fromCellHom (E := E)) fromCell_toCell
    continuous_fromCellHom continuous_toCellHom

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem surjective_toCellHom : Function.Surjective (toCellHom (E := E)) :=
  fun g => ⟨fromCell g, toCell_fromCell g⟩

abbrev cellUnitized : BanachUnitization ℂ ↥(suspensionSections (𝕜 := ℂ) (A := E)) →A[ℂ]
    BanachUnitization ℂ C₀(cubeInterior (Fin 1), E) :=
  unitizedComparisonContinuous toCellHom continuous_toCellHom

abbrev cellUnitizedInv : BanachUnitization ℂ C₀(cubeInterior (Fin 1), E) →A[ℂ]
    BanachUnitization ℂ ↥(suspensionSections (𝕜 := ℂ) (A := E)) :=
  unitizedComparisonContinuous fromCellHom continuous_fromCellHom

theorem scalarQuotient_cellUnitized
    (x : BanachUnitization ℂ ↥(suspensionSections (𝕜 := ℂ) (A := E))) :
    scalarQuotient ℂ (cellUnitized x) = scalarQuotient ℂ x :=
  scalarQuotient_continuousComparison (toCellHom (E := E)) continuous_toCellHom x

theorem onCubes_cellUnitized_inv {N ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (BanachUnitization ℂ C₀(cubeInterior (Fin 1), E)) ι N) :
    onCubes (cellUnitized (E := E)) (onCubes (cellUnitizedInv (E := E)) p) = p :=
  comparison_inverse_cubes (toCellHom (E := E)) (fromCellHom (E := E))
    continuous_toCellHom continuous_fromCellHom toCell_fromCell p

theorem cell_subsingleton (j : ℤ)
    (h : Subsingleton (NonUnitalK ℂ («I» := E) (j + (1 : ℕ)))) :
    Subsingleton (NonUnitalK ℂ («I» := ↥(suspensionSections (𝕜 := ℂ) (A := E))) j) := by
  have h1 := pullSubsingleton (suspensionK (𝕜 := ℂ) (A := E) 1 j).injective
  have hc := nonUnitalKComparisonMap_bijective (toCellHom (E := E)) isEmbedding_toCellHom
    surjective_toCellHom continuous_toCellHom j
  have h2 := pullSubsingleton hc.1
  exact @h2 (@h1 h)

end Cell

theorem suspension_subsingleton {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [CompleteSpace A] (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (j : ℤ)
    (h : Subsingleton (NonUnitalK ℂ («I» := HaarCrossedProduct α μ) (j + (1 : ℕ)))) :
    Subsingleton (NonUnitalK ℂ («I» := HaarCrossedProduct (suspensionAction α) μ) j) := by
  have h1 := cell_subsingleton (E := HaarCrossedProduct α μ) j
  have h2 := pullSubsingleton (haarSuspensionK_bijective α μ j).1
  exact @h2 (@h1 h)


end Bost.Graph.Degrees
