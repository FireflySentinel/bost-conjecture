module

public import Bost.Graph.Cells.Induction
public import Bost.Graph.Reduction

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open scoped Classical Matrix.Norms.Operator unitInterval
open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.Graph.Cells

universe u w

section SectionMaps

variable {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
  {Q ι : Type} [Fintype Q] [Fintype ι] [DecidableEq ι]

def matrixSection (M : Matrix ι ι C(Q → I, E)) : C(Q → I, Matrix ι ι E) :=
  ⟨fun x => M.map fun f => f x, continuous_pi fun i => continuous_pi fun i' => (M i i').continuous⟩

def sectionMatrix (f : C(Q → I, Matrix ι ι E)) : Matrix ι ι C(Q → I, E) :=
  Matrix.of fun i i' => ⟨fun x => f x i i', (continuous_apply_apply i i').comp f.continuous⟩

def matrixSectionHom
    (S : NonUnitalSubalgebra ℂ (Matrix ι ι C(Q → I, E)))
    (T : NonUnitalSubalgebra ℂ C(Q → I, Matrix ι ι E))
    (h : ∀ M : S, matrixSection M.1 ∈ T) : S →ₙₐ[ℂ] T where
  toFun M := ⟨matrixSection M.1, h M⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' M N := by
    apply Subtype.ext
    refine ContinuousMap.ext fun x => Matrix.ext fun r s => ?_
    simp only [matrixSection, ContinuousMap.coe_mk, Matrix.map_apply, Matrix.mul_apply,
      ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply, NonUnitalSubalgebra.coe_mul]
    rfl

def sectionMatrixHom
    (S : NonUnitalSubalgebra ℂ (Matrix ι ι C(Q → I, E)))
    (T : NonUnitalSubalgebra ℂ C(Q → I, Matrix ι ι E))
    (h : ∀ f : T, sectionMatrix f.1 ∈ S) : T →ₙₐ[ℂ] S where
  toFun f := ⟨sectionMatrix f.1, h f⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    apply Subtype.ext
    refine Matrix.ext fun i i' => ContinuousMap.ext fun x => ?_
    change (f.1 x * g.1 x) i i' = (sectionMatrix f.1 * sectionMatrix g.1) i i' x
    simp only [Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply,
      sectionMatrix, Matrix.of_apply, ContinuousMap.coe_mk]

omit [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [Fintype ι] [DecidableEq ι] in
theorem continuous_matrixSection :
    Continuous (matrixSection (E := E) (Q := Q) (ι := ι)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_matrix
  intro i i'
  have hc : Continuous fun z : Matrix ι ι C(Q → I, E) × (Q → I) => z.1 i i' :=
    (continuous_apply_apply i i').comp continuous_fst
  exact continuous_eval.comp (hc.prodMk continuous_snd)

omit [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [Fintype Q] [Fintype ι] [DecidableEq ι] in
theorem continuous_sectionMatrix :
    Continuous (sectionMatrix (E := E) (Q := Q) (ι := ι)) := by
  apply continuous_matrix
  intro i i'
  exact ContinuousMap.continuous_postcomp ⟨fun M : Matrix ι ι E => M i i',
    continuous_apply_apply i i'⟩

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [DecidableEq ι] in
theorem continuous_matrixSectionHom
    (S : NonUnitalSubalgebra ℂ (Matrix ι ι C(Q → I, E)))
    (T : NonUnitalSubalgebra ℂ C(Q → I, Matrix ι ι E))
    (h : ∀ M : S, matrixSection M.1 ∈ T) : Continuous (matrixSectionHom S T h) :=
  ((continuous_matrixSection (E := E) (Q := Q) (ι := ι)).comp
    (continuous_subtype_val : Continuous (Subtype.val : S → Matrix ι ι C(Q → I, E)))).subtype_mk _

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [Fintype Q] [DecidableEq ι] in
theorem continuous_sectionMatrixHom
    (S : NonUnitalSubalgebra ℂ (Matrix ι ι C(Q → I, E)))
    (T : NonUnitalSubalgebra ℂ C(Q → I, Matrix ι ι E))
    (h : ∀ f : T, sectionMatrix f.1 ∈ S) : Continuous (sectionMatrixHom S T h) :=
  ((continuous_sectionMatrix (E := E) (Q := Q) (ι := ι)).comp
    (continuous_subtype_val : Continuous (Subtype.val : T → C(Q → I, Matrix ι ι E)))).subtype_mk _

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [Fintype Q] [DecidableEq ι] in
theorem sectionMatrixHom_matrixSectionHom
    (S : NonUnitalSubalgebra ℂ (Matrix ι ι C(Q → I, E)))
    (T : NonUnitalSubalgebra ℂ C(Q → I, Matrix ι ι E))
    (hS : ∀ M : S, matrixSection M.1 ∈ T) (hT : ∀ f : T, sectionMatrix f.1 ∈ S)
    (M : S) : sectionMatrixHom S T hT (matrixSectionHom S T hS M) = M :=
  Subtype.ext (Matrix.ext fun _ _ => ContinuousMap.ext fun _ => rfl)

end SectionMaps

section Final

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {Q ι : Type} [Fintype Q] [DecidableEq Q] [Fintype ι]
  [DecidableEq ι] {n : ℕ}

def cellFamily (z : ι → EFin X) (τ : Fin n → Q) (S : Finset Q) :
    NonUnitalSubalgebra ℂ (Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ)) :=
  allowedAlgebra α μ z (Finset.univ.filter fun k => τ k ∈ S)

omit [Fintype Q] [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem cellFamily_anti (z : ι → EFin X) (τ : Fin n → Q) {S T : Finset Q} (h : S ⊆ T) :
    cellFamily α μ z τ T ≤ cellFamily α μ z τ S :=
  allowedAlgebra_anti α μ z fun _ hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hk).2⟩

def initShape (τ : Fin n → Q) (θ : ℝ) : Shape Q :=
  { θ := fun q => if q ∈ Finset.univ.image τ then θ else 2, pin := ∅, open1 := ∅,
    zr := some (Finset.univ.image τ) }

omit [Fintype Q] in
theorem initShape_proj (τ : Fin n → Q) (θ : ℝ) (x : Q → I) : (initShape τ θ).proj x = x := by
  funext q
  simp [Shape.proj, initShape]

omit [Fintype Q] in
theorem initShape_θ (τ : Fin n → Q) (θ : ℝ) (k : Fin n) : (initShape τ θ).θ (τ k) = θ :=
  ite_eq_left (Finset.mem_image_of_mem τ (Finset.mem_univ k))

theorem filter_act (τ : Fin n → Q) (θ : ℝ) (x : Q → I) :
    (Finset.univ.filter fun k => τ k ∈ (initShape τ θ).act x) = active τ θ x := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, active]
  rw [Shape.mem_act, initShape_θ, initShape_proj]

omit [Fintype Q] in
theorem initShape_vanish (τ : Fin n → Q) (θ : ℝ) (x : Q → I) :
    (initShape τ θ).Vanish x ↔ x ∈ Outside τ θ := by
  unfold Shape.Vanish
  constructor
  · rintro (⟨q, _, h⟩ | ⟨Z, hZ, h⟩)
    · exact Or.inl ⟨q, h.imp id fun h => h.1⟩
    · obtain rfl : Finset.univ.image τ = Z := Option.some.inj hZ
      refine Or.inr fun k => ?_
      have := h (τ k) (Finset.mem_image_of_mem τ (Finset.mem_univ k))
      rwa [initShape_proj, initShape_θ] at this
  · rintro (⟨q, h⟩ | h)
    · exact Or.inl ⟨q, Finset.notMem_empty q, h.imp id fun h => ⟨h, Finset.notMem_empty q⟩⟩
    · refine Or.inr ⟨_, rfl, fun q hq => ?_⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
      rw [initShape_proj, initShape_θ]
      exact h k

omit [Fintype Q] in
theorem initShape_wf (τ : Fin n → Q) (θ : ℝ) : (initShape τ θ).WF :=
  fun q h => absurd h (Finset.notMem_empty q)

omit [Fintype Q] in
theorem initShape_inv (τ : Fin n → Q) (θ : ℝ) : (initShape τ θ).Inv (Finset.univ.image τ) :=
  ⟨fun Z h => (Option.some.inj h).ge, fun h => absurd h (by simp [initShape])⟩

variable (z : ι → EFin X) (τ : Fin n → Q) (θ : ℝ)

def fromSupport : SupportIdeal α μ z τ θ →ₙₐ[ℂ] supportIdeal α μ z τ θ where
  toFun M := M
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def toSupport : supportIdeal α μ z τ θ →ₙₐ[ℂ] SupportIdeal α μ z τ θ where
  toFun M := M
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem toSec_mem (M : supportIdeal α μ z τ θ) :
    (⟨fun x => evalAt x M.1, continuous_pi fun i => continuous_pi fun i' => (M.1 i i').continuous⟩ :
      C(Q → I, Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ))) ∈
      sections (cellFamily α μ z τ) (initShape τ θ) := by
  refine mem_sections.mpr ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · change evalAt ((initShape τ θ).proj x) M.1 = evalAt x M.1
    rw [initShape_proj]
  · exact M.2.1 x ((initShape_vanish τ θ x).mp hx)
  · change evalAt x M.1 ∈ allowedAlgebra α μ z _
    rw [filter_act]
    exact M.2.2 x

def toSec :=
  matrixSectionHom (E := LocallyCompact.HaarCrossedProduct α μ) (Q := Q) (ι := ι)
    (supportIdeal α μ z τ θ) (sections (cellFamily α μ z τ) (initShape τ θ))
    (fun M => toSec_mem α μ z τ θ M)

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem fromSec_mem (f : sections (cellFamily α μ z τ) (initShape τ θ)) :
    (Matrix.of fun i i' => (⟨fun x => f.1 x i i', (continuous_apply_apply i i').comp f.1.continuous⟩ :
      C(Q → I, LocallyCompact.HaarCrossedProduct α μ))) ∈ supportIdeal α μ z τ θ := by
  obtain ⟨_, fv, fa⟩ := mem_sections.mp f.2
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · exact fv x ((initShape_vanish τ θ x).mpr hx)
  · have := fa x
    change f.1 x ∈ allowedAlgebra α μ z _ at this
    rw [filter_act] at this
    exact this

def fromSec :=
  sectionMatrixHom (E := LocallyCompact.HaarCrossedProduct α μ) (Q := Q) (ι := ι)
    (supportIdeal α μ z τ θ) (sections (cellFamily α μ z τ) (initShape τ θ))
    (fun f => fromSec_mem α μ z τ θ f)

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem continuous_toSec : Continuous (toSec α μ z τ θ) :=
  continuous_matrixSectionHom (E := LocallyCompact.HaarCrossedProduct α μ) (Q := Q) (ι := ι)
    (supportIdeal α μ z τ θ) (sections (cellFamily α μ z τ) (initShape τ θ))
    (fun M => toSec_mem α μ z τ θ M)

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem continuous_fromSec : Continuous (fromSec α μ z τ θ) :=
  continuous_sectionMatrixHom (E := LocallyCompact.HaarCrossedProduct α μ) (Q := Q) (ι := ι)
    (supportIdeal α μ z τ θ) (sections (cellFamily α μ z τ) (initShape τ θ))
    (fun f => fromSec_mem α μ z τ θ f)

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem fromSec_toSec (M : supportIdeal α μ z τ θ) : fromSec α μ z τ θ (toSec α μ z τ θ M) = M :=
  sectionMatrixHom_matrixSectionHom (E := LocallyCompact.HaarCrossedProduct α μ) (Q := Q) (ι := ι)
    (supportIdeal α μ z τ θ) (sections (cellFamily α μ z τ) (initShape τ θ))
    (fun M => toSec_mem α μ z τ θ M) (fun f => fromSec_mem α μ z τ θ f) M

end Final

theorem cellsVanishing_of (hB : BlocksVanishing.{u, w}) (hS : SuspendStep.{max u w}) :
    CellsVanishing.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ X _ hX A _ α _ hlab Q ι _ _ _ n z τ θ j
  classical
  have hK : ∀ S : Finset Q, (∃ q ∈ Finset.univ.image τ, q ∈ S) → ∀ j : ℤ,
      Subsingleton (NonUnitalK ℂ («I» := cellFamily α μ z τ S) j) := by
    rintro S ⟨q, hq, hqS⟩ j
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
    let T := Finset.univ.filter fun k : Fin n => τ k ∈ S
    have hT : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hqS⟩⟩
    unfold cellFamily
    exact hB μ hX α hlab z T hT j
  let family := cellFamily α μ z τ
  have hclosed : ∀ S, IsClosed (family S : Set (Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ))) :=
    fun S => isClosed_allowedAlgebra α μ hX z _
  have hanti : ∀ {S T}, S ⊆ T → family T ≤ family S := fun h => cellFamily_anti α μ z τ h
  let R := Finset.univ.image τ
  let sh := initShape τ θ
  have hwf := initShape_wf τ θ
  have hinv := initShape_inv τ θ
  have hComplete : @CompleteSpace (Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ))
      (Matrix.instUniformSpace ι ι (LocallyCompact.HaarCrossedProduct α μ)) := by infer_instance
  have hV := @sections_vanishing Q _ _ hS
    (Matrix ι ι (LocallyCompact.HaarCrossedProduct α μ)) _ _ _ _
  have hv : Subsingleton (NonUnitalK ℂ («I» := sections family sh) j) :=
    (@hV hComplete family hclosed hanti R hK sh hwf hinv j).subsingletonK
  have hs : Subsingleton (NonUnitalK ℂ («I» := supportIdeal α μ z τ θ) j) :=
    subsingleton_of_retract (toSec α μ z τ θ) (fromSec α μ z τ θ)
      (continuous_toSec α μ z τ θ) (continuous_fromSec α μ z τ θ) (fromSec_toSec α μ z τ θ) j hv
  exact subsingleton_of_retract (A := SupportIdeal α μ z τ θ) (B := supportIdeal α μ z τ θ)
    (fromSupport α μ z τ θ) (toSupport α μ z τ θ) continuous_id continuous_id (fun _ => rfl) j hs

end Bost.Graph.Cells
