module

public import Bost.Statement.Algebra
public import Bost.LocallyCompact.CellEvaluation
public import Bost.LocallyCompact.HaarSuspension

@[expose] public section

noncomputable section
open scoped Classical unitInterval ZeroAtInfty Topology
open Set Filter Bost.Analytic Bost.Statement
open Bost.LocallyCompact.CellBoundary
open Bost.LocallyCompact.HaarCrossedProduct (suspensionSections suspensionSectionType)

namespace Bost.KTheory


variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

theorem isOpen_openCube (n : ℕ) : IsOpen (openCube n) := by
  change IsOpen (Cube.boundary (Fin n))ᶜ
  have hb : Cube.boundary (Fin n) =
      ⋃ i : Fin n, (fun u : Fin n → I => u i) ⁻¹' ({0,1} : Set I) := by
    ext u
    simp [Cube.boundary]
  rw [hb]
  exact (isClosed_iUnion_of_finite fun i =>
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)).isOpen_compl

theorem finCons_mem_openCube (n : ℕ) (t : I) (s : Fin n → I) :
    Fin.cons (α := fun _ => I) t s ∈ openCube (n + 1) ↔ (t ≠ 0 ∧ t ≠ 1) ∧ s ∈ openCube n := by
  change (¬ ∃ i : Fin (n + 1), Fin.cons (α := fun _ => I) t s i = 0 ∨ Fin.cons (α := fun _ => I) t s i = 1) ↔
    (t ≠ 0 ∧ t ≠ 1) ∧ ¬ ∃ i : Fin n, s i = 0 ∨ s i = 1
  simp only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, not_or]

theorem continuous_finCons (n : ℕ) : Continuous (fun z : I × (Fin n → I) => Fin.cons (α := fun _ => I) z.1 z.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

theorem finCons_tail (n : ℕ) (s : Fin (n + 1) → I) :
    Fin.cons (α := fun _ => I) (s 0) (fun i => s i.succ) = s :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

local notation "OpenCubeProof" n => isOpen_openCube n
local notation "Sections" n => suspensionSectionType (𝕜 := 𝕜) (A := Susp n A)

def cubeSlice (n : ℕ) (f : Susp (n + 1) A) (t : I) : C(Fin n → I, A) :=
  (ContinuousMap.curry ((extendZeroC0 (OpenCubeProof (n + 1)) f).toContinuousMap.comp
    ⟨_,continuous_finCons n⟩)) t

theorem cubeSlice_off (n : ℕ) (f : Susp (n + 1) A) (t : I) (s : Fin n → I)
    (hs : s ∉ openCube n) : cubeSlice n f t s = 0 := by
  change extendZeroC0 (OpenCubeProof (n + 1)) f (Fin.cons (α := fun _ => I) t s) = 0
  exact extendZeroC0_apply_of_notMem _ _ _ (fun h => hs ((finCons_mem_openCube n t s).mp h).2)

def cubeCurrying (n : ℕ) (f : Susp (n + 1) A) : Sections n := by
  let a (t : I) : Susp n A := restrictInterior (cubeSlice n f t) (cubeSlice_off n f t)
  have hc : Continuous (cubeSlice n f) :=
    (ContinuousMap.curry ((extendZeroC0 (OpenCubeProof (n + 1)) f).toContinuousMap.comp
      ⟨_,continuous_finCons n⟩)).continuous
  have ha : Continuous a := (continuous_restrictInterior (U := openCube n) (A := A)).comp
    (hc.subtype_mk (cubeSlice_off n f))
  refine ⟨⟨a,ha⟩,?_⟩
  constructor <;> apply ZeroAtInftyContinuousMap.ext <;> intro s
  · exact extendZeroC0_apply_of_notMem (OpenCubeProof (n + 1)) _ _ (fun h => ((finCons_mem_openCube n 0 s.val).mp h).1.1 rfl)
  · exact extendZeroC0_apply_of_notMem (OpenCubeProof (n + 1)) _ _ (fun h => ((finCons_mem_openCube n 1 s.val).mp h).1.2 rfl)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurrying_evaluate (n : ℕ) (f : Susp (n + 1) A) (t : I) (s : Fin n → I) :
    evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n) s ((cubeCurrying (𝕜 := 𝕜) n f).val t) =
      evaluateInterior (𝕜 := 𝕜) (OpenCubeProof (n + 1)) (Fin.cons (α := fun _ => I) t s) f :=
  evaluateInterior_restrictInterior (OpenCubeProof n) (cubeSlice n f t) (cubeSlice_off n f t) s

def cubeUncurriedSection (n : ℕ) (f : Sections n) : C(Fin (n + 1) → I, A) :=
  ⟨fun s => evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n) (fun i => s i.succ) (f.val (s 0)), by
    have hTail : Continuous fun s : Fin (n + 1) → I => fun i : Fin n => s i.succ :=
      continuous_pi fun i => continuous_apply i.succ
    have hZero : Continuous fun s : Fin (n + 1) → I => s 0 := continuous_apply 0
    exact (continuous_evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n)).comp
      (hTail.prodMk (f.val.continuous.comp hZero))⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeUncurriedSection_off (n : ℕ) (f : Sections n) (s : Fin (n + 1) → I)
    (hs : s ∉ openCube (n + 1)) : cubeUncurriedSection n f s = 0 := by
  have h := mt (finCons_mem_openCube n (s 0) (fun i => s i.succ)).mpr
    (fun h => hs (finCons_tail n s ▸ h))
  change evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n) (fun i => s i.succ) (f.val (s 0)) = 0
  by_cases h₀ : s 0 = 0
  · rw [h₀, f.property.1, map_zero]
  by_cases h₁ : s 0 = 1
  · rw [h₁, f.property.2, map_zero]
  exact extendZeroC0_apply_of_notMem (OpenCubeProof n) _ _ (fun hi => h ⟨⟨h₀,h₁⟩,hi⟩)

def cubeUncurrying (n : ℕ) (f : Sections n) : Susp (n + 1) A :=
  restrictInterior (cubeUncurriedSection n f) (cubeUncurriedSection_off n f)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeUncurrying_evaluate (n : ℕ) (f : Sections n) (s : Fin (n + 1) → I) :
    evaluateInterior (𝕜 := 𝕜) (OpenCubeProof (n + 1)) s (cubeUncurrying n f) =
      evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n) (fun i => s i.succ) (f.val (s 0)) :=
  evaluateInterior_restrictInterior (OpenCubeProof (n + 1)) (cubeUncurriedSection n f)
    (cubeUncurriedSection_off n f) s

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cube_evaluate_injective (n : ℕ) {f g : Susp n A}
    (h : ∀ x, evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n) x f = evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n) x g) :
    f = g := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  simpa only [evaluateInterior, NonUnitalAlgHom.coe_mk, extendZeroC0_apply_of_mem _ _ _ x.property]
    using h x.val

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurrying_leftInverse (n : ℕ) :
    Function.LeftInverse (cubeUncurrying (𝕜 := 𝕜) n) (cubeCurrying (A := A) n) := by
  intro f
  apply cube_evaluate_injective (𝕜 := 𝕜) n.succ
  intro s
  rw [cubeUncurrying_evaluate, cubeCurrying_evaluate, finCons_tail]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurrying_rightInverse (n : ℕ) :
    Function.RightInverse (cubeUncurrying (𝕜 := 𝕜) n) (cubeCurrying (A := A) n) := by
  intro f
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  apply cube_evaluate_injective (𝕜 := 𝕜) n
  intro s
  rw [cubeCurrying_evaluate, cubeUncurrying_evaluate, Fin.cons_zero]
  rfl

def cubeCurryingHom (n : ℕ) : Susp (n + 1) A →ₙₐ[𝕜] Sections n where
  toFun := cubeCurrying n
  map_zero' := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply cube_evaluate_injective (𝕜 := 𝕜) n
    intro s
    rw [show ((0 : Sections n).val t) = 0 from rfl, cubeCurrying_evaluate, map_zero, map_zero]
  map_add' f g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply cube_evaluate_injective (𝕜 := 𝕜) n
    intro s
    change evaluateInterior (OpenCubeProof n) s ((cubeCurrying (𝕜 := 𝕜) n (f + g)).val t) =
      evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n) s ((cubeCurrying (𝕜 := 𝕜) n f).val t + (cubeCurrying (𝕜 := 𝕜) n g).val t)
    rw [cubeCurrying_evaluate, map_add, map_add, cubeCurrying_evaluate, cubeCurrying_evaluate]
  map_mul' f g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply cube_evaluate_injective (𝕜 := 𝕜) n
    intro s
    change evaluateInterior (OpenCubeProof n) s ((cubeCurrying (𝕜 := 𝕜) n (f * g)).val t) =
      evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n) s ((cubeCurrying (𝕜 := 𝕜) n f).val t * (cubeCurrying (𝕜 := 𝕜) n g).val t)
    rw [cubeCurrying_evaluate, map_mul, map_mul, cubeCurrying_evaluate, cubeCurrying_evaluate]
  map_smul' c f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply cube_evaluate_injective (𝕜 := 𝕜) n
    intro s
    change evaluateInterior (OpenCubeProof n) s ((cubeCurrying (𝕜 := 𝕜) n (c • f)).val t) =
      evaluateInterior (𝕜 := 𝕜) (OpenCubeProof n) s (c • (cubeCurrying n f).val t)
    rw [cubeCurrying_evaluate, map_smul, map_smul, cubeCurrying_evaluate]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurryingHom_norm (n : ℕ) (f : Susp (n + 1) A) : ‖cubeCurryingHom (𝕜 := 𝕜) n f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro t
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro s
    have h := norm_evaluateInterior_le (𝕜 := 𝕜) (OpenCubeProof (n + 1))
      (Fin.cons (α := fun _ => I) t s.val) f
    rw [← cubeCurrying_evaluate (𝕜 := 𝕜) n f t s.val] at h
    change ‖extendZeroC0 (OpenCubeProof n) ((cubeCurrying (𝕜 := 𝕜) n f).val t) s.val‖ ≤ ‖f‖ at h
    rwa [extendZeroC0_apply_of_mem _ _ _ s.property] at h
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (cubeCurryingHom (𝕜 := 𝕜) n f))).mpr
    intro s
    have h := norm_evaluateInterior_le (𝕜 := 𝕜) (OpenCubeProof n) (fun i => s.val i.succ)
      ((cubeCurrying (𝕜 := 𝕜) n f).val (s.val 0))
    rw [cubeCurrying_evaluate, finCons_tail] at h
    change ‖extendZeroC0 (OpenCubeProof (n + 1)) f s.val‖ ≤ _ at h
    rw [extendZeroC0_apply_of_mem _ _ _ s.property] at h
    exact h.trans ((cubeCurrying (𝕜 := 𝕜) n f).val.norm_coe_le_norm (s.val 0))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurryingHom_isometry (n : ℕ) : Isometry (cubeCurryingHom (𝕜 := 𝕜) (A := A) n) :=
  AddMonoidHomClass.isometry_of_norm _ (cubeCurryingHom_norm n)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurryingHom_surjective (n : ℕ) : Function.Surjective (cubeCurryingHom (𝕜 := 𝕜) (A := A) n) :=
  (cubeCurrying_rightInverse n).surjective

section SectionMaps

variable {D E : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
  [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
  (f : D →ₙₐ[𝕜] E) (hf : Continuous f)

def suspensionSectionMap : ↥(suspensionSections (𝕜 := 𝕜) (A := D)) →ₙₐ[𝕜]
    ↥(suspensionSections (𝕜 := 𝕜) (A := E)) where
  toFun a := ⟨⟨fun t => f (a.val t), hf.comp a.val.continuous⟩, by
    constructor
    · exact (congrArg f a.property.1).trans (map_zero f)
    · exact (congrArg f a.property.2).trans (map_zero f)⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ => map_zero f)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ => map_add f _ _)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ => map_mul f _ _)
  map_smul' _ _ := Subtype.ext (ContinuousMap.ext fun _ => map_smul f _ _)

omit [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] in
@[simp] theorem suspensionSectionMap_apply (a : ↥(suspensionSections (𝕜 := 𝕜) (A := D))) (t : I) :
    (suspensionSectionMap f hf a).val t = f (a.val t) := rfl

omit [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] in
theorem suspensionSectionMap_norm_le (C : ℝ) (hC : 0 ≤ C) (h : ∀ a, ‖f a‖ ≤ C * ‖a‖)
    (a : ↥(suspensionSections (𝕜 := 𝕜) (A := D))) :
    ‖suspensionSectionMap f hf a‖ ≤ C * ‖a‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg a))).mpr
    (fun t => (h (a.val t)).trans (mul_le_mul_of_nonneg_left (a.val.norm_coe_le_norm t) hC))

omit [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] in
theorem continuous_suspensionSectionMap : Continuous (suspensionSectionMap f hf) := by
  let L : D →L[𝕜] E := ⟨{toFun := f, map_add' := map_add f, map_smul' := map_smul f}, hf⟩
  exact AddMonoidHomClass.continuous_of_bound _ ‖L‖
    (suspensionSectionMap_norm_le f hf ‖L‖ (norm_nonneg L) (fun a => L.le_opNorm a))

end SectionMaps

section ZeroCube

def zeroCubePoint : openCube 0 :=
  ⟨fun _ => 0, fun h => Fin.elim0 h.choose⟩

def cubeZeroEval : Susp 0 A →ₙₐ[𝕜] A where
  toFun a := a zeroCubePoint
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeZeroEval_norm (a : Susp 0 A) : ‖cubeZeroEval (𝕜 := 𝕜) a‖ = ‖a‖ := by
  apply le_antisymm (a.toBCF.norm_coe_le_norm _)
  apply (BoundedContinuousFunction.norm_le (norm_nonneg (cubeZeroEval (𝕜 := 𝕜) a))).mpr
  intro x
  rw [Subsingleton.elim x zeroCubePoint]
  rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeZeroEval_isometry : Isometry (cubeZeroEval (𝕜 := 𝕜) (A := A)) :=
  AddMonoidHomClass.isometry_of_norm _ cubeZeroEval_norm

def cubeZeroConst (a : A) : Susp 0 A := by
  letI : Finite (openCube 0) := Finite.of_injective Subtype.val Subtype.val_injective
  exact ⟨ContinuousMap.const _ a, by rw [cocompact_eq_bot]; exact tendsto_bot⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeZeroEval_surjective : Function.Surjective (cubeZeroEval (𝕜 := 𝕜) (A := A)) :=
  fun a => ⟨cubeZeroConst a,rfl⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeZeroEval_evaluate (a : Susp 0 A) (t : Fin 0 → I) :
    evaluateInterior (𝕜 := 𝕜) (OpenCubeProof 0) t a = cubeZeroEval (𝕜 := 𝕜) a := by
  rw [Subsingleton.elim t zeroCubePoint.val]
  exact extendZeroC0_apply_of_mem (OpenCubeProof 0) a _ zeroCubePoint.property

end ZeroCube

end Bost.KTheory
