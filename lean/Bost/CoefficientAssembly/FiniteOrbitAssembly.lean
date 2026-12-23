module

public import Bost.CoefficientAssembly.FiniteOrbitCoend
public import Bost.CoefficientAssembly.CrossedOrbitBott
public import Bost.CoefficientAssembly.CrossedAssemblyEquiv

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open Bost.Spec Bost.TopK Bost.Telescope GenLoop

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {ι : Type} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (BI 𝕜) := inferInstanceAs (DecidableEq (Fin 2 × Fin (BottData.c 𝕜)))

def finiteOrbitBasepoint (b : Proper.Simplex G) : FiniteOrbitCoend α (Proper.Simplex G) ι :=
  finiteOrbitRepresent (crossedBasepoint b)

def finiteOrbitBott (v : Euclid (B 𝕜)) (p : FiniteOrbitCoend α (Proper.Simplex G) ι) :
    FiniteOrbitCoend α (Proper.Simplex G) (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
  finiteOrbitRepresent (crossedBott v (finiteOrbitEval p))

theorem finiteOrbitBott_cell {T : FiniteOrbits G} (w : FiniteOrbitWeight T (Proper.Simplex G))
    (v : Euclid (B 𝕜)) (p : CrossedProjections α T.T ι) :
    finiteOrbitBott v (finiteOrbitCell w p) = finiteOrbitCell w (crossedBott v p) := by
  have h : crossedBott v (finiteOrbitEval (finiteOrbitCell w p)) =
      finiteOrbitEval (finiteOrbitCell w (crossedBott v p)) := by
    rw [finiteOrbitEval_cell, finiteOrbitEval_cell, crossedPushProjection_bott]
  exact (congrArg (finiteOrbitRepresent (α := α) (ι := Next 𝕜 ι ⊕ Next 𝕜 ι)) h).trans
    (finiteOrbitRepresent_eval _)

theorem continuous_finiteOrbitBott : Continuous fun z :
    Euclid (B 𝕜) × FiniteOrbitCoend α (Proper.Simplex G) ι => finiteOrbitBott z.1 z.2 := by
  let F : (Euclid (B 𝕜) × FiniteOrbitCoend α (Proper.Simplex G) ι) →
      (Euclid (B 𝕜) × CrossedProjections α (Proper.Simplex G) ι) := fun z => (z.1, finiteOrbitEval z.2)
  have hF : Continuous F := continuous_fst.prodMk (continuous_finiteOrbitEval.comp continuous_snd)
  let B : (Euclid (B 𝕜) × CrossedProjections α (Proper.Simplex G) ι) →
      CrossedProjections α (Proper.Simplex G) (Next 𝕜 ι ⊕ Next 𝕜 ι) := fun z => crossedBott z.1 z.2
  have hB : Continuous B := continuous_crossedBott
  change Continuous (finiteOrbitRepresent ∘ B ∘ F)
  exact continuous_finiteOrbitRepresent.comp (hB.comp hF)

def finiteOrbitSystem (α : IsometricAction 𝕜 G A) (b : Proper.Simplex G) :
    BottSystem 𝕜 (CrossedProduct α) where
  Space a := FiniteOrbitCoend α (Proper.Simplex G) (Width 𝕜 a)
  topology _ := inferInstance
  base _ := finiteOrbitBasepoint b
  bott _ := finiteOrbitBott
  continuous_bott _ := continuous_finiteOrbitBott
  bott_base _ v := by rw [finiteOrbitBott, finiteOrbitBasepoint, finiteOrbitEval_represent, crossedBott_base]; rfl
  bott_outer a := by
    intro v hv p
    exact congrArg (finiteOrbitRepresent (α := α) (ι := Width 𝕜 (a+1)))
      (crossedBott_outer b hv (finiteOrbitEval p))
  forget _ := crossedUnposition ∘ finiteOrbitEval
  continuous_forget _ := continuous_crossedUnposition.comp continuous_finiteOrbitEval
  forget_base _ := by rw [Function.comp_apply, finiteOrbitBasepoint, finiteOrbitEval_represent, crossedUnposition_basepoint]
  forget_bott _ v p := by
    change crossedUnposition (finiteOrbitEval (finiteOrbitRepresent (crossedBott v (finiteOrbitEval p)))) = _
    rw [finiteOrbitEval_represent, crossedUnposition_bott]
    rfl

def finiteOrbitPositionMap (α : IsometricAction 𝕜 G A) (b : Proper.Simplex G) :
    BottSystem.CoeffMap (ContinuousAlgHom.id 𝕜 (CrossedProduct α))
      (finiteOrbitSystem α b) (crossedSystem α b) where
  stage _ := finiteOrbitEval
  continuous_stage _ := continuous_finiteOrbitEval
  stage_base a := finiteOrbitEval_represent (crossedBasepoint (α := α) (ι := Width 𝕜 a) b)
  stage_bott a v p := finiteOrbitEval_represent (crossedBott (ι := Width 𝕜 a) v (finiteOrbitEval p))
  stage_forget _ _ := Subtype.ext (Matrix.ext fun _ _ => rfl)

def positionFiniteOrbitMap (α : IsometricAction 𝕜 G A) (b : Proper.Simplex G) :
    BottSystem.CoeffMap (ContinuousAlgHom.id 𝕜 (CrossedProduct α))
      (crossedSystem α b) (finiteOrbitSystem α b) where
  stage _ := finiteOrbitRepresent
  continuous_stage _ := continuous_finiteOrbitRepresent
  stage_base _ := rfl
  stage_bott a v p :=
    congrArg (fun q : CrossedProjections α (Proper.Simplex G) (Width 𝕜 a) => finiteOrbitRepresent (crossedBott v q))
      (finiteOrbitEval_represent p).symm
  stage_forget _ p :=
    (congrArg crossedUnposition (finiteOrbitEval_represent p)).trans (Subtype.ext (Matrix.ext fun _ _ => rfl))

variable [NeZero (BottData.d 𝕜)]

def finiteOrbitPositionEquiv (α : IsometricAction 𝕜 G A) (b : Proper.Simplex G) (j : ℤ) :
    (finiteOrbitSystem α b).Limit j ≃+ (crossedSystem α b).Limit j where
  toFun := (finiteOrbitPositionMap α b).map j
  invFun := (positionFiniteOrbitMap α b).map j
  left_inv p := DFunLike.congr_fun ((finiteOrbitPositionMap α b).map_comp_eq_id
    (positionFiniteOrbitMap α b) (fun _ p => finiteOrbitRepresent_eval p) j) p
  right_inv p := DFunLike.congr_fun ((positionFiniteOrbitMap α b).map_comp_eq_id
    (finiteOrbitPositionMap α b) (fun _ p => finiteOrbitEval_represent p) j) p
  map_add' := map_add ((finiteOrbitPositionMap α b).map j)

theorem finiteOrbitPositionEquiv_assembly (α : IsometricAction 𝕜 G A) (b : Proper.Simplex G) (j : ℤ)
    (p : (finiteOrbitSystem α b).Limit j) :
    (crossedSystem α b).evaluate j (finiteOrbitPositionEquiv α b j p) = (finiteOrbitSystem α b).evaluate j p := by
  have h := (finiteOrbitPositionMap α b).map_evaluate j
  rw [TopK.map_id, AddMonoidHom.id_comp] at h
  exact DFunLike.congr_fun h p

variable [NeZero (BottData.c 𝕜)]

def finiteOrbitAssemblyEquiv_cstar {G A : Type} [Group G] [NormedRing A] [NormedAlgebra 𝕜 A]
    [CompleteSpace A] [StarRing A] [CStarRing A] (α : IsometricAction 𝕜 G A) (j : ℤ) :
    (finiteOrbitSystem α (Proper.center (⊥ : Subgroup G)).val).Limit j ≃+
      TopK.K 𝕜 (CrossedProduct α) j :=
  (finiteOrbitPositionEquiv α (Proper.center (⊥ : Subgroup G)).val j).trans (crossedAssemblyEquiv_cstar α j)

@[simp] theorem finiteOrbitAssemblyEquiv_cstar_apply {G A : Type} [Group G] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] [StarRing A] [CStarRing A]
    (α : IsometricAction 𝕜 G A) (j : ℤ)
    (p : (finiteOrbitSystem α (Proper.center (⊥ : Subgroup G)).val).Limit j) :
    finiteOrbitAssemblyEquiv_cstar α j p = (finiteOrbitSystem α (Proper.center (⊥ : Subgroup G)).val).evaluate j p :=
  finiteOrbitPositionEquiv_assembly α _ j p

end Bost.CoefficientAssembly
