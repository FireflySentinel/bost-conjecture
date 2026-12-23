module

public import Bost.Criterion.Haar.Extract
public import Bost.Criterion.Haar.CrossedMatrix
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open Universal ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := 𝕜) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact (E)

local notation "H₁" => {z : V.H // ‖z‖ = 1}
local notation "T" => tmul (𝕜 := 𝕜) B V.H

open scoped InnerProductSpace

variable {ι : Type*} (b : HilbertBasis ι 𝕜 V.H)

theorem exists_pointed_basis : ∃ (s : Set V.H) (b : HilbertBasis s 𝕜 V.H) (p : s),
    b p = V.unit := by
  have ho : Orthonormal 𝕜 (fun x : ({V.unit} : Set V.H) => x.val) := by
    constructor
    · rintro ⟨x,hx⟩
      exact (congrArg norm (Set.mem_singleton_iff.mp hx)).trans V.norm_unit
    · intro x y h
      exact False.elim (h (Subsingleton.elim _ _))
  obtain ⟨s,b,h,hb⟩ := ho.exists_hilbertBasis_extension
  exact ⟨s,b,⟨V.unit,h (Set.mem_singleton _)⟩,congrFun hb _⟩

def dir (i : ι) : H₁ := ⟨b i, b.orthonormal.1 i⟩

local notation "u₀" => dir V b
local notation "c₀" => (fun k => create (pointV V ((u₀) k)) X)
local notation "d₀" => (fun k => annihilate (pointV V ((u₀) k)) X)
local notation "el" => (fun k l => elementary V X ((u₀) k) ((u₀) l))
local notation "ex" => (fun k l => extractEntry V X ((u₀) k) ((u₀) l))

theorem point_diag (i : ι) (a : B) : (d₀) i ((c₀) i a) = a :=
  annihilate_create (pointV V ((u₀) i)) X a

theorem point_off {i j : ι} (h : i ≠ j) (a : B) : (d₀) i ((c₀) j a) = 0 := by
  rw [point_product]
  change ⟪b i,b j⟫_𝕜 • a = 0
  rw [b.orthonormal.2 h,zero_smul]

theorem elementary_mul (i j k : ι) (a c : B) :
    (el) i j a * (el) j k c = (el) i k (a*c) := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change ((el) i j a).val.val (((el) j k c).val.val x) = ((el) i k (a*c)).val.val x
  rw [elementary_apply, elementary_apply, elementary_apply, point_diag, mul_assoc]

theorem elementary_zero (i j k l : ι) (a c : B) (h : j ≠ k) :
    (el) i j a * (el) k l c = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change ((el) i j a).val.val (((el) k l c).val.val x) = 0
  rw [elementary_apply, elementary_apply, point_off V X b h, mul_zero, map_zero]

theorem read_elementary (i j k l : ι) (a c : B) :
    (ex) i j ((el) k l a) * c = (d₀) i ((c₀) k (a * (d₀) l ((c₀) j c))) :=
  readEntry_apply V X ((u₀) i) ((u₀) j) ((el) k l a) c

theorem extract_same (i j : ι) (a : B) : (ex) i j ((el) i j a) = a := by
  apply (left_isometry X).injective
  apply ContinuousLinearMap.ext
  intro c
  rw [selfLeft_apply,selfLeft_apply,read_elementary,point_diag,point_diag]

theorem extract_diff (i j k l : ι) (a : B) (h : (i,j) ≠ (k,l)) :
    (ex) i j ((el) k l a) = 0 := by
  apply (left_isometry X).injective
  apply ContinuousLinearMap.ext
  intro c
  rw [selfLeft_apply,selfLeft_apply,read_elementary,zero_mul]
  by_cases hi : i = k
  · have hj : l ≠ j := fun he => h (Prod.ext hi he.symm)
    rw [point_off V X b hj,mul_zero,map_zero,map_zero]
  · rw [point_off V X b hi]

def basisFamily : MatrixFamily 𝕜 B K ι where
  includeEntry := el
  extract := ex
  mul := elementary_mul V X b
  orthogonal := elementary_zero V X b
  extract_entry := extract_same V X b
  extract_other := extract_diff V X b

end Bost.Criterion.Haar
