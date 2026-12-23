module

public import Bost.Criterion.Universal.ModuleCornerFunctor
public import Bost.Criterion.Universal.SelfCompact
public import Bost.KK.Descent.Factorization.Matrix2

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Universal

open KK Statement KK.Factorization Analytic

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] {F : StarObj.{u} 𝕜 G ⥤ D}
  (hH : HomotopyInvariant F) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "Q₂" => Matrix2.obj X
local notation "M" => compactObj (selfEquivariantModule X.alg.action)
local notation "D₀" => Matrix2.cornerData X 0
local notation "D₁" => Matrix2.cornerData X 1
local notation "i" => selfEmbedding (D₀)
local notation "j" => selfEmbedding (D₁)

include hH in
theorem matrix2_corners_eq :
    F.map (X:=X) (Y:=Q₂) (Matrix2.corner X 0)=F.map (X:=X) (Y:=Q₂) (Matrix2.corner X 1) := by
  have h₀ : ∀ x, (i).adjoint ((j).map x)=0 := by
    intro x
    change Matrix2.vectorOut X 0 (Matrix2.vectorIn X 1 x)=0
    rw [Matrix2.out_in,ite_eq_right (by decide)]
  have h₁ : ∀ x, (j).adjoint ((i).map x)=0 := by
    intro x
    change Matrix2.vectorOut X 1 (Matrix2.vectorIn X 0 x)=0
    rw [Matrix2.out_in,ite_eq_right (by decide)]
  have h := ModuleEmbedding.orthogonal_corner_eq hH (i) (j) h₀ h₁
  let a : EquivHom X M := selfCompactHom X
  let b₀ : EquivHom M Q₂ := (i).corner
  let b₁ : EquivHom M Q₂ := (j).corner
  have e₀ : a.comp b₀=Matrix2.corner X 0 := selfEmbedding_corner (D₀)
  have e₁ : a.comp b₁=Matrix2.corner X 1 := selfEmbedding_corner (D₁)
  have h₀' : F.map (X:=X) (Y:=M) a≫F.map (X:=M) (Y:=Q₂) b₀=F.map (X:=X) (Y:=Q₂) (Matrix2.corner X 0) :=
    (F.map_comp (X:=X) (Y:=M) (Z:=Q₂) a b₀).symm.trans (congrArg (fun z : EquivHom X Q₂ => F.map (X:=X) (Y:=Q₂) z) e₀)
  have h₁' : F.map (X:=X) (Y:=M) a≫F.map (X:=M) (Y:=Q₂) b₁=F.map (X:=X) (Y:=Q₂) (Matrix2.corner X 1) :=
    (F.map_comp (X:=X) (Y:=M) (Z:=Q₂) a b₁).symm.trans (congrArg (fun z : EquivHom X Q₂ => F.map (X:=X) (Y:=Q₂) z) e₁)
  exact h₀'.symm.trans ((congrArg (fun z => F.map (X:=X) (Y:=M) a≫z) h).trans h₁')

end Bost.Criterion.Universal
