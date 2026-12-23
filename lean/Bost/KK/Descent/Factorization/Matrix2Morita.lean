module

public import Bost.KK.Descent.Factorization.Matrix2
public import Bost.Criterion.Universal.Morita

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace

namespace Bost.KK.Factorization.Matrix2

open Analytic Statement KK.Group Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)

local notation "M" => (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier))
local notation "S" => (sumModule (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)) (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)))
local notation "K" => compact (E X)

set_option backward.isDefEq.respectTransparency false

section Morita

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem corner_isIso (i : Fin 2) : IsIso (ofHom (corner X i)) := (cornerData X i).corner_isIso

theorem corner_eq : ofHom (corner X 0)=ofHom (corner X 1) := by
  let r := cls ((cornerData X 0).moritaCycle)
  have h₁ : ofHom (corner X 1) ≫ r = 𝟙 X := (cornerData X 1).morita_left_inverse
  have hr : r ≫ ofHom (corner X 0) = 𝟙 (obj X) := (cornerData X 0).morita_right_inverse
  calc ofHom (corner X 0) = 𝟙 X ≫ ofHom (corner X 0) := (Category.id_comp _).symm
    _ = _ := by rw [← h₁,Category.assoc,hr,Category.comp_id]

end Morita

def blockDiagonal (a b : X.alg.carrier) : K :=
  ofEntries X (fun i j => if i=j then (if i=0 then a else b) else 0)

private theorem entry_blockDiagonal (a b : X.alg.carrier) (i j : Fin 2) :
    entry X (blockDiagonal X a b) i j = if i=j then (if i=0 then a else b) else 0 :=
  entry_ofEntries X _ i j

private theorem blockDiagonal_zero : blockDiagonal X 0 0 = 0 := by
  apply entry_ext X
  intro i j
  rw [entry_blockDiagonal,entry_zero]
  simp

private theorem blockDiagonal_add (a b c d : X.alg.carrier) :
    blockDiagonal X (a+c) (b+d) = blockDiagonal X a b+blockDiagonal X c d := by
  apply entry_ext X
  intro i j
  rw [entry_add X (blockDiagonal X a b) (blockDiagonal X c d) i j]
  simp only [entry_blockDiagonal]
  split_ifs <;> simp

private theorem blockDiagonal_smul (r : 𝕜) (a b : X.alg.carrier) :
    blockDiagonal X (r • a) (r • b) = r • blockDiagonal X a b := by
  apply entry_ext X
  intro i j
  rw [entry_smul X r (blockDiagonal X a b) i j]
  simp only [entry_blockDiagonal]
  split_ifs <;> simp

private theorem blockDiagonal_mul (a b c d : X.alg.carrier) :
    blockDiagonal X (a*c) (b*d) = blockDiagonal X a b*blockDiagonal X c d := by
  apply entry_ext X
  intro i j
  rw [entry_mul X (blockDiagonal X a b) (blockDiagonal X c d) i j]
  simp only [Fin.sum_univ_two,entry_blockDiagonal]
  fin_cases i <;> fin_cases j <;> simp

private theorem blockDiagonal_star (a b : X.alg.carrier) :
    blockDiagonal X (star a) (star b) = star (blockDiagonal X a b) := by
  apply entry_ext X
  intro i j
  rw [entry_star X (blockDiagonal X a b) i j]
  simp only [entry_blockDiagonal]
  fin_cases i <;> fin_cases j <;> simp

private theorem blockDiagonal_equivariant (h : G) (a b : X.alg.carrier) :
    blockDiagonal X (X.alg.action h a) (X.alg.action h b) =
      compactAction (E X) h (blockDiagonal X a b) := by
  apply entry_ext X
  intro i j
  rw [entry_equivariant X (blockDiagonal X a b) h i j]
  simp only [entry_blockDiagonal]
  split_ifs <;> simp

variable {A C : Obj.{u} 𝕜 G}

def matrixSum (f : EquivHom A X) (g : EquivHom C X) : EquivHom (prodObj A C) (obj X) where
  toHom :=
    { toFun := fun a => blockDiagonal X (f.toHom a.1) (g.toHom a.2)
      map_zero' := by
        change blockDiagonal X (f.toHom 0) (g.toHom 0)=0
        rw [map_zero,map_zero,blockDiagonal_zero]
      map_add' a b := by
        change blockDiagonal X (f.toHom (a.1+b.1)) (g.toHom (a.2+b.2)) = _
        rw [map_add,map_add]
        exact blockDiagonal_add X _ _ _ _
      map_smul' r a := by
        change blockDiagonal X (f.toHom (r • a.1)) (g.toHom (r • a.2)) = _
        rw [map_smul,map_smul]
        exact blockDiagonal_smul X _ _ _
      map_mul' a b := by
        change blockDiagonal X (f.toHom (a.1*b.1)) (g.toHom (a.2*b.2)) = _
        rw [map_mul,map_mul]
        exact blockDiagonal_mul X _ _ _ _
      map_star' a := by
        change blockDiagonal X (f.toHom (star a.1)) (g.toHom (star a.2)) = _
        rw [map_star,map_star]
        exact blockDiagonal_star X _ _ }
  equivariant h a := by
    change blockDiagonal X (f.toHom (A.alg.action h a.1)) (g.toHom (C.alg.action h a.2)) = _
    rw [f.equivariant,g.equivariant]
    exact blockDiagonal_equivariant X h _ _

theorem corner_entry (i j k : Fin 2) (a : X.alg.carrier) : entry X ((corner X k).toHom a) i j=if i=k ∧ j=k then a else 0 := by
  apply selfLeft_injective X
  rw [selfLeft_entry]
  apply ContinuousLinearMap.ext
  intro b
  change vectorOut X i (vectorIn X k (a*vectorOut X k (vectorIn X j b))) = _
  rw [out_in,out_in]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [selfLeft_apply]

set_option backward.isDefEq.respectTransparency true in
theorem matrixSum_inl (f : EquivHom A X) (g : EquivHom C X) :
    (prodInl A C).comp (matrixSum X f g)=f.comp (corner X 0) := by
  apply EquivHom.ext; intro a; apply entry_ext X; intro i j
  change entry X (blockDiagonal X (f.toHom a) (g.toHom 0)) i j = entry X ((corner X 0).toHom (f.toHom a)) i j
  rw [entry_blockDiagonal,corner_entry,map_zero]
  fin_cases i <;> fin_cases j <;> simp

set_option backward.isDefEq.respectTransparency true in
theorem matrixSum_inr (f : EquivHom A X) (g : EquivHom C X) :
    (prodInr A C).comp (matrixSum X f g)=g.comp (corner X 1) := by
  apply EquivHom.ext; intro a; apply entry_ext X; intro i j
  change entry X (blockDiagonal X (f.toHom 0) (g.toHom a)) i j = entry X ((corner X 1).toHom (g.toHom a)) i j
  rw [entry_blockDiagonal,corner_entry,map_zero]
  fin_cases i <;> fin_cases j <;> simp

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem matrixSum_class (f : EquivHom A X) (g : EquivHom C X) :
    ofHom (matrixSum X f g)=ofHom (prodFst A C)≫ofHom f≫ofHom (corner X 0)+
      ofHom (prodSnd A C)≫ofHom g≫ofHom (corner X 1) := by
  have h₁ : ofHom (prodInl A C) ≫ ofHom (matrixSum X f g) =
      ofHom f ≫ ofHom (corner X 0) :=
    (ofHom_comp _ _).symm.trans ((congrArg ofHom (matrixSum_inl X f g)).trans (ofHom_comp _ _))
  have h₂ : ofHom (prodInr A C) ≫ ofHom (matrixSum X f g) =
      ofHom g ≫ ofHom (corner X 1) :=
    (ofHom_comp _ _).symm.trans ((congrArg ofHom (matrixSum_inr X f g)).trans (ofHom_comp _ _))
  calc
    _ = 𝟙 (prodObj A C) ≫ ofHom (matrixSum X f g) := (Category.id_comp _).symm
    _ = _ := by
      rw [← prod_sum A C,Preadditive.add_comp]
      simp only [Category.assoc,h₁,h₂]

end Bost.KK.Factorization.Matrix2
