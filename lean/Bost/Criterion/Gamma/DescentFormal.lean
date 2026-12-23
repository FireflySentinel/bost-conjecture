module

public import Bost.Criterion.Gamma.Element
public import Bost.Criterion.Gamma.TensorAdditive

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Criterion.Gamma

open KK KK.Orbit KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X W P D : Obj.{u} ℂ G}

def descentOf (c : Obj.unit ⟶ P) (K : X.tensor P ⟶ D) : X ⟶ D :=
  (rightUnit X).inv ≫ tensorMor c X ≫ K

theorem comp_middle_add {C : Type*} [Category C] [Preadditive C] {a b c d : C} (f : a ⟶ b)
    (g g' : b ⟶ c) (h : c ⟶ d) : f ≫ (g + g') ≫ h = f ≫ g ≫ h + f ≫ g' ≫ h := by
  rw [Preadditive.add_comp, Preadditive.comp_add]

theorem tensorMor_add (c c' : Obj.unit ⟶ P) (B : Obj.{u} ℂ G) :
    tensorMor (c + c') B = tensorMor c B + tensorMor c' B :=
  (congrArg (fun m => (tensorFlipIso B Obj.unit).hom ≫ m ≫ (tensorFlipIso P B).hom)
    (tensorRight_map_add B c c')).trans (comp_middle_add _ _ _ _)

theorem descentOf_add (c c' : Obj.unit ⟶ P) (K : X.tensor P ⟶ D) :
    descentOf (c + c') K = descentOf c K + descentOf c' K := by
  unfold descentOf
  rw [tensorMor_add, Preadditive.add_comp, Preadditive.comp_add]

theorem square_chain {C : Type*} [Category C] {x w a b q q' d : C} (i : x ⟶ a) (i' : w ⟶ b)
    (f : w ⟶ x) (f' : b ⟶ a) (m : a ⟶ q) (m' : b ⟶ q') (t : q' ⟶ q) (k : q ⟶ d)
    (hi : i' ≫ f' = f ≫ i) (hm : f' ≫ m = m' ≫ t) : i' ≫ m' ≫ t ≫ k = f ≫ i ≫ m ≫ k := by
  rw [← Category.assoc m', ← hm, Category.assoc, ← Category.assoc i', hi, Category.assoc]

theorem descentOf_restrict (c : Obj.unit ⟶ P) (r : EquivHom W X) (K : X.tensor P ⟶ D)
    (L : W.tensor P ⟶ D) (h : ofHom (Obj.tensorRightHom P r) ≫ K = L) :
    descentOf c L = ofHom r ≫ descentOf c K := by
  have h' : L = (tensorRight P).map (ofHom r) ≫ K :=
    h.symm.trans (congrArg (· ≫ K) (tensorRight_map_hom P r).symm)
  rw [h']
  exact square_chain (rightUnit X).inv (rightUnit W).inv (ofHom r)
    ((tensorRight Obj.unit).map (ofHom r)) (tensorMor c X) (tensorMor c W)
    ((tensorRight P).map (ofHom r)) K (rightUnit_inv_naturality (ofHom r))
    (tensorMor_naturality c (ofHom r))

end Bost.Criterion.Gamma
