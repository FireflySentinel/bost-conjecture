module

public import Bost.KK.InductionTensorFlipCore
public import Bost.KK.External.TensorObject
public import Bost.KK.External.TensorZero
public import Bost.MeyerNest.KKCone.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Bost.KK

open External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (A B : Obj.{u} ℂ G)

def tensorFlipHom : EquivHom (A.tensor B) (B.tensor A) :=
  ⟨flipTensor,flipTensor_equivariant A.alg.action B.alg.action⟩

def tensorFlipIso : A.tensor B ≅ B.tensor A :=
  Bost.MeyerNest.KKCone.isoOfBijective (tensorFlipHom A B) flipTensor_bijective

theorem tensorObj_isZero_right (hB : IsZero B) : IsZero (A.tensor B) :=
  (tensorObj_isZero_left A B hB).of_iso (tensorFlipIso A B)

end Bost.KK
