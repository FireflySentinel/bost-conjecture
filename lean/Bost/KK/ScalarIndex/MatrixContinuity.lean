module

public import Bost.KK.ScalarIndex.MatrixCompact

@[expose] public noncomputable section

open ContinuousLinearMap Topology
open scoped Classical BigOperators

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

universe u

variable {𝕜 : Type} [RCLike 𝕜] (B : Type u) [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (ι : Type)

local notation "E" => copies (𝕜 := 𝕜) B ι
local notation "H" => freeModule (𝕜 := 𝕜) B ι

theorem matrixEntry_expand (i j : ι) (a : Unitization 𝕜 B) :
    matrixEntryCLM B ι i j a = a.fst • ((Coproduct.inj E i).comp (Coproduct.proj E j)) + idealEntryCLM B ι i j a.snd := by
  apply ContinuousLinearMap.ext
  intro x
  change Coproduct.inj E i ((unitizedAdj B a).val (Coproduct.proj E j x)) = _
  rw [unitizedAdj_apply,map_add,map_smul]
  rfl

variable {X : Type*} [TopologicalSpace X]

theorem continuous_matrixEntryCLM (i j : ι) (a : X → Unitization 𝕜 B)
    (hfst : Continuous (fun x => (a x).fst)) (hsnd : Continuous (fun x => (a x).snd)) :
    Continuous (fun x => matrixEntryCLM B ι i j (a x)) := by
  have hconst : Continuous (fun _ : X => (Coproduct.inj E i).comp (Coproduct.proj E j)) := continuous_const
  refine ((hfst.smul hconst).add ((idealEntryCLM (𝕜 := 𝕜) B ι i j).continuous.comp hsnd)).congr fun x => ?_
  exact (matrixEntry_expand B ι i j (a x)).symm

variable [Fintype ι]

theorem continuous_matrixAdj (m : X → Matrix ι ι (Unitization 𝕜 B))
    (hfst : ∀ i j, Continuous (fun x => (m x i j).fst))
    (hsnd : ∀ i j, Continuous (fun x => (m x i j).snd)) :
    Continuous (fun x => matrixAdjHom B ι (m x)) := by
  apply continuous_induced_rng.mpr
  let val := ((H).adjointable.val).toAddMonoidHom
  change Continuous (fun x => val (∑ i : ι,∑ j : ι,matrixEntryAdj B ι i j (m x i j)))
  simp only [map_sum]
  apply continuous_finsetSum _
  intro i _
  apply continuous_finsetSum _
  intro j _
  exact continuous_matrixEntryCLM B ι i j (fun x => m x i j) (hfst i j) (hsnd i j)

end Bost.KK.ScalarIndex
