module

public import Bost.KK.ScalarIndex.MatrixRepresentation
public import Bost.Analytic.Unitization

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

theorem dense_products (b : B) :
    b ∈ closure (Submodule.span 𝕜 (Set.range fun p : B × B => p.1*star p.2) : Set B) := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
  let : IsScalarTower ℝ 𝕜 B := IsScalarTower.restrictScalars ℝ 𝕜 _
  let : IsScalarTower ℝ B B := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
  let : SMulCommClass ℝ B B := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
  exact mem_closure_span_mul_star_rclike (Fact.out : IsCStar 𝕜 B) b

def idealEntryCLM (i j : ι) : B →L[𝕜] ((H).V →L[𝕜] (H).V) :=
  ((compL 𝕜 (H).V B (H).V) (Coproduct.inj E i)).comp
    (((compL 𝕜 (H).V B B).flip (Coproduct.proj E j)).comp (ContinuousLinearMap.mul 𝕜 B))

theorem idealEntry_apply (i j : ι) (a : B) (x : (H).V) :
    idealEntryCLM B ι i j a x = Coproduct.inj E i (a * Coproduct.proj E j x) := rfl

theorem idealEntry_rankOne (i j : ι) (x y : B) :
    idealEntryCLM B ι i j (x * star y) = (H).rankOne (Coproduct.inj E i x) (Coproduct.inj E j y) := by
  ext z
  rw [idealEntry_apply,HilbertModule.rankOne_apply,Coproduct.inner_inj,Coproduct.right_inj]
  change Coproduct.inj E i ((x*star y) * Coproduct.proj E j z) =
    Coproduct.inj E i (x * (star y * Coproduct.proj E j z))
  rw [mul_assoc]

theorem idealEntry_mem_compact (i j : ι) (b : B) :
    idealEntryCLM B ι i j b ∈ (H).compactOperators := by
  let F := idealEntryCLM (𝕜 := 𝕜) B ι i j
  let K := (H).compactOperators
  have hs : Submodule.span 𝕜 (Set.range fun p : B × B => p.1*star p.2) ≤ K.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change idealEntryCLM B ι i j (x*star y) ∈ K
    rw [idealEntry_rankOne]
    exact (H).rankOne_mem_compact _ _
  exact closure_minimal (fun a ha => hs ha)
    ((H).isClosed_compactOperators.preimage F.continuous)
    (dense_products B b)

theorem matrixEntry_mem_compact (i j : ι) (a : Unitization 𝕜 B) (ha : a.fst=0) :
    matrixEntryCLM B ι i j a ∈ (H).compactOperators := by
  have h : matrixEntryCLM B ι i j a = idealEntryCLM B ι i j a.snd := by
    apply ContinuousLinearMap.ext
    intro x
    change Coproduct.inj E i ((unitizedAdj B a).val (Coproduct.proj E j x)) = _
    rw [unitizedAdj_apply,ha,zero_smul,zero_add,idealEntry_apply]
  rw [h]
  exact idealEntry_mem_compact B ι i j a.snd

variable [Fintype ι]

theorem matrixAdj_mem_compact (m : Matrix ι ι (Unitization 𝕜 B)) (hm : ∀ i j, (m i j).fst=0) :
    (matrixAdjHom B ι m).val ∈ (H).compactOperators := by
  let val := ((H).adjointable.val).toAddMonoidHom
  change val (∑ i : ι, ∑ j : ι, matrixEntryAdj B ι i j (m i j)) ∈ _
  simp only [map_sum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact matrixEntry_mem_compact B ι i j (m i j) (hm i j)

theorem matrixAdj_sub_mem_compact (m n : Matrix ι ι (Unitization 𝕜 B))
    (hm : ∀ i j, (m i j).fst=(n i j).fst) :
    (matrixAdjHom B ι m).val-(matrixAdjHom B ι n).val ∈ (H).compactOperators := by
  change (matrixAdjHom B ι m-matrixAdjHom B ι n).val ∈ _
  rw [← map_sub]
  apply matrixAdj_mem_compact
  intro i j
  change (m i j).fst-(n i j).fst=0
  rw [hm,sub_self]

end Bost.KK.ScalarIndex
