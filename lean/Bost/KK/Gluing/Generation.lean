module

public import Bost.KK.Gluing.Module
public import Bost.KK.Descent.Push
public import Bost.Analytic.HilbertModuleCountableGeneration

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

open Set TopologicalSpace
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C D L : Obj.{u} 𝕜 G}

variable {M : HilbertModule.{_,_,u} 𝕜 B.alg.carrier} {N : HilbertModule.{_,_,u} 𝕜 C.alg.carrier}
  {R : HilbertModule.{_,_,u} 𝕜 L.alg.carrier} {P : Diagram D B C L}

theorem separable_module (B : Obj.{u} 𝕜 G) (M : HilbertModule.{_,_,u} 𝕜 B.alg.carrier) (hM : M.CountablyGenerated) :
    SeparableSpace M.V := by
  obtain ⟨v,hv⟩ := hM
  let S : ℕ → Set M.V := fun n => range fun b : B.alg.carrier => M.right b (v n)
  have hs (n : ℕ) : IsSeparable (S n) := by
    change IsSeparable (range (M.right.flip (v n)))
    rw [← image_univ]
    exact (isSeparable_univ_iff.mpr inferInstance).image (M.right.flip (v n)).continuous
  have hS : (⋃ n, S n) = {z : M.V | ∃ n b, M.right b (v n) = z} := by
    ext z
    simp only [S, mem_iUnion, mem_range, mem_ofPred_eq]
  have hd : Dense (Submodule.span 𝕜 (⋃ n, S n) : Set M.V) := hS.symm ▸ hv
  have hsep := (IsSeparable.iUnion hs).span (R := 𝕜)
  have hwhole : IsSeparable (univ : Set M.V) := hd.closure_eq ▸ hsep.closure
  exact isSeparable_univ_iff.mp hwhole

theorem Matching.generated (H : Matching P M N R) (hM : M.CountablyGenerated)
    (hN : N.CountablyGenerated) : H.moduleObj.CountablyGenerated := by
  let := separable_module B M hM
  let := separable_module C N hN
  let := UniformSpace.secondCountable_of_separable M.V
  let := UniformSpace.secondCountable_of_separable N.V
  let : SeparableSpace H.moduleObj.V := inferInstanceAs (SeparableSpace H.vectors)
  obtain ⟨W,hW,hd⟩ := exists_countable_dense H.moduleObj.V
  apply H.moduleObj.countablyGenerated_of_countable_span hW
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb⟩ := exists_right_near D H.moduleObj x ε hε
    exact ⟨_, ⟨b,rfl⟩, by rwa [dist_eq_norm]⟩
  exact hd.mono fun x hx => Submodule.subset_span (Or.inl hx)

end Bost.KK.Gluing
