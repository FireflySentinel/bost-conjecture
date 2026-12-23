module

public import Bost.CoefficientAssembly.TransportThickAppend
public import Bost.CoefficientAssembly.TransportStabilization

@[expose] public section

noncomputable section
open scoped Classical Topology unitInterval
open CategoryTheory CategoryTheory.Idempotents Bost.CoefficientAssembly

namespace Bost.CrossedProduct.TransportThickNerve

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}

def complementPath (b : Proper.Simplex G) (p : TransportIdempotents α (Proper.Simplex G)) :
    Path (vertex (transportIdempotentEquiv (transportSum p (transportComplement p))).2)
      (vertex (transportIdempotentEquiv (transportUnit (α := α) (fun _ : Fin p.of.X.size => b))).2) := by
  let z := p.of.X.position
  let U := unitPositionPath (α := α) b z
  let h₁ := arrowPath _ _ (transportComplementIso p)
  refine h₁.trans ⟨⟨fun t => vertex (U t), (continuous_vertex _).comp U.continuous⟩, ?_, ?_⟩
  · exact congrArg vertex (unitPositionPath_zero b z)
  · exact congrArg vertex (unitPositionPath_one b z)

end Bost.CrossedProduct.TransportThickNerve
