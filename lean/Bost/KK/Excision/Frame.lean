module

public import Bost.KK.Excision.Coordinates

@[expose] public noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Bost.KK.Excision

open BottMatrix Statement

structure Frame where
  w : openCube 8 → Fin 8 → ℝ
  continuous : Continuous w
  radius_le : ∀ x, radiusSq (w x) ≤ 1
  boundary : Tendsto (fun x => radiusSq (w x)) (cocompact (openCube 8)) (𝓝 1)

end Bost.KK.Excision
