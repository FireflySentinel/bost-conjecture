module

public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

namespace Bost.Analytic

variable {𝕜 V X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem intertwines_of_denseRange (J : V →L[𝕜] X) (hJ : DenseRange J)
    (F : X →L[𝕜] Y) (S : X →L[𝕜] X) (T : Y →L[𝕜] Y)
    (h : ∀ x, F (S (J x)) = T (F (J x))) (x : X) : F (S x) = T (F x) := by
  let L := F.comp S
  let R := T.comp F
  have hEq : L ∘ J = R ∘ J := funext h
  exact congrFun (hJ.equalizer L.continuous R.continuous hEq) x

end Bost.Analytic
