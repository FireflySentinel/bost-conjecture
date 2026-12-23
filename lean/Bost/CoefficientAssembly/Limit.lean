module

public import Bost.CoefficientAssembly.Bott
public import Bost.CoefficientAssembly.BottSystem

@[expose] public section

noncomputable section

namespace Bost.CoefficientAssembly
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
variable {G : Type*} [Group G] {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra 𝕜 R]
variable {X : Type*} [TopologicalSpace X] [MulAction G X]
variable {j : ℤ} {a : ℕ} {x : X}

def positionedSystem (x : X) : BottSystem 𝕜 (Ell1 G R) where
  Space a := Projections G X R (Telescope.Width 𝕜 a)
  topology _ := inferInstance
  base _ := basepoint x
  bott _ := bott
  continuous_bott _ := continuous_bott
  bott_base _ := bott_base x
  bott_outer _ := bott_outer x
  forget _ := unposition
  continuous_forget _ := continuous_unposition
  forget_base _ := unposition_basepoint x
  forget_bott _ := unposition_bott

abbrev Family (x : X) (j : ℤ) (a : ℕ) :=
  (positionedSystem (𝕜 := 𝕜) (G := G) (R := R) x).Family j a

abbrev Stage (x : X) (j : ℤ) (a : ℕ) :=
  (positionedSystem (𝕜 := 𝕜) (G := G) (R := R) x).Stage j a

abbrev element (p : Family (𝕜 := 𝕜) (G := G) (R := R) x j a) :=
  (positionedSystem x : BottSystem 𝕜 (Ell1 G R)).element p

abbrev represents (p : Stage (𝕜 := 𝕜) (G := G) (R := R) x j a) :=
  (positionedSystem x : BottSystem 𝕜 (Ell1 G R)).represents p

variable [NeZero (BottData.d 𝕜)]

abbrev Limit (x : X) (j : ℤ) :=
  (positionedSystem (𝕜 := 𝕜) (G := G) (R := R) x).Limit j

abbrev image (p : Family (𝕜 := 𝕜) (G := G) (R := R) x j a) :=
  (positionedSystem x : BottSystem 𝕜 (Ell1 G R)).image p

abbrev forgetAt (x : X) (j : ℤ) (a : ℕ) :=
  (positionedSystem (𝕜 := 𝕜) (G := G) (R := R) x).forgetAt j a

abbrev forgetAt_transition (a b : ℕ) (h : a ≤ b)
    (z : Stage (𝕜 := 𝕜) (G := G) (R := R) x j a) :=
  (positionedSystem x : BottSystem 𝕜 (Ell1 G R)).forgetAt_transition a b h z

abbrev evaluate (x : X) (j : ℤ) :=
  (positionedSystem (𝕜 := 𝕜) (G := G) (R := R) x).evaluate j

end Bost.CoefficientAssembly
