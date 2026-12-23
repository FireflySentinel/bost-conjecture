module

public import Bost.CoefficientAssembly.Limit

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy

namespace Bost.CoefficientAssembly
open Spec GenLoop
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
variable {G : Type*} [Group G] {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra 𝕜 R]
variable {j : ℤ} {a : ℕ}

theorem atPoint_base {ι : Type} [Fintype ι] [DecidableEq ι] : (unpositionAtPoint (G := G) (R := R) (ι := ι)).symm
    (TopK.reference (Ell1 G R) ι) = basepoint (default : Pt) := by
  exact unpositionAtPoint.symm_apply_eq.mpr rfl

def atPointFamily (p : TopK.Family 𝕜 (Ell1 G R) j a) :
    Family (𝕜 := 𝕜) (G := G) (R := R) (default : Pt) j a :=
  Spec.post unpositionAtPoint.symm unpositionAtPoint.symm.continuous atPoint_base p

theorem image_atPoint (p : TopK.Family 𝕜 (Ell1 G R) j a) :
    image (atPointFamily p) = p :=
  GenLoop.ext _ _ fun t => unpositionAtPoint.apply_symm_apply (p t)

theorem atPoint_image (p : Family (𝕜 := 𝕜) (G := G) (R := R) (default : Pt) j a) :
    atPointFamily (image p) = p :=
  GenLoop.ext _ _ fun t => unpositionAtPoint.symm_apply_apply (p t)

theorem forgetAt_bijective (a : ℕ) :
    Function.Bijective (forgetAt (𝕜 := 𝕜) (G := G) (R := R) (default : Pt) j a) := by
  constructor
  · intro x y h
    obtain ⟨p, rfl⟩ := represents x
    obtain ⟨q, rfl⟩ := represents y
    change TopK.element (image p) = TopK.element (image q) at h
    have h' : GenLoop.Homotopic (atPointFamily (image p)) (atPointFamily (image q)) :=
      post_congr unpositionAtPoint.symm unpositionAtPoint.symm.continuous atPoint_base
        ((TopK.element_eq _ _).mp h)
    rw [atPoint_image, atPoint_image] at h'
    exact congrArg Additive.ofMul (Quotient.sound h')
  · intro x
    obtain ⟨p, rfl⟩ := TopK.represents x
    refine ⟨element (atPointFamily p), ?_⟩
    change TopK.element (image (atPointFamily p)) = TopK.element p
    rw [image_atPoint]

def terminalEquivalence :
    Limit (𝕜 := 𝕜) (G := G) (R := R) (default : Pt) j ≃+ TopK.K 𝕜 (Ell1 G R) j :=
  AddCommGroup.DirectLimit.congr (fun a => AddEquiv.ofBijective _ (forgetAt_bijective a))
    (fun a b h => AddMonoidHom.ext (forgetAt_transition a b h))

end Bost.CoefficientAssembly
