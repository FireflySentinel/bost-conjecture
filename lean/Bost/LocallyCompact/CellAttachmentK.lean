module

public import Bost.LocallyCompact.CellAttachment
public import Bost.Analytic.LinearSplitNonUnitalK

@[expose] public section

noncomputable section
open scoped ZeroAtInfty
open Set Bost.Analytic

namespace Bost.LocallyCompact.CellBoundary

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {S A : Type*} [NonUnitalNormedRing S] [NormedSpace 𝕜 S] [IsScalarTower 𝕜 S S]
  [SMulCommClass 𝕜 S S] [CompleteSpace S] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [NormedSpace ℝ A]

def AttachmentSections (b : S →ₙₐ[𝕜] C(boundary ι,A)) : Type _ := attachment b

variable (b : S →ₙₐ[𝕜] C(boundary ι,A))

instance : NonUnitalNormedRing (AttachmentSections b) := NonUnitalSubalgebra.nonUnitalNormedRing _
instance : NormedSpace 𝕜 (AttachmentSections b) := inferInstanceAs (NormedSpace 𝕜 (attachment b))
instance : IsScalarTower 𝕜 (AttachmentSections b) (AttachmentSections b) :=
  inferInstanceAs (IsScalarTower 𝕜 (attachment b) (attachment b))
instance : SMulCommClass 𝕜 (AttachmentSections b) (AttachmentSections b) :=
  inferInstanceAs (SMulCommClass 𝕜 (attachment b) (attachment b))

theorem subsingleton_attachmentK (b : S →ₙₐ[𝕜] C(boundary ι,A)) (hb : Continuous b) (j : ℤ)
    (hIdeal : Subsingleton (NonUnitalK 𝕜 (I := C₀(↥((boundary ι)ᶜ),A)) j))
    (hQuotient : Subsingleton (NonUnitalK 𝕜 (I := S) j)) :
    Subsingleton (NonUnitalK 𝕜 (I := AttachmentSections b) j) := by
  letI : CompleteSpace (AttachmentSections b) := (isClosed_attachment b hb).completeSpace_coe
  exact subsingleton_nonUnitalK_of_linearSplit (𝕜 := 𝕜) (I := C₀(↥((boundary ι)ᶜ),A))
    (E := AttachmentSections b) (Q := S) (includeInterior b) (forgetCell b)
    (isometry_includeInterior b).isEmbedding (continuous_forgetCell b)
    (forgetCell_includeInterior b) (exists_includeInterior b) (sectionCell b)
    (continuous_sectionCell b hb) (sectionCell_zero b) (forgetCell_sectionCell b) j hIdeal hQuotient

end Bost.LocallyCompact.CellBoundary
