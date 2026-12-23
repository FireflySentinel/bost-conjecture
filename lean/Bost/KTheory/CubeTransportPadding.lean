module

public import Bost.KTheory.ProjectionTransport
public import Bost.KTheory.LoopPadding

@[expose] public noncomputable section
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop Bost.KTheory.Toeplitz
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory.CubeTransport

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {N : Type}
set_option backward.isDefEq.respectTransparency false
local notation "Z" => (N→I)×I


def right {p : Cubes R ι (N⊕B ℂ)} (T : CubeTransport p) (κ : Type) [Fintype κ] [DecidableEq κ] :
    CubeTransport (Cubes.right κ p) where
  u := ⟨fun w=>paddedUnit κ (T.u w),(continuous_paddedUnit (A:=R) κ).comp T.u.continuous⟩
  zero := fun z=>by change paddedUnit κ (T.u (0,z))=1; rw [T.zero,paddedUnit_one]
  intertwine := fun w=>by
    change (paddedUnit κ (T.u w)).val*base (ι⊕κ) R=
      (blockSum (p (clutchCube w.1 w.2)) (reference R κ)).val*(paddedUnit κ (T.u w)).val
    exact paddedUnit_intertwines_aux (T.u w) (p (clutchCube w.1 w.2)) (T.intertwine w)
  side := fun x t hx s=>by change paddedUnit κ (T.u (s,x,t))=1; rw [T.side x t hx,paddedUnit_one]

omit [NormedAlgebra ℂ R] in
theorem right_topLoop {p : Cubes R ι (N⊕B ℂ)} (T : CubeTransport p) (z : Z) :
    (T.right κ).topLoop z=padLoopUnit κ (T.topLoop z) := by
  apply Units.ext
  change (paddedUnit κ (T.u (1,z))).val.toBlocks₁₁=fromBlocks (T.u (1,z)).val.toBlocks₁₁ 0 0 1
  exact paddedUnit_upper _

def reindexed {p : Cubes R ι (N⊕B ℂ)} (T : CubeTransport p) (e : ι≃κ) :
    CubeTransport (Cubes.inCoords e p) where
  u := ⟨fun w=>reindexLoopUnit (pair e) (T.u w),(continuous_reindexLoopUnit (pair e)).comp T.u.continuous⟩
  zero := fun z=>by change reindexLoopUnit (pair e) (T.u (0,z))=1; rw [T.zero]; exact map_one _
  intertwine := fun w=>by
    let φ := Matrix.reindexRingEquiv R (pair e)
    have hb : φ (base ι R)=base κ R := congrArg Subtype.val (relabel_ref e)
    change φ (T.u w).val*base κ R=φ (p (clutchCube w.1 w.2)).val*φ (T.u w).val
    rw [← hb,← map_mul,← map_mul,T.intertwine]
  side := fun x t hx s=>by change reindexLoopUnit (pair e) (T.u (s,x,t))=1; rw [T.side x t hx]; exact map_one _

omit [NormedAlgebra ℂ R] in
theorem reindexed_topLoop {p : Cubes R ι (N⊕B ℂ)} (T : CubeTransport p) (e : ι≃κ) (z : Z) :
    (T.reindexed e).topLoop z=reindexLoopUnit e (T.topLoop z) := by
  apply Units.ext
  rfl

theorem exists_bott (p : Cubes R ι N) [Fintype N] :
    ∃ T : CubeTransport (Cubes.inCoords (clutchIndices ι) (Cubes.susp (𝕜:=ℂ) p)),
      ∀ x t,T.topLoop (x,t)=clutchDiagUnit
        (projectionLoopUnit (p x) (cubeCircle t)*(projectionLoopUnit (reference R ι) (cubeCircle t))⁻¹) 1 := by
  obtain ⟨U,h0,hU,hs,ht⟩ := complexBottClutchTransport p
  let T : CubeTransport (Cubes.susp (𝕜:=ℂ) p) := ⟨U,h0,hU,hs⟩
  refine ⟨T.reindexed (clutchIndices ι),?_⟩
  intro x t
  rw [reindexed_topLoop]
  apply Units.ext
  exact ht x t

end Bost.KTheory.CubeTransport
