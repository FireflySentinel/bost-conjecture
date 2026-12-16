import Bost.DL.Blocks

/-! # Fixed-point weights of the individual orbits -/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


/-- The fixed points of the subgroup `H`. -/
abbrev Fixed (X : Type*) [MulAction G X] (H : Subgroup G) :=
  {x : X // ∀ g ∈ H, g • x = x}

instance : ContinuousConstSMul G (EFin G) := ⟨fun g => EFin.continuous_smul' continuous_id g⟩
instance : ContinuousConstSMul G Pt := ⟨fun _ => continuous_id⟩

namespace Diagram
open Classical
variable (D : Diagram G ι) (a : D.Orbits)

def arrow (i : D.Fiber a) : G :=
  Classical.choose ((D.orb_eq i (D.root a)).mp (i.2.trans (D.root a).2.symm))

omit [Fintype ι] in
theorem arrow_spec (i : D.Fiber a) : (i,D.arrow a i,D.root a) ∈ (D.part a).arrows :=
  Classical.choose_spec ((D.orb_eq i (D.root a)).mp (i.2.trans (D.root a).2.symm))

omit [Fintype ι] in
theorem arrow_marks (i : D.Fiber a) :
    (D.part a).marks i = D.arrow a i • (D.part a).marks (D.root a) :=
  ((D.part a).transport _ _ _).mpr (D.arrow_spec a i)

omit [Fintype ι] in
theorem arrow_iff (i : D.Fiber a) (g : G) (j : D.Fiber a) :
    (i,g,j) ∈ (D.part a).arrows ↔
      (D.arrow a i)⁻¹ * g * D.arrow a j ∈ D.stabilizer a := by
  rw [← (D.part a).transport, D.arrow_marks a i,D.arrow_marks a j,
    stabilizer, MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
    inv_smul_eq_iff, eq_comm]

def weightOrbitEquiv :
    Weight X (D.part a) ≃ Fixed X (D.stabilizer a) where
  toFun l := ⟨l.1 (D.root a),fun g hg =>
    (show l.1 (D.root a) = g • l.1 (D.root a) from
      l.2 (a := (D.root a,g,D.root a)) (((D.part a).transport _ _ _).mp (Eq.symm hg))).symm⟩
  invFun x := ⟨fun i => D.arrow a i • x.1,by
    rintro ⟨i,g,j⟩ h
    have hh := x.2 _ ((D.arrow_iff a i g j).mp h)
    rw [mul_smul,mul_smul,inv_smul_eq_iff] at hh
    exact hh.symm⟩
  left_inv l := Subtype.ext (funext fun i =>
    (show l.1 i = D.arrow a i • l.1 (D.root a) from
      l.2 (a := (i,D.arrow a i,D.root a)) (D.arrow_spec a i)).symm)
  right_inv x := Subtype.ext (x.2 _ (D.arrow_marks a (D.root a)).symm)

def weightOrbit [ContinuousConstSMul G X] :
    Weight X (D.part a) ≃ₜ Fixed X (D.stabilizer a) where
  toEquiv := D.weightOrbitEquiv a
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_apply (D.root a)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_subtype_val.const_smul (D.arrow a i)

def fixedWeight [ContinuousConstSMul G X] :
    Weight X D ≃ₜ (∀ a, Fixed X (D.stabilizer a)) :=
  D.weightHomeo.trans (Homeomorph.piCongrRight (fun a => D.weightOrbit a))

end Diagram
end Bost.DL
