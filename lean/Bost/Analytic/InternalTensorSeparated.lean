module

public import Bost.Analytic.InternalTensorPositive
public import Mathlib.Analysis.CStarAlgebra.Module.Defs

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
  (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

abbrev separatedTensor := c.balancedTensor hunit M ⧸ c.tensorRadical hunit M

def pairingLinear (p : c.balancedTensor hunit M) : c.balancedTensor hunit M →ₗ[ℂ] C where
  toFun q := c.internalPairing hunit M p q
  map_add' := c.internalPairing_add_right hunit M p
  map_smul' r x := c.internalPairing_smul_right hunit M r p x

def separatedPairingRight (p : c.balancedTensor hunit M) : c.separatedTensor hunit M →ₗ[ℂ] C :=
  (c.tensorRadical hunit M).liftQ (c.pairingLinear hunit M p) (fun q hq => by
    change c.internalPairing hunit M p q = 0
    rw [← c.internalPairing_star hunit M q p, hq p, star_zero])

def separatedPairingConjugate (q : c.separatedTensor hunit M) : c.balancedTensor hunit M →ₗ[ℂ] C where
  toFun p := star (c.separatedPairingRight hunit M p q)
  map_add' p p' := Submodule.Quotient.induction_on _ q fun z => by
    change star (c.internalPairing hunit M (p + p') z) =
      star (c.internalPairing hunit M p z) + star (c.internalPairing hunit M p' z)
    rw [c.internalPairing_add_left, star_add]
  map_smul' r p := Submodule.Quotient.induction_on _ q fun z => by
    change star (c.internalPairing hunit M (r • p) z) = r • star (c.internalPairing hunit M p z)
    rw [c.internalPairing_smul_left, star_smul, star_star]

def separatedPairing (p q : c.separatedTensor hunit M) : C :=
  star ((c.tensorRadical hunit M).liftQ (c.separatedPairingConjugate hunit M q) (fun x hx =>
    Submodule.Quotient.induction_on _ q fun y => by
      change star (c.internalPairing hunit M x y) = 0
      rw [hx y, star_zero]) p)

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem separatedPairing_mk (p q : c.balancedTensor hunit M) :
    c.separatedPairing hunit M (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) =
      c.internalPairing hunit M p q := star_star _

def separatedRight (b : C) : c.separatedTensor hunit M →ₗ[ℂ] c.separatedTensor hunit M :=
  (c.tensorRadical hunit M).mapQ (c.tensorRadical hunit M) (c.internalRight hunit M b) (fun p hp q => by
    change c.internalPairing hunit M (c.internalRight hunit M b p) q = 0
    rw [← c.internalPairing_star hunit M q _, c.internalPairing_right,
      ← c.internalPairing_star hunit M p q, hp q, star_zero, zero_mul, star_zero])

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem separatedRight_mk (b : C) (p : c.balancedTensor hunit M) :
    c.separatedRight hunit M b (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (c.internalRight hunit M b p) := rfl

instance separatedSMulOpposite : SMul Cᵐᵒᵖ (c.separatedTensor hunit M) :=
  ⟨fun b => c.separatedRight hunit M b.unop⟩

instance separatedInner : Inner Cᵐᵒᵖ (c.separatedTensor hunit M) :=
  ⟨fun p q => MulOpposite.op (c.separatedPairing hunit M p q)⟩

instance separatedNorm : Norm (c.separatedTensor hunit M) :=
  CStarModule.norm Cᵐᵒᵖ

instance separatedCStarModule : CStarModule Cᵐᵒᵖ (c.separatedTensor hunit M) where
  toInner := c.separatedInner hunit M
  inner_add_right := fun {p q r} => Submodule.Quotient.induction_on _ p fun x =>
    Submodule.Quotient.induction_on _ q fun y => Submodule.Quotient.induction_on _ r fun z => by
      apply congrArg MulOpposite.op
      change c.separatedPairing hunit M (Submodule.Quotient.mk x) (Submodule.Quotient.mk (y + z)) =
        c.separatedPairing hunit M (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) +
          c.separatedPairing hunit M (Submodule.Quotient.mk x) (Submodule.Quotient.mk z)
      simp only [c.separatedPairing_mk, c.internalPairing_add_right]
  inner_self_nonneg := fun {p} => Submodule.Quotient.induction_on _ p fun x => by
    change 0 ≤ c.separatedPairing hunit M (Submodule.Quotient.mk x) (Submodule.Quotient.mk x)
    rw [c.separatedPairing_mk]
    exact c.internalPairing_nonneg hunit M x
  inner_self := fun {p} => Submodule.Quotient.induction_on _ p fun x => by
    change MulOpposite.op (c.separatedPairing hunit M (Submodule.Quotient.mk x) (Submodule.Quotient.mk x)) = 0 ↔ _
    rw [c.separatedPairing_mk, ← MulOpposite.op_zero, MulOpposite.op_inj,
      ← c.mem_tensorRadical, Submodule.Quotient.mk_eq_zero]
  inner_op_smul_right := fun {b p q} => Submodule.Quotient.induction_on _ p fun x =>
    Submodule.Quotient.induction_on _ q fun y => by
      apply congrArg MulOpposite.op
      change c.separatedPairing hunit M (Submodule.Quotient.mk x)
        (Submodule.Quotient.mk (c.internalRight hunit M b.unop y)) =
        c.separatedPairing hunit M (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) * b.unop
      simp only [c.separatedPairing_mk, c.internalPairing_right]
  inner_smul_right_complex := fun {r p q} => Submodule.Quotient.induction_on _ p fun x =>
    Submodule.Quotient.induction_on _ q fun y => by
      apply congrArg MulOpposite.op
      change c.separatedPairing hunit M (Submodule.Quotient.mk x) (Submodule.Quotient.mk (r • y)) =
        r • c.separatedPairing hunit M (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
      simp only [c.separatedPairing_mk, c.internalPairing_smul_right]
  star_inner p q := Submodule.Quotient.induction_on _ p fun x => Submodule.Quotient.induction_on _ q fun y => by
    apply congrArg MulOpposite.op
    change star (c.separatedPairing hunit M (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) =
      c.separatedPairing hunit M (Submodule.Quotient.mk y) (Submodule.Quotient.mk x)
    simp only [c.separatedPairing_mk, c.internalPairing_star]
  norm_eq_sqrt_norm_inner_self _ := rfl

instance separatedNormedAddCommGroup : NormedAddCommGroup (c.separatedTensor hunit M) :=
  NormedAddCommGroup.ofCore (CStarModule.normedSpaceCore Cᵐᵒᵖ)

instance separatedNormedSpace : NormedSpace ℂ (c.separatedTensor hunit M) :=
  NormedSpace.ofCore (CStarModule.normedSpaceCore Cᵐᵒᵖ)

end Bost.Analytic.KasparovCycle
