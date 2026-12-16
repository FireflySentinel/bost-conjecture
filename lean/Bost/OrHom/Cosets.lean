import Bost.OrHom.Stabilizer

/-! # The orbit G/U and inclusion of the Banach algebra of U -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

open Coeff
variable {O : Orbit G} {b : O.T}

/-- The orbit `G/U`. -/
def cosets (U : Subgroup G) : Orbit G where
  T := G ⧸ U
  trans x y := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G y x
    exact ⟨g,hg.symm⟩

def root (U : Subgroup G) : (cosets U).T := ((1 : G) : G ⧸ U)

theorem coset_stabilizer (U : Subgroup G) : Stab G (root U) = U := MulAction.stabilizer_quotient U

def identify (b : O.T) (U : Subgroup G) (h : Stab G b = U)
    (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    H 𝕜 G O.T j ≃+ StablePi 𝕜 U Pt j :=
  (isotropy O b 𝕜 j).trans (AddEquiv.cast (M:=fun V : Subgroup G => StablePi 𝕜 V Pt j) h)

def cosetEquiv (U : Subgroup G) (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    H 𝕜 G (cosets U).T j ≃+ StablePi 𝕜 U Pt j :=
  identify (O:=cosets U) (root U) U (coset_stabilizer U) 𝕜 j

theorem identify_formula (b : O.T) (U : Subgroup G) (h : Stab G b = U)
    (a : ℕ) (p : Loops 𝕜 U Pt ι (axis 𝕜 j (a+1))) :
    ∃ q : Loops 𝕜 G Pt ι (axis 𝕜 j (a+1)),
      (∀ x, (q x).val.2 = (Ell1.ofSubgroup 𝕜 U).mapMatrix (p x).val.2) ∧
      terminalEquiv ((collapse G O.T).map 𝕜 j
        ((identify b U h 𝕜 j).symm (incl (a+1) (Stage.ofLoop p).cls))) =
        incl (a+1) (Stage.ofLoop q).cls := by
  subst U
  let s := canonicalTransport O b
  exact ⟨subgroupLoop s p,subgroupLoop_matrix s p,orbitCollapse_level s a p⟩

theorem coset_formula (U : Subgroup G) (a : ℕ) (p : Loops 𝕜 U Pt ι (axis 𝕜 j (a+1))) :
    ∃ q : Loops 𝕜 G Pt ι (axis 𝕜 j (a+1)),
      (∀ x, (q x).val.2 = (Ell1.ofSubgroup 𝕜 U).mapMatrix (p x).val.2) ∧
      terminalEquiv ((collapse G (cosets U).T).map 𝕜 j
        ((cosetEquiv U 𝕜 j).symm (incl (a+1) (Stage.ofLoop p).cls))) =
        incl (a+1) (Stage.ofLoop q).cls :=
  identify_formula (O:=cosets U) (root U) U (coset_stabilizer U) a p

theorem coset_contractible (U : Subgroup G) [Finite U] :
    ContractibleSpace (Weight (cosets U) (Proper.Simplex G)) := by
  let s := canonicalTransport (cosets U) (root U)
  have : Finite (Stab G (root U)) := by rw [coset_stabilizer]; infer_instance
  exact (s.weights (X:=Proper.Simplex G)).contractibleSpace_iff.mpr
    (Proper.contractible_fixed (Stab G (root U)))

theorem coset_empty (U : Subgroup G) [Infinite U] :
    IsEmpty (Weight (cosets U) (Proper.Simplex G)) := by
  let s := canonicalTransport (cosets U) (root U)
  have : Infinite (Stab G (root U)) := by rw [coset_stabilizer]; infer_instance
  exact ⟨fun v => (Proper.empty_fixed _).false (s.weightEquiv v)⟩

end Bost.OrHom
