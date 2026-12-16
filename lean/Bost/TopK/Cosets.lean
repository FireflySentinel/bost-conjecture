import Bost.TopK.Subgroup
import Bost.OrHom.Arrows

/-! # The assembly maps on orbits and conjugation of stabilizers -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

open Telescope OrHom Strict Coeff
variable {G : Type*} [Group G] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

/-- Evaluation on G/U is the K-theory homomorphism induced by the
inclusion of the ℓ¹ algebra of U in that of G. -/
theorem coset_evaluate (U : Subgroup G) (x : Limit 𝕜 G (cosets U).T j) :
    evaluate 𝕜 G (cosets U).T j x = map (inclusion 𝕜 U) j (cosetEquiv U x) := by
  obtain ⟨a,p,hp⟩ := exists_family (cosetEquiv U x)
  have h := congrArg toStable hp
  rw [cosetEquiv,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,AddEquiv.trans_apply,
    toStable_classOf] at h
  have hx := (OrHom.cosetEquiv U 𝕜 j).symm_apply_eq.mpr h.symm
  obtain ⟨q,hq,he⟩ := OrHom.coset_formula U a (asLoop p)
  have eq : q = asLoop (onFamily (inclusion 𝕜 U) p) := GenLoop.ext _ _ fun z =>
    Transport.pt_ext ((hq z).trans (asLoop_map (inclusion 𝕜 U) p z).symm)
  apply toStable.injective
  rw [toStable_evaluate,hp,map_classOf,toStable_classOf,← hx,he,eq]

/-- The homology of G/U is the K-theory of the ℓ¹ algebra of U, and evaluation on G/U is the
homomorphism induced by the inclusion of this algebra in that of G. -/
theorem coset_coefficients (U : Subgroup G) (j : ℤ) :
    ∃ e : Limit 𝕜 G (cosets U).T j ≃+ K 𝕜 (Ell1 U 𝕜) j,
      ∀ x, evaluate 𝕜 G (cosets U).T j x = map (inclusion 𝕜 U) j (e x) :=
  ⟨cosetEquiv U,coset_evaluate U⟩

variable {O P : Orbit G} {b : O.T} {c : P.T}

def atOrbit (s : Transport G b) :
    Limit 𝕜 G O.T j ≃+ K 𝕜 (Ell1 (Stab G b) 𝕜) j :=
  (Telescope.comparison.trans (OrHom.orbitEquiv s 𝕜 j)).trans toStable.symm

/-- On any orbit map the algebra map is determined by the corresponding
embedding of the two stabilizers. -/
theorem orbit_map (s : Transport G b) (t : Transport G c) (u : OrHom.Arrow G O.T P.T)
    (x : Limit 𝕜 G O.T j) :
    atOrbit t (induced 𝕜 j u x) =
      map (extendGroup 𝕜 (OrbitMap.embedding b t u) (OrbitMap.embedding_injective b t u)) j
        (atOrbit s x) := by
  let f := extendGroup 𝕜 (OrbitMap.embedding b t u) (OrbitMap.embedding_injective b t u)
  obtain ⟨a,p,hp⟩ := exists_family (atOrbit s x)
  have h := congrArg toStable hp
  rw [atOrbit,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,AddEquiv.trans_apply,
    toStable_classOf] at h
  have hx := (OrHom.orbitEquiv s 𝕜 j).symm_apply_eq.mpr h.symm
  obtain ⟨q,hq,he⟩ := OrbitMap.formula t u s a (asLoop p)
  have eq : q = asLoop (onFamily f p) := GenLoop.ext _ _ fun z =>
    Transport.pt_ext ((hq z).trans (asLoop_map f p z).symm)
  apply toStable.injective
  rw [hp,map_classOf,toStable_classOf,atOrbit,AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply,AddEquiv.trans_apply,Telescope.natural,← hx,he,eq]

end Bost.TopK
