import Bost.OrHom.Isotropy
import Bost.OrHom.Terminal
import Bost.OrHom.Assembly

/-! # The orbit calculation and the map to the point -/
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

variable (s : Transport G b)

theorem orbit_lift_id :
    (orbitInclusion s 𝕜 j).comp (isotropyCone s 𝕜 j).lift = AddMonoidHom.id (H 𝕜 G O.T j) := by
  apply hom_ext
  intro a ι _ _ p
  rw [AddMonoidHom.comp_apply,isotropy_level,orbitInclusion_level,AddMonoidHom.id_apply]
  exact (s.section_stable (cellCone 𝕜 b j) a (readPi b p)).trans
    (congrArg (level a) (insertPi_readPi b p))

theorem orbit_project_id :
    (isotropyCone s 𝕜 j).lift.comp (orbitInclusion s 𝕜 j) =
      AddMonoidHom.id (StablePi 𝕜 (Stab G b) Pt j) := by
  apply stable_ext
  intro a ι _ _ p
  change (isotropyCone s 𝕜 j).lift (orbitInclusion s 𝕜 j (incl (a+1) (includePi (mark p)))) =
    incl (a+1) (includePi (mark p))
  rw [orbitInclusion_level,isotropy_level,readPi_insertPi,s.projectPi_sectionPi]

def orbitEquiv (s : Transport G b) (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    H 𝕜 G O.T j ≃+ StablePi 𝕜 (Stab G b) Pt j where
  toFun := (isotropyCone s 𝕜 j).lift
  invFun := orbitInclusion s 𝕜 j
  left_inv x := DFunLike.congr_fun (orbit_lift_id s) x
  right_inv x := DFunLike.congr_fun (orbit_project_id s) x
  map_add' := _root_.map_add _

def isotropy (O : Orbit G) (o : O.T) (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    H 𝕜 G O.T j ≃+ StablePi 𝕜 (Stab G o) Pt j :=
  orbitEquiv (canonicalTransport O o) 𝕜 j

def subgroupLoop (s : Transport G b) (p : Loops 𝕜 (Stab G b) Pt ι N) : Loops 𝕜 G Pt ι N :=
  erase ((collapse G O.T).loop (insertOrbit (s.spread p)))

omit [Fintype N] in
theorem subgroupLoop_matrix (p : Loops 𝕜 (Stab G b) Pt ι N) (x : N → I) :
    (subgroupLoop s p x).val.2 = (inc b).mapMatrix (p x).val.2 := s.section_matrix (p x)

def orbitCollapse (s : Transport G b) (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    StablePi 𝕜 (Stab G b) Pt j →+ StablePi 𝕜 G Pt j :=
  terminalEquiv.toAddMonoidHom.comp (((collapse G O.T).map 𝕜 j).comp
    (orbitEquiv s 𝕜 j).symm.toAddMonoidHom)

theorem orbitCollapse_level (a : ℕ) (p : Loops 𝕜 (Stab G b) Pt ι (axis 𝕜 j (a+1))) :
    orbitCollapse s 𝕜 j (incl (a+1) (Stage.ofLoop p).cls) =
      incl (a+1) (Stage.ofLoop (subgroupLoop s p)).cls := by
  change terminalEquiv ((collapse G O.T).map 𝕜 j
    (orbitInclusion s 𝕜 j (incl (a+1) (includePi (mark p))))) = _
  rw [orbitInclusion_level,s.sectionPi_mark,insert_cls,Arrow.map_loop,terminalEquiv_level]
  rfl

theorem orbitCollapse_unique (f : StablePi 𝕜 (Stab G b) Pt j →+ StablePi 𝕜 G Pt j)
    (hf : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : Loops 𝕜 (Stab G b) Pt ι (axis 𝕜 j (a+1))),
      ∃ q : Loops 𝕜 G Pt ι (axis 𝕜 j (a+1)),
        (∀ x, (q x).val.2 = (inc b).mapMatrix (p x).val.2) ∧
        f (incl (a+1) (Stage.ofLoop p).cls) = incl (a+1) (Stage.ofLoop q).cls) :
    f = orbitCollapse s 𝕜 j := by
  apply stable_ext
  intro a ι _ _ p
  obtain ⟨q,hq,he⟩ := hf a p
  have h : q = subgroupLoop s p := GenLoop.ext _ _ fun x =>
    Transport.pt_ext ((hq x).trans (subgroupLoop_matrix s p x).symm)
  rw [he,h,orbitCollapse_level]

end Bost.OrHom
