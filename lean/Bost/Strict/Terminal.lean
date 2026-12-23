module

public import Bost.Strict.Induce

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

universe u

def terminal (G : Type u) [Group G] : Orbit G where
  T := PUnit.{u+1}
  action := {smul := fun _ x => x,one_smul := fun _ => rfl,mul_smul := fun _ _ _ => rfl}
  inhabited := ⟨PUnit.unit⟩
  trans := fun x y => ⟨1,Subsingleton.elim x y⟩

def finalArrow (T : Orbit G) : Arrow T (terminal G) := ⟨fun _ => PUnit.unit,fun _ _ => rfl⟩
def onlyWeight (T : Orbit G) : Weight T Pt := ⟨fun _ => default,fun _ _ => rfl⟩

omit [BottData 𝕜] in
theorem terminal_cell {T : Orbit G} (v : Weight T Pt) (p : Reduced 𝕜 G T.T ι) :
    cell v p = cell (onlyWeight (terminal G)) (map (finalArrow T).val (finalArrow T).property p) := by
  have h : v = pull (finalArrow T) (onlyWeight (terminal G)) :=
    Subtype.ext (funext fun _ => Subsingleton.elim _ _)
  rw [h,cell_bal]

def erasePt (x : Coend 𝕜 G Pt ι) : Idems 𝕜 G Pt ι :=
  ⟨(fun _ => default,matrix (eval x)),by
    obtain ⟨T,v,p,rfl⟩ := fromOrbit_surj x
    exact p.property.1,fun _ _ _ _ => rfl⟩

def liftPt (p : Idems 𝕜 G Pt ι) : Coend 𝕜 G Pt ι :=
  cell (onlyWeight (terminal G)) (map (fun _ => PUnit.unit) (fun _ _ => rfl) (reduce p))

omit [BottData 𝕜] in
theorem erasePt_cont : Continuous (erasePt (𝕜 := 𝕜) (G := G) (ι := ι)) := by
  let : DiscreteTopology Pt := inferInstanceAs (DiscreteTopology Unit)
  exact (continuous_const.prodMk (cont_matrix.comp eval_discrete)).subtype_mk _

omit [BottData 𝕜] in
theorem liftPt_cont : Continuous (liftPt (𝕜 := 𝕜) (G := G) (ι := ι)) :=
  (cell_cont _).comp ((cont_map (fun _ : Pt => (PUnit.unit : (terminal G).T))
    (fun _ _ => rfl) continuous_const).comp cont_reduce)

def pointEquiv : Coend 𝕜 G Pt ι ≃ₜ Idems 𝕜 G Pt ι where
  toFun := erasePt
  invFun := liftPt
  left_inv x := by
    obtain ⟨T,v,p,rfl⟩ := fromOrbit_surj x
    exact (terminal_cell v (reduce p)).symm
  right_inv p := Subtype.ext (Prod.ext (funext fun _ => Subsingleton.elim _ _) rfl)
  continuous_toFun := erasePt_cont
  continuous_invFun := liftPt_cont

def toPoint : Coend 𝕜 G (EFin G) ι → Coend 𝕜 G Pt ι :=
  induce (fun _ => default) (fun _ _ => rfl)

omit [BottData 𝕜] in
theorem point_induced (x : Coend 𝕜 G (EFin G) ι) : point x = pointEquiv (toPoint x) := by
  obtain ⟨T,v,p,rfl⟩ := fromOrbit_surj x
  exact Subtype.ext (Prod.ext rfl (rep_from v p).1)

end Bost.Strict
