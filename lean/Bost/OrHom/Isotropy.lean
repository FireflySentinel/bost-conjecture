import Bost.OrHom.Cell

/-! # Stable K-theory over an isotropy group -/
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

omit [BottData 𝕜] [Fintype ι] [Fintype κ] in
theorem rename_base (r : Rename 𝕜 G ι κ) (i j : Slots ι) :
    base ι (Ell1 (Stab G b) 𝕜) i j = base κ (Ell1 (Stab G b) 𝕜) (r.e i) (r.e j) :=
  let d := canonicalTransport O b
  (d.down_base (fun _ => b) i j).symm.trans
    ((congrArg (d.down b b) (r.base_eq i j)).trans (d.down_base (fun _ => b) _ _))

omit [BottData 𝕜] in
theorem read_rename (r : Rename 𝕜 G ι κ) (x : Coend 𝕜 G O.T κ) (i j : Slots ι) :
    (s.project (coYoneda O ((changeIndex r).act x))).val.2 i j =
    (s.project (coYoneda O x)).val.2 (r.e i) (r.e j) := by
  obtain ⟨T,w,p,rfl⟩ := fromOrbit_surj x
  rfl

omit [Fintype N] in
theorem shrink_iso (r : Rename 𝕜 G ι κ) (p : OrbitLoop 𝕜 G O.T κ N) :
    Stage.Iso (s.shrink (readOrbit b (rename r p))) (s.shrink (readOrbit b p)) :=
  ⟨r.e,fun x => read_rename s r (p x),rename_base (b:=b) r,fun _ _ => Subsingleton.elim _ _⟩

def isotropyCone (s : Transport G b) (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    OrHom.Cone 𝕜 G O.T j (StablePi 𝕜 (Stab G b) Pt j) where
  value := fun a {_} [_] [_] p => (s.coefficients 𝕜 j).value a (readPi b p)
  mul := by
    intro a ι _ _ p q
    have h : readPi b (p*q) = readPi b p * readPi b q := Coeff.onPi_mul _ _ _ _ _
    rw [h]
    exact (s.coefficients 𝕜 j).mul _ _ _
  padR := by
    intro a ι κ _ _ _ _ p
    rw [read_cls,read_cls,read_right]
    exact (s.coefficients 𝕜 j).padR _ _
  padL := by
    intro a ι κ _ _ _ _ p
    rw [read_cls,read_cls,read_left]
    exact (s.coefficients 𝕜 j).padL _ _
  bott := by
    intro a ι _ _ p
    change (s.coefficients 𝕜 j).value (a+1) (Coeff.cls (readOrbit b (susp p))) =
      (s.coefficients 𝕜 j).value a (Coeff.cls (readOrbit b p))
    exact (congrArg (fun z => (s.coefficients 𝕜 j).value (a+1) (Coeff.cls z))
      (read_susp p b)).trans ((s.coefficients 𝕜 j).bott a _)

def cellCone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (b : O.T) (j : ℤ) :
    Coeff.Cone 𝕜 G b j (H 𝕜 G O.T j) where
  value := fun a {_} [_] [_] p => level a (insertPi p)
  mul := by
    intro a ι _ _ p q
    have h : insertPi (p*q) = insertPi p * insertPi q := Coeff.onPi_mul _ _ _ _ _
    rw [h,level_mul]
  padR := by
    intro a ι κ _ _ _ _ p
    rw [insert_cls,insert_cls,insert_right,level_right]
  padL := by
    intro a ι κ _ _ _ _ p
    rw [insert_cls,insert_cls,insert_left,level_left]
  bott := by
    intro a ι _ _ p
    change level (j:=j) (a+1) (cls (insertOrbit (Coeff.susp p))) = level a (cls (insertOrbit p))
    exact (congrArg (fun z => level (j:=j) (a+1) (cls z)) (insert_susp p)).trans (level_susp a _)

def orbitInclusion (s : Transport G b) (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    StablePi 𝕜 (Stab G b) Pt j →+ H 𝕜 G O.T j := (s.pullCone (cellCone 𝕜 b j)).lift

theorem isotropy_level (a : ℕ) (p : OrbitPi 𝕜 G O.T ι (axis 𝕜 j (a+1))) :
    (isotropyCone s 𝕜 j).lift (level a p) = incl (a+1) (includePi (s.projectPi (readPi b p))) :=
  (isotropyCone s 𝕜 j).lift_level a p

theorem orbitInclusion_level (a : ℕ) (p : PiN 𝕜 (Stab G b) Pt ι (axis 𝕜 j (a+1))) :
    orbitInclusion s 𝕜 j (incl (a+1) (includePi p)) = level a (insertPi (s.sectionPi p)) :=
  (s.pullCone (cellCone 𝕜 b j)).lift_apply a p

end Bost.OrHom
