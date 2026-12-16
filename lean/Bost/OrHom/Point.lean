import Bost.OrHom.Functor

/-! # Evaluation at a point and block stabilization -/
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

theorem forget_right (x : Coend 𝕜 G Pt ι) :
    pointEquiv ((padR 𝕜 G ι κ).act x) = block (pointEquiv x) (origin _ _ _ _) := by
  obtain ⟨O,v,p,rfl⟩ := fromOrbit_surj x
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)

theorem forget_left (x : Coend 𝕜 G Pt ι) :
    pointEquiv ((padL 𝕜 G ι κ).act x) = block (origin _ _ _ _) (pointEquiv x) := by
  obtain ⟨O,v,p,rfl⟩ := fromOrbit_surj x
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)

theorem forget_beta (v : Euclid (B 𝕜)) (x : Coend 𝕜 G Pt ι) :
    pointEquiv ((beta G ι v).act x) = structureMap (pointEquiv x) v := by
  obtain ⟨O,w,p,rfl⟩ := fromOrbit_surj x
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)

omit [BottData 𝕜] in
theorem forget_rename (r : Rename 𝕜 G ι κ) (x : Coend 𝕜 G Pt κ) (i j : Slots ι) :
    (pointEquiv ((changeIndex r).act x)).val.2 i j = (pointEquiv x).val.2 (r.e i) (r.e j) := by
  obtain ⟨O,w,p,rfl⟩ := fromOrbit_surj x
  rfl

def erase (p : OrbitLoop 𝕜 G Pt ι N) : Loops 𝕜 G Pt ι N :=
  post pointEquiv pointEquiv.continuous unit_pt p

theorem lift_unit : pointEquiv.symm (origin 𝕜 G Pt ι) = unitAt _ _ _ _ :=
  pointEquiv.symm_apply_eq.mpr unit_pt.symm

def put (p : Loops 𝕜 G Pt ι N) : OrbitLoop 𝕜 G Pt ι N :=
  post pointEquiv.symm pointEquiv.symm.continuous lift_unit p

def erasePi : OrbitPi 𝕜 G Pt ι N → PiN 𝕜 G Pt ι N :=
  onPi N pointEquiv pointEquiv.continuous unit_pt

def putPi : PiN 𝕜 G Pt ι N → OrbitPi 𝕜 G Pt ι N :=
  onPi N pointEquiv.symm pointEquiv.symm.continuous lift_unit

omit [Fintype N] in
theorem erase_cls (p : OrbitLoop 𝕜 G Pt ι N) : erasePi (cls p) = mark (erase p) := rfl
omit [Fintype N] in
theorem put_mark (p : Loops 𝕜 G Pt ι N) : putPi (mark p) = cls (put p) := rfl

omit [Fintype N] in
theorem erase_put (p : Loops 𝕜 G Pt ι N) : erase (put p) = p :=
  GenLoop.ext _ _ fun x => pointEquiv.apply_symm_apply (p x)

omit [Fintype N] in
theorem put_erase (p : OrbitLoop 𝕜 G Pt ι N) : put (erase p) = p :=
  GenLoop.ext _ _ fun x => pointEquiv.symm_apply_apply (p x)

omit [Fintype N] in
theorem erasePi_putPi (p : PiN 𝕜 G Pt ι N) : erasePi (putPi p) = p := by
  induction p using Quotient.inductionOn with
  | _ p => exact congrArg mark (erase_put p)

omit [Fintype N] in
theorem putPi_erasePi (p : OrbitPi 𝕜 G Pt ι N) : putPi (erasePi p) = p := by
  induction p using Quotient.inductionOn with
  | _ p => exact congrArg cls (put_erase p)

omit [Fintype N] in
theorem erase_right (p : OrbitLoop 𝕜 G Pt ι N) :
    erase (right κ p) = join (erase p) (GenLoop.const : Loops _ _ _ κ _) :=
  GenLoop.ext _ _ fun x => forget_right (p x)

omit [Fintype N] in
theorem erase_left (p : OrbitLoop 𝕜 G Pt ι N) :
    erase (left κ p) = join (GenLoop.const : Loops _ _ _ κ _) (erase p) :=
  GenLoop.ext _ _ fun x => forget_left (p x)

omit [Fintype N] in
theorem erase_susp (p : OrbitLoop 𝕜 G Pt ι N) :
    erase (susp p) = suspend (erase p) :=
  GenLoop.ext _ _ fun x => forget_beta (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i)))

omit [Fintype N] in
theorem erase_iso (r : Rename 𝕜 G ι κ) (p : OrbitLoop 𝕜 G Pt κ N) :
    Stage.Iso (erase (rename r p)) (erase p) :=
  ⟨r.e,fun x => forget_rename r (p x),r.base_eq,fun _ _ => Subsingleton.elim _ _⟩

omit [Fintype N] in
theorem put_right (p : Loops 𝕜 G Pt ι N) :
    put (join p (GenLoop.const : Loops _ _ _ κ _)) = right κ (put p) := by
  rw [← put_erase (right κ _),erase_right,erase_put]

omit [Fintype N] in
theorem put_left (p : Loops 𝕜 G Pt ι N) :
    put (join (GenLoop.const : Loops _ _ _ κ _) p) = left κ (put p) := by
  rw [← put_erase (left κ _),erase_left,erase_put]

omit [Fintype N] in
theorem put_susp (p : Loops 𝕜 G Pt ι N) :
    put (suspend p) = susp (put p) := by
  rw [← put_erase (susp _),erase_susp,erase_put]

end Bost.OrHom
