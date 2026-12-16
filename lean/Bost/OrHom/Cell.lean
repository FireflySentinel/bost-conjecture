import Bost.OrHom.Functor
import Bost.Coeff.Weights

/-! # The coefficient system evaluated on an orbit -/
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

theorem orbit_unit (O : Orbit G) (b : O.T) :
    cell (identity O) (baseR 𝕜 G b ι) = unitAt 𝕜 G O.T ι :=
  cell_unit _ rfl

theorem coY_base (b : O.T) :
    coYoneda O (unitAt 𝕜 G O.T ι) = baseR 𝕜 G b ι := by
  rw [← orbit_unit O b]
  rfl

def insertOrbit (p : RLoop 𝕜 G b ι N) : OrbitLoop 𝕜 G O.T ι N :=
  post (cell (identity O)) (cell_cont _) (orbit_unit O b) p

def readOrbit (b : O.T) (p : OrbitLoop 𝕜 G O.T ι N) : RLoop 𝕜 G b ι N :=
  post (coYoneda O) (coYoneda O).continuous (coY_base b) p

def insertPi : RPi 𝕜 G b ι N → OrbitPi 𝕜 G O.T ι N :=
  onPi N (cell (identity O)) (cell_cont _) (orbit_unit O b)

def readPi (b : O.T) : OrbitPi 𝕜 G O.T ι N → RPi 𝕜 G b ι N :=
  onPi N (coYoneda O) (coYoneda O).continuous (coY_base b)

omit [Fintype N] in
theorem insert_cls (p : RLoop 𝕜 G b ι N) : insertPi (Coeff.cls p) = cls (insertOrbit p) := rfl
omit [Fintype N] in
theorem read_cls (b : O.T) (p : OrbitLoop 𝕜 G O.T ι N) :
    readPi b (cls p) = Coeff.cls (readOrbit b p) := rfl

omit [Fintype N] in
theorem read_insert (p : RLoop 𝕜 G b ι N) : readOrbit b (insertOrbit p) = p :=
  GenLoop.ext _ _ fun x => (coYoneda O).apply_symm_apply (p x)

omit [Fintype N] in
theorem insert_read (b : O.T) (p : OrbitLoop 𝕜 G O.T ι N) : insertOrbit (readOrbit b p) = p :=
  GenLoop.ext _ _ fun x => (coYoneda O).symm_apply_apply (p x)

omit [Fintype N] in
theorem readPi_insertPi (p : RPi 𝕜 G b ι N) : readPi b (insertPi p) = p := by
  induction p using Quotient.inductionOn with
  | _ p => exact congrArg Coeff.cls (read_insert p)

omit [Fintype N] in
theorem insertPi_readPi (b : O.T) (p : OrbitPi 𝕜 G O.T ι N) : insertPi (readPi b p) = p := by
  induction p using Quotient.inductionOn with
  | _ p => exact congrArg cls (insert_read b p)

omit [BottData 𝕜] in
theorem change_objectR (p : Reduced 𝕜 G O.T ι) (b t : O.T) :
    extendRR κ b p = extendRR κ t p := by
  have e := extendRR_map (ι:=ι) (κ:=κ) id (fun _ _ => rfl) b t p
  have h {ι : Type} [Fintype ι] [DecidableEq ι] (q : Reduced 𝕜 G O.T ι) :
      Strict.map id (fun _ _ => rfl) q = q := (coYoneda O).apply_symm_apply q
  rwa [h,h] at e

omit [BottData 𝕜] in
theorem change_objectL (p : Reduced 𝕜 G O.T ι) (b t : O.T) :
    extendLR κ b p = extendLR κ t p := by
  have e := extendLR_map (ι:=ι) (κ:=κ) id (fun _ _ => rfl) b t p
  have h {ι : Type} [Fintype ι] [DecidableEq ι] (q : Reduced 𝕜 G O.T ι) :
      Strict.map id (fun _ _ => rfl) q = q := (coYoneda O).apply_symm_apply q
  rwa [h,h] at e

omit [Fintype N] in
theorem insert_right (p : RLoop 𝕜 G b ι N) :
    insertOrbit (Coeff.right κ p) = OrHom.right κ (insertOrbit p) :=
  GenLoop.ext _ _ fun x => congrArg (cell (identity O)) (change_objectR (p x) b _)

omit [Fintype N] in
theorem insert_left (p : RLoop 𝕜 G b ι N) :
    insertOrbit (Coeff.left κ p) = OrHom.left κ (insertOrbit p) :=
  GenLoop.ext _ _ fun x => congrArg (cell (identity O)) (change_objectL (p x) b _)

omit [Fintype N] in
theorem insert_susp (p : RLoop 𝕜 G b ι N) :
    insertOrbit (Coeff.susp p) = OrHom.susp (insertOrbit p) := GenLoop.ext _ _ fun _ => rfl

omit [Fintype N] in
theorem read_right (p : OrbitLoop 𝕜 G O.T ι N) (b : O.T) :
    readOrbit b (right κ p) = Coeff.right κ (readOrbit b p) := by
  rw [← read_insert (Coeff.right κ _),insert_right,insert_read]

omit [Fintype N] in
theorem read_left (p : OrbitLoop 𝕜 G O.T ι N) (b : O.T) :
    readOrbit b (left κ p) = Coeff.left κ (readOrbit b p) := by
  rw [← read_insert (Coeff.left κ _),insert_left,insert_read]

omit [Fintype N] in
theorem read_susp (p : OrbitLoop 𝕜 G O.T ι N) (b : O.T) :
    readOrbit b (susp p) = Coeff.susp (readOrbit b p) := by
  rw [← read_insert (Coeff.susp _),insert_susp,insert_read]

end Bost.OrHom
