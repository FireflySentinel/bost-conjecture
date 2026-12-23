module

public import Bost.Strict.Zero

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

open scoped Classical

theorem raiseLoop {b : ℕ} (e : a ≤ b) (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (q : SLoop 𝕜 G κ (axis 𝕜 j (b+1))),
      level b q = level a p ∧ (Stage.ofLoop (dropS q)).cls =
        transition 𝕜 G (EFin G) j (a+1) (b+1) (Nat.succ_le_succ e) (Stage.ofLoop (dropS p)).cls := by
  induction b,e using Nat.le_induction with
  | base =>
    refine ⟨ι,inferInstance,inferInstance,p,rfl,?_⟩
    unfold transition
    rw [Nat.leRec_self]
    rfl
  | succ b h ih =>
    obtain ⟨κ,f,d,q,hq,e⟩ := ih
    refine ⟨Next 𝕜 κ,inferInstance,inferInstance,suspS q,(level_susp b q).trans hq,?_⟩
    have eq : transition 𝕜 G (EFin G) j (a+1) (b+2) (by omega) =
        (step j (b+1)).comp (transition 𝕜 G (EFin G) j (a+1) (b+1) (Nat.succ_le_succ h)) :=
      Nat.leRec_succ _ _ (Nat.succ_le_succ h)
    rw [eq,AddMonoidHom.comp_apply,← e]
    exact (Stage.shift_loop (dropS q)).symm

def Represented (x : GroupAt 𝕜 G j) :=
  ∃ (a : ℕ) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))),
    level a p = x

theorem rep_pi (p : SPi 𝕜 G ι (axis 𝕜 j (a+1))) : Represented (inS a p) :=
  Quotient.inductionOn p fun p => ⟨a,ι,inferInstance,inferInstance,p,rfl⟩

theorem rep_neg {x : GroupAt 𝕜 G j} (h : Represented x) : Represented (-x) := by
  obtain ⟨a,ι,f,d,p,rfl⟩ := h
  have he : inS a (smark p)⁻¹ = -level a p := by
    apply eq_neg_of_add_eq_zero_left
    rw [level,← inS_mul,inv_mul_cancel]
    exact (congrArg (inS a) (show (1 : SPi 𝕜 G ι (axis 𝕜 j (a+1))) = smark GenLoop.const from
      HomotopyGroup.one_def)).trans level_const
  rw [← he]
  exact rep_pi _

theorem rep_add {x y : GroupAt 𝕜 G j} (h : Represented x) (k : Represented y) :
    Represented (x+y) := by
  obtain ⟨a,ι,f,d,p,rfl⟩ := h
  obtain ⟨b,κ,g,e,q,rfl⟩ := k
  obtain ⟨ι',f',d',p',hp,_⟩ := raiseLoop (le_max_left a b) p
  obtain ⟨κ',g',e',q',hq,_⟩ := raiseLoop (le_max_right a b) q
  let z (τ : Type) [Fintype τ] [DecidableEq τ] : Loops 𝕜 G (EFin G) τ (axis 𝕜 j (max a b+1)) :=
    GenLoop.const
  rw [← hp,← hq,← level_padR _ p' (z κ') (fun _ => rfl),
    ← level_padL _ q' (z ι') (fun _ => rfl),level,level,← inS_mul]
  exact rep_pi _

theorem represented (x : GroupAt 𝕜 G j) : Represented x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction x using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0,Unit,inferInstance,inferInstance,GenLoop.const,level_const⟩
    | of v =>
      rcases v with ⟨a,ι,p⟩
      obtain ⟨u,rfl⟩ := packPi.surjective p
      exact rep_pi u
    | neg v h => exact rep_neg h
    | add x y h k => exact rep_add h k

end Bost.Strict
