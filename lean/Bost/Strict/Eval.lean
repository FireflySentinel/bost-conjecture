import Bost.Strict.Orbit
open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc


omit [Fintype ι] in
theorem used_base (i : Slots ι) : ¬Used (base ι (Ell1 G 𝕜)) i :=
  fun ⟨_,h⟩ => h.elim (fun e => e rfl) (fun e => e rfl)

theorem map_matrix {T U : Type*} [MulAction G T] [MulAction G U]
    (f : T → U) (hf : ∀ (g : G) t, f (g • t) = g • f t) (y : Reduced 𝕜 G T ι) :
    matrix (map f hf y) = matrix y := by
  induction y using Quotient.inductionOn with | _ y => rfl

omit [TopologicalSpace X] in
theorem base_eq {y z : Reduced 𝕜 G X ι} (hy : matrix y = base ι _) (hz : matrix z = base ι _) :
    y = z := by
  induction y using Quotient.inductionOn with | _ y =>
    induction z using Quotient.inductionOn with | _ z =>
      change y.val.2 = _ at hy
      exact Quotient.sound ⟨hy.trans hz.symm,fun i hi => (used_base i (hy ▸ hi)).elim⟩

def evalRaw (a : Raw 𝕜 G X ι) := map a.2.1.val a.2.1.property a.2.2

/-- The map from the balanced product to the idempotents over the transport groupoid of `X`. -/
def eval : Coend 𝕜 G X ι → Reduced 𝕜 G X ι :=
  Quot.lift evalRaw (by
    intro a b h
    cases h with
    | bal a v y =>
      induction y using Quotient.inductionOn with | _ y => rfl
    | pt a b ha hb =>
      exact base_eq ((map_matrix _ _ _).trans ha) ((map_matrix _ _ _).trans hb))

def fromOrbit {T : Orbit G} (v : Weight T X) (p : Idems 𝕜 G T.T ι) : Coend 𝕜 G X ι :=
  Quot.mk _ ⟨T,v,reduce p⟩

omit [TopologicalSpace X] in
theorem fromOrbit_surj (z : Coend 𝕜 G X ι) :
    ∃ (T : Orbit G) (v : Weight T X) (p : Idems 𝕜 G T.T ι), z = fromOrbit v p := by
  induction z using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨T,v,u⟩
    induction u using Quotient.inductionOn with
    | _ p => exact ⟨T,v,p,rfl⟩

def orbitIn (x : EFin G) : Weight (Orbit.atPoint x) (EFin G) :=
  ⟨fun t => t.val,fun _ _ => rfl⟩

def orbitFactor {T : Orbit G} (v : Weight T (EFin G)) (t : T.T) :
    Arrow T (Orbit.atPoint (v.val t)) :=
  ⟨fun a => ⟨v.val a,by
    obtain ⟨g,rfl⟩ := T.trans a t
    exact ⟨g,(v.property _ _).symm⟩⟩,fun _ _ => Subtype.ext (v.property _ _)⟩

theorem factor {T : Orbit G} (v : Weight T (EFin G)) (p : Idems 𝕜 G T.T ι) (t : T.T) :
    fromOrbit v p = fromOrbit (orbitIn (v.val t)) (push (orbitFactor v t).val (orbitFactor v t).property p) :=
  Quot.sound (Rel.bal (orbitFactor v t) (orbitIn (v.val t)) (reduce p))

theorem orbit_inj (x : EFin G) (y z : Idems 𝕜 G (Orbit.atPoint x).T ι)
    (h : eval (fromOrbit (orbitIn x) y) = eval (fromOrbit (orbitIn x) z)) :
    fromOrbit (orbitIn x) y = fromOrbit (orbitIn x) z := by
  have e : Equal (push (orbitIn x).val (orbitIn x).property y)
    (push (orbitIn x).val (orbitIn x).property z) := reduce_eq.mp h
  have he : reduce y = reduce z := reduce_eq.mpr ⟨e.1,fun i hi => Subtype.ext (e.2 i hi)⟩
  unfold fromOrbit
  rw [he]

end Bost.Strict
