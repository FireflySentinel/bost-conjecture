module

public import Bost.An.Ops.Irrel
public import Bost.An.Ops.Smooth

@[expose] public section

noncomputable section
open Function MeasureTheory
namespace Bost.An.Ops.Node
open Gr
variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

def chart (x : Node H) := History.atCut x.b x.tame x.l
def time (x : Node H) := x.v ∘ Reidx.shift x.l

def row (x : Node H) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ x.l) : Row H :=
  Row.atCut x.b x.tame x.v x.l (x.cuts.before x.hl) x.c I hI

def read (x : Node H) (u : space C p) := (space.rep u).atCut x.b x.tame x.l x.c x.v

theorem read_eq (x : Node H) (u : space C p) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ x.l) :
    x.read u I = u.val (x.row I hI) := by
  rw [read,State.atCut_apply _ _ _ _ _ (x.cuts.before x.hl) _ _ hI,(space.test _).read]
  rfl

def piece (z : Bool) (C : Conn H) (f : State H A) (x : History H) (g : H) :=
  if z then C.bend (x.extend g) (f.front x g) else f.transport C x g

def op (C : Conn H) (p : H → A) (z : Bool) :=
  if z then space.Y C p else (space.E : AddMonoid.End (space C p))

def form (C : Conn H) (z : Bool) (l : ℤ) (y : Node H) : Gr ℝ :=
  if z then C.y y.b l (l+1) y.v else 1

theorem piece_cd (z : Bool) (u : space C p) (x : History H) (g : H) :
    GCD 1 (piece z C (space.rep u) x g) := by
  have ht := (space.test u).gcd x g
  cases z
  · exact ht
  exact (((Kernel.cd_y C (x.tame_extend g) 0 1).of_le (by simp : (1:WithTop ℕ∞) ≤ (⊤ : ℕ∞))).mapHom
    _ (algebraMapCLM ℝ A).continuous).mul ht

theorem piece_top (z : Bool) (u : space C p) (x : History H) (g : H)
    (v : ℤ → ℝ) (ht : space.limit u ≤ v 1) : piece z C (space.rep u) x g v = 0 := by
  have he : (space.rep u).front x g v = 0 := by
    rw [State.front,pull,(space.test u).top,map_zero]
    simpa using ht
  cases z <;> simp [piece,Conn.bend,State.transport,Conn.along,he]

theorem piece_ioi (z : Bool) (u : space C p) (x : History H) (g : H)
    (v : ℤ → ℝ) (I : Finset ℤ) {B : ℝ} (hl : space.limit u ≤ B) (hb : v 0 ≤ B) :
    let f := fun t => piece z C (space.rep u) x g (update v 1 t) I
    IntegrableOn f (Set.Ioi (v 0)) ∧ (∫ t in v 0..B, f t) = ∫ t in Set.Ioi (v 0), f t := by
  let f := fun t => piece z C (space.rep u) x g (update v 1 t) I
  have he : Set.EqOn f 0 (Set.Ioi B) := by
    intro t ht
    have h : space.limit u ≤ update v 1 t 1 := by rw [update_self]; exact hl.trans (le_of_lt ht)
    exact congrArg (fun a : Gr A => a I) (piece_top (C:=C) z u x g _ h)
  have hz : IntegrableOn f (Set.Ioi B) :=
    (integrableOn_congr_fun he measurableSet_Ioi).mpr (integrable_zero _ _ _)
  have hi := (((piece_cd z u x g) I).differentiable_update le_rfl 1 v).continuous
    |>.intervalIntegrable (μ := volume) (v 0) B
  constructor
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hb]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi).union hz
  change (∫ t in v 0..B, f t) = ∫ t in Set.Ioi (v 0), f t
  rw [← intervalIntegral.integral_interval_add_Ioi' hi hz,
    setIntegral_congr_fun measurableSet_Ioi he]
  simp [f]

end Bost.An.Ops.Node
