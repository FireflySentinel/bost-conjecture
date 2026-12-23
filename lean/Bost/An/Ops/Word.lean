module

public import Bost.An.Ops.Prefix

@[expose] public section

noncomputable section
namespace Bost.An.Ops
open Gr

def flip : ℕ → Gr ℝ → Gr ℝ
  | 0,a => a
  | n+1,a => bar (flip n a)

theorem flip_add (m n : ℕ) (a : Gr ℝ) : flip (m+n) a = flip n (flip m a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,flip,ih,flip]

theorem flip_mul (n : ℕ) (a b : Gr ℝ) : flip n (a*b) = flip n a * flip n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flip,ih,map_mul,flip,flip]

theorem flip_parity {a : Gr ℝ} {d : ℕ} (h : bar a = (-1:ℤ)^d • a) (n : ℕ) :
    flip n a = (-1:ℤ)^(n*d) • a := by
  induction n with
  | zero => simp [flip]
  | succ n ih => rw [flip,ih,map_zsmul,h,smul_smul,Nat.succ_mul,pow_add]

theorem Within.flip {l : ℤ} {a : Gr ℝ} (h : Within l a) (n : ℕ) :
    Within l (Ops.flip n a) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.bar

def extra (l : ℤ) (n : ℕ) := Finset.Ioc l (l+n)
theorem extra_union (l : ℤ) (m n : ℕ) :
    extra l (m+n) = extra l m ∪ extra (l+m) n := by
  ext i
  simp only [extra,Finset.mem_Ioc,Finset.mem_union]
  omega

theorem extra_card {l : ℤ} {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ l) (n : ℕ) :
    (I ∪ extra l n).card = I.card+n := by
  rw [extra,Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
    (fun i h k => not_lt.mpr (hI i h) (Finset.mem_Ioc.mp k).1))]
  simp [Int.card_Ioc]

theorem extra_le {l : ℤ} {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ l) (n : ℕ) :
    ∀ i ∈ I ∪ extra l n, i ≤ l+n := by
  intro i h
  rcases Finset.mem_union.mp h with h|h
  · have := hI _ h
    omega
  exact (Finset.mem_Ioc.mp h).2

variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

abbrev Field (H : Type*) := ℤ → Node H → Gr ℝ

def WordPast (n : ℕ) (F : Field H) :=
  ∀ (l : ℤ), 0 ≤ l → ∀ x : Node H, x.l = l+n →
    Within x.l (F l x) ∧ ∀ y, x.Prefix y → F l y = F l x

def Word (n : ℕ) (T : AddMonoid.End (space C p)) (F : Field H) :=
  ∀ (x : Node H) (u : space C p) (I : Finset ℤ), (∀ i ∈ I, i ≤ x.l) →
    ∀ a : Gr ℝ, Within x.l a →
    (Node.tree p).Iter n x (fun y => (-1:ℤ)^(n*I.card) •
      (C.z y.b x.l (x.l+n) y.v •
        (mapHom (algebraMap ℝ A) (flip n a * F x.l y) * y.read u) (I ∪ extra x.l n)))
      ((mapHom (algebraMap ℝ A) a * x.read (T u)) I)

theorem Word.step (C : Conn H) (p : H → A) (z : Bool) :
    Word 1 (Node.op C p z) (Node.form C z) := by
  intro x u I hI a ha
  have he : I ∪ extra x.l 1 = insert (x.l+1) I := by
    ext i
    simp only [extra,Finset.mem_union,Finset.mem_Ioc,Finset.mem_insert]
    rw [or_comm]; exact or_congr (by omega) Iff.rfl
  refine (x.iter_left z u I hI ha).congr fun y _ => ?_
  simp only [Node.factor,mul_smul_comm,Gr.smul_apply,he,flip,one_mul,Nat.cast_one,
    map_mul,mul_assoc]

namespace Word
variable {m n : ℕ} {T U : AddMonoid.End (space C p)} {F G : Field H}

theorem curvature (C : Conn H) (p : H → A) :
    Word 0 (space.ops C p).h (fun l y => C.omega y.b l y.v - 1) := by
  intro x u I hI a _
  simp only [Transition.Iter,zero_mul,pow_zero,one_smul,Nat.cast_zero,add_zero,
    Conn.z,Conn.logZ,intervalIntegral.integral_same,Real.exp_zero,flip,extra,
    Finset.Ioc_self,Finset.union_empty,map_mul,mul_assoc]
  rw [Gr.mul_apply,Gr.mul_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Node.read,Node.read,x.cuts.curvature C x.tame x.hl u x.c (I \ J)
    (fun i h => hI _ (Finset.mem_sdiff.mp h).1)]

theorem mul (ht : Word m T F) (hu : Word n U G)
    (hf : WordPast m F) (d : ℕ)
    (he : ∀ l, 0 ≤ l → ∀ y, bar (F l y) = (-1:ℤ)^(m+d) • F l y) :
    Word (m+n) (T*U) (fun l y => (-1:ℤ)^(n*d) • (F l y * G (l+m) y)) := by
  intro x u I hi a ha
  apply (ht x (U u) I hi a ha).bind
  intro y h
  obtain ⟨hxy,hl⟩ := Node.reach h
  obtain ⟨hw,hq⟩ := hf x.l x.hl y hl
  have hj : ∀ i ∈ I ∪ extra x.l m, i ≤ y.l := hl.symm ▸ extra_le hi m
  have hb := ((ha.flip m).mono hxy.le).mul hw
  apply (((hu y u _ hj _ hb).smul (C.z y.b x.l (x.l+m) y.v)).zsmul
    ((-1:ℤ)^(m*I.card))).congr
  intro z hz
  have hyz := (Node.reach hz).1
  rw [extra_card hi,flip_mul,← flip_add,flip_parity (he x.l x.hl y),
    ← hq z hyz,← hyz.z C x.hl (by omega) hl.ge,hl,extra_union,Finset.union_assoc,
    Nat.cast_add,← add_assoc x.l,C.z_concat z.tame z.v x.l (x.l+m) (x.l+m+n)]
  simp only [smul_mul_assoc,mul_smul_comm,map_zsmul,Gr.smul_apply,mul_assoc]
  rw [smul_comm (C.z z.b x.l (x.l+m) z.v),← mul_smul (C.z z.b x.l (x.l+m) z.v),smul_comm (C.z _ _ _ _ * C.z _ _ _ _),
    smul_comm (C.z _ _ _ _ * C.z _ _ _ _)]
  simp only [smul_smul,← pow_add,add_assoc]
  rw [show m*I.card + (n*(I.card+m)+n*(m+d)) =
    (m+n)*I.card+n*d+(n*m+n*m) by ring,pow_add _ _ (n*m+n*m),
    Even.neg_one_pow ⟨_,rfl⟩,mul_one]

end Word
end Bost.An.Ops
