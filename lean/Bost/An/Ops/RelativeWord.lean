import Bost.An.Ops.CutWord

/-! # Full coefficient formula including the endpoint differential -/
noncomputable section
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {x : Node H} {S : Finset ℤ} {n : ℕ}
variable {F : Field H} {T : AddMonoid.End (space C p)}

def RelativeWord (n : ℕ) (T : AddMonoid.End (relative C p)) (F : Field H) :=
  ∀ (x : Node H), x.Tail → ∀ (u : relative C p) (I : Finset ℤ), (∀ i ∈ I, i ≤ x.l) →
    ∀ a : Gr ℝ, Within x.l a →
    (tree p).Iter n x (fun y => (-1:ℤ)^(n*I.card) •
      integrand C x.l n u (flip n a * F x.l y) y (I ∪ extra x.l n))
      ((mapHom (algebraMap ℝ A) a * x.center (T u)) I)

def Horizontal (n : ℕ) (F : Field H) :=
  ∀ (l : ℤ) (y : Node H) (S : Finset ℤ), y.tame.toFinset ⊆ S →
    (∀ i, l ≤ i → i ≤ l+n → i ∈ S) → interior S (F l y) = 0

theorem Word.reset (h : Word n T F) (hf : Invariant F) (hh : Horizontal n F)
    (x : Node H) (hx : x.Tail) (u : relative C p) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    x.center ((space.ops C p).cut T u) I = (x.move (-x.v x.l)).read (T u.val) I := by
  obtain ⟨S,hs,hj⟩ := cover hx
  refine hs.eq (center_horizontal _ hs) ((h.integrates hf x u).horizontal hs ?_)
    (fun J hJ hl => center_cut _ J hJ hl) I hi
  intro y hy J hJ
  obtain ⟨hp,hl⟩ := reach hy
  apply integrand_horizontal _ _ _ _ (hs.extend hp hl) _ _ hJ
  rw [weight,Node.interior_smul,hh x.l y _ (hs.jumps hj hy) (hs.range n),smul_zero]

theorem Word.cut (h : Word n T F) (hf : Invariant F) (hh : Horizontal n F) :
    RelativeWord n ((space.ops C p).cut T) (weight n F) := by
  intro x hx u I hi a ha
  rw [Gr.mul_congr (fun _ _ => rfl) (fun J hj => h.reset hf hh x hx u J
    (fun i he => hi i (hj he)))]
  exact h.shifted hf x u I hi a ha

theorem relativeK (C : Conn H) (p : H → A) (n : ℕ) :
    RelativeWord n ((space.ops C p).κ n) (weight n (Word.K C n)) :=
  (Word.wordK C p n).cut (fun l y t => (basic_K C y.tame n l).time y.v t)
    (fun l y _ hs => interior_K C y.tame hs y.v n l)

abbrev Wfield (C : Conn H) (n : ℕ) : Field H := fun l y => W C y.b y.v n l

theorem relativeW (C : Conn H) (p : H → A) (n : ℕ) :
    RelativeWord n ((space.ops C p).w n) (weight n (Wfield C n)) :=
  (Word.wordW C p n).cut (fun l y t => (basic_W C y.tame n l).time y.v t)
    (fun l y _ hs => interior_W C y.tame hs y.v n l)

end Bost.An.Ops
