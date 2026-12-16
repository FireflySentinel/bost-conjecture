import Bost.An.Ops.WordR

/-! # Cutting a mixed product of curvature and connection terms -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def defect (m n d : ℕ) (F G : Field H) : Field H := fun l y => (-1:ℤ)^(n*d) •
  ((cut (len y.v l m) * cut (len y.v (l+m) n) - cut (len y.v l (m+n))) •
    (F l y * G (l+m) y))

variable {C : Conn H} {p : H → A} {T U : AddMonoid.End (space C p)}
  {F G : Field H} {m n : ℕ}

theorem Word.defect (h : Word m T F) (k : Word n U G)
    (hf : Invariant F) (hg : Invariant G) (af : Horizontal m F) (ag : Horizontal n G)
    (hp : WordPast m F) (d : ℕ)
    (he : ∀ l, 0 ≤ l → ∀ y, Degree (m+d) (F l y)) :
    RelativeWord (m+n) ((space.ops C p).cut T * (space.ops C p).cut U -
        (space.ops C p).cut (T*U)) (Ops.defect m n d F G) := by
  have h1 := (h.cut hf af).mul (k.cut hg ag) hp.weight d
    (fun l hl y => (Degree.smul _ (he l hl y)).parity)
  have h2 := h.mul k hp d (fun l hl y => (he l hl y).parity)
  have hh := h1.sub (h2.cut (by
    intro l y t
    dsimp only
    rw [hf l y t,hg (l+m) y t]) (by
    intro l y S hs hs'
    dsimp only
    rw [map_zsmul,interior_mul,af l y S hs (fun i lo hi => hs' i lo (by omega)),
        ag (l+m) y S hs (fun i lo hi => hs' i (by omega) (by omega)),zero_mul,mul_zero,add_zero,
        smul_zero]))
  refine Eq.mp (congrArg (RelativeWord (m+n) ((space.ops C p).cut T * (space.ops C p).cut U -
    (space.ops C p).cut (T*U))) ?_) hh
  funext l y
  simp only [Ops.defect,weight,smul_mul_assoc,mul_smul_comm,sub_smul,mul_smul,smul_sub]
  rw [smul_comm (Kernel.cut (len y.v l (m+n)))]
  rw [smul_comm (Kernel.cut (len y.v (l+m) n))]

variable (C : Conn H) (p : H → A)
theorem pastK (m : ℕ) : WordPast m (Word.K C m) :=
  fun _ hl x hx => past_K C m hl x hx.ge

abbrev fieldKW (m n : ℕ) := defect m n 2 (Word.K C m) (Wfield C n)
abbrev fieldWK (m n : ℕ) := defect m n 1 (Wfield C m) (Word.K C n)
def opKW (m n : ℕ) := (space.ops C p).κ m * (space.ops C p).w n -
    (space.ops C p).cut (Word.k C p m * wOp C p n)
def opWK (m n : ℕ) := (space.ops C p).w m * (space.ops C p).κ n -
    (space.ops C p).cut (wOp C p m * Word.k C p n)

theorem relativeKW (m n : ℕ) :
    RelativeWord (m+n) (opKW C p m n) (fieldKW C m n) :=
  (Word.wordK C p m).defect (Word.wordW C p n)
    (fun l y t => (basic_K C y.tame m l).time y.v t)
    (fun l y t => (basic_W C y.tame n l).time y.v t)
    (fun l y _ hs => interior_K C y.tame hs y.v m l)
    (fun l y _ hs => interior_W C y.tame hs y.v n l)
    (pastK C m) 2 (fun l _ y => degree_K C y.tame y.v m l)

theorem relativeWK (m n : ℕ) :
    RelativeWord (m+n) (opWK C p m n) (fieldWK C m n) :=
  (Word.wordW C p m).defect (Word.wordK C p n)
    (fun l y t => (basic_W C y.tame m l).time y.v t)
    (fun l y t => (basic_K C y.tame n l).time y.v t)
    (fun l y _ hs => interior_W C y.tame hs y.v m l)
    (fun l y _ hs => interior_K C y.tame hs y.v n l)
    (past_W C m) 1 (fun l _ y => degree_W C y.tame y.v m l)

end Bost.An.Ops
