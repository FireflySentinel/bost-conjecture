import Bost.An.Ops.Integrand

/-! # Cutting a word multiplies its kernel by the total time cutoff -/
noncomputable section
namespace Bost.An.Ops
open Gr Kernel Node space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {x : Node H} {S : Finset ℤ} {n : ℕ}
variable {F : Field H} {T : AddMonoid.End (space C p)}

omit [CompleteSpace A] in
theorem mapReal_smul (c : ℝ) (a : Gr ℝ) :
    mapHom (algebraMap ℝ A) (c • a) = c • mapHom (algebraMap ℝ A) a := by
  ext I
  rw [mapHom_apply,Gr.smul_apply,Gr.smul_apply,mapHom_apply,smul_eq_mul,map_mul,
    ← Algebra.smul_def]

def weight (n : ℕ) (F : Field H) : Field H :=
  fun l y => cut (len y.v l n) • F l y

def Invariant (F : Field H) := ∀ l (y : Node H) t, F l (y.move t) = F l y

theorem Word.shifted (h : Word n T F) (hf : Invariant F)
    (x : Node H) (u : relative C p) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l)
    (a : Gr ℝ) (ha : Within x.l a) :
    (tree p).Iter n x (fun y => (-1:ℤ)^(n*I.card) •
      integrand C x.l n u (flip n a * weight n F x.l y) y (I ∪ extra x.l n))
      ((mapHom (algebraMap ℝ A) a * (x.move (-x.v x.l)).read (T u.val)) I) := by
  let t := -x.v x.l
  refine (move_iter t (h (x.move t) u.val I hi a ha)).congr fun y hy => ?_
  obtain ⟨hp,hl⟩ := reach hy
  have he : (mapHom (algebraMap ℝ A) (flip n a * F x.l y) * (y.move t).read u.val)
      (I ∪ extra x.l n) = (mapHom (algebraMap ℝ A) (flip n a * F x.l y) *
        (cut (len y.v x.l n) • y.center u)) (I ∪ extra x.l n) := by
    refine Gr.mul_congr (fun _ _ => rfl) fun J hj => ?_
    rw [y.read_move u t J (fun i hm => (extra_le hi n i (hj hm)).trans hl.ge),
      Gr.smul_apply,len,hl,hp.cuts x.l le_rfl,sub_eq_add_neg]
  simp only [show (x.move t).l = x.l from rfl,hf x.l y t,
    show (y.move t).b = y.b from rfl,show (y.move t).v = Gr.translate y.v t from rfl,
    C.translate_z y.tame,he,integrand,weight,mul_smul_comm,mapReal_smul,smul_mul_assoc,
    Gr.smul_apply]

theorem flip_one (n : ℕ) : flip n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flip,ih,map_one]

theorem Word.integrates (h : Word n T F) (hf : Invariant F) (x : Node H) (u : relative C p) :
    Integrates p n x (fun y => integrand C x.l n u (weight n F x.l y) y)
      ((x.move (-x.v x.l)).read (T u.val)) := by
  intro I hi
  simpa only [flip_one,map_one,one_mul] using h.shifted hf x u I hi 1 (Within.one _)

end Bost.An.Ops
