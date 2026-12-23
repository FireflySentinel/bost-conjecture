module

public import Bost.LocallyCompact.HaarResidualOperator
public import Bost.An.Remainder.Tail

@[expose] public section

noncomputable section
open PowerSeries

namespace Bost.LocallyCompact.haarPathSpace

open Bost.An Bost.An.Ops Gr Kernel Node

variable {H M : Type} {A : Type*} [Group H] [MeasurableSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}

local notation "U" => haarPathSpace C μ g W
local notation "Q" => ops C μ g W
local notation "Kop" n => Univ.k (E : AddMonoid.End U) (HaarPathDomain.y (domain C μ g W)) (D*D-1) n
local notation "Wop" n => coeff n (Univ.W (E : AddMonoid.End U) (HaarPathDomain.y (domain C μ g W)) (D*D-1))

theorem HaarWord.defect {m n : ℕ} {T V : AddMonoid.End U} {F G : Field H}
    (h : HaarWord m T F) (k : HaarWord n V G)
    (hf : Invariant F) (hg : Invariant G) (af : Horizontal m F) (ag : Horizontal n G)
    (hp : WordPast m F) (d : ℕ) (he : ∀ l, 0 ≤ l → ∀ y, Degree (m+d) (F l y)) :
    RelativeHaarWord (m+n) ((Q).cut T*(Q).cut V-(Q).cut (T*V)) (Bost.An.Ops.defect m n d F G) := by
  have h₁ := (h.cut hf af).mul (k.cut hg ag) hp.weight d
    (fun l hl y => (Degree.smul _ (he l hl y)).parity)
  have h₂ := h.mul k hp d (fun l hl y => (he l hl y).parity)
  have hmix := h₁.sub (h₂.cut (by
    intro l y t
    dsimp only
    rw [hf l y t,hg (l+m) y t]) (by
    intro l y S hs hS
    dsimp only
    rw [map_zsmul,interior_mul,af l y S hs (fun i lo hi => hS i lo (by omega)),
      ag (l+m) y S hs (fun i lo hi => hS i (by omega) (by omega)),zero_mul,mul_zero,add_zero,smul_zero]))
  refine Eq.mp (congrArg (RelativeHaarWord (m+n) ((Q).cut T*(Q).cut V-(Q).cut (T*V))) ?_) hmix
  funext l y
  simp only [Bost.An.Ops.defect,weight,smul_mul_assoc,mul_smul_comm,sub_smul,mul_smul,smul_sub]
  rw [smul_comm (Kernel.cut (len y.v l (m+n))),smul_comm (Kernel.cut (len y.v (l+m) n))]

theorem relativeK (n : ℕ) : RelativeHaarWord n ((Q).κ n) (weight n (Word.K C n)) :=
  (HaarWord.wordK n).cut (fun l y t => (basic_K C y.tame n l).time y.v t)
    (fun l y _ hs => interior_K C y.tame hs y.v n l)

private abbrev opKW (m n : ℕ) := (Q).κ m * (Q).w n-(Q).cut (Kop m*Wop n)
private abbrev opWK (m n : ℕ) := (Q).w m * (Q).κ n-(Q).cut (Wop m*Kop n)
private abbrev gradK (n : ℕ) := (clock C μ g W).applyTo (clock C μ g W).slope (Kop n)

private theorem relativeKW (m n : ℕ) : RelativeHaarWord (m+n) (opKW m n) (fieldKW C m n) :=
  (HaarWord.wordK m).defect (HaarWord.wordW n)
    (fun l y t => (basic_K C y.tame m l).time y.v t)
    (fun l y t => (basic_W C y.tame n l).time y.v t)
    (fun l y _ hs => interior_K C y.tame hs y.v m l)
    (fun l y _ hs => interior_W C y.tame hs y.v n l)
    (pastK C m) 2 (fun l _ y => degree_K C y.tame y.v m l)

private theorem relativeWK (m n : ℕ) : RelativeHaarWord (m+n) (opWK m n) (fieldWK C m n) :=
  (HaarWord.wordW m).defect (HaarWord.wordK n)
    (fun l y t => (basic_W C y.tame m l).time y.v t)
    (fun l y t => (basic_K C y.tame n l).time y.v t)
    (fun l y _ hs => interior_W C y.tame hs y.v m l)
    (fun l y _ hs => interior_K C y.tame hs y.v n l)
    (past_W C m) 1 (fun l _ y => degree_W C y.tame y.v m l)

private theorem relativeGradK (n : ℕ) : RelativeHaarWord n (gradK n) (gradKField C n) :=
  (HaarWord.wordK n).gradient (d := 2)
    (fun l y t => (basic_K C y.tame n l).time y.v t)
    (fun l y _ hs => interior_K C y.tame hs y.v n l)
    (fun l _ y => degree_K C y.tame y.v n l)

private theorem cross_op (n : ℕ) : coeff n (Q).cross =
    (∑ i ∈ Finset.range (n+1), (opKW i (n-i)-opWK i (n-i)))-gradK n := by
  have hd : (Q).κ n*(Q).D-(Q).D*(Q).κ n = -(Q).cut ((Q).d*Kop n-Kop n*(Q).d)-gradK n :=
    (clock C μ g W).cut_even (Kop n)
  have he : (Q).d*Kop n-Kop n*(Q).d =
      ∑ i ∈ Finset.range (n+1), (Kop i * Wop (n-i)-Wop i * Kop (n-i)) := (Q).bianchi_coeff n
  rw [(Q).coeff_cross,hd,he,map_sum]
  simp only [opKW,opWK,map_sub,Finset.sum_sub_distrib]
  abel

theorem relativeCross (n : ℕ) : RelativeHaarWord n (coeff n (Q).cross) (crossField C n) := by
  rw [cross_op]
  unfold crossField
  refine (RelativeHaarWord.sum fun i hi => ?_).sub (relativeGradK n)
  have h := (relativeKW i (n-i)).sub (relativeWK i (n-i))
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at h
  exact h

theorem relativeKr (n : ℕ) : RelativeHaarWord n (coeff n (Q).kr) (krField C n) := by
  rw [Calculus.kr,Calculus.coeff_prod_range,Calculus.ks,Calculus.rs]
  unfold krField
  simp only [coeff_mk]
  refine RelativeHaarWord.sum fun i hi => ?_
  have h := (relativeK i).mul (relativeR (n-i)) (pastK C i).weight 2
    (fun l _ y => (Degree.smul _ (degree_K C y.tame y.v i l)).parity)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at h
  exact h

def tailSeries (P : TailTerm) : (AddMonoid.End (relative C μ g W))⟦X⟧ :=
  match P with
  | .r => (Q).rs
  | .kr => (Q).kr
  | .cross => (Q).cross

theorem relativeTail (P : TailTerm) (n : ℕ) :
    RelativeHaarWord n (coeff n (tailSeries (C := C) (μ := μ) (g := g) (W := W) P))
      (fun l y => P.form C y.b y.v n l) := by
  cases P with
  | r => simpa only [tailSeries,Calculus.rs,coeff_mk,TailTerm.form,Rfield] using
      (relativeR (C := C) (μ := μ) (g := g) (W := W) n)
  | kr => exact relativeKr n
  | cross => exact relativeCross n

end Bost.LocallyCompact.haarPathSpace
