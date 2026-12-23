module

public import Bost.LocallyCompact.HaarNodeSlope
public import Bost.An.Ops.WordR

@[expose] public section

noncomputable section
open Function PowerSeries

namespace Bost.LocallyCompact.haarPathSpace

open Bost.An Bost.An.Ops Gr Kernel Node

variable {H M : Type} {A : Type*} [Group H] [MeasurableSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}

local notation "U" => haarPathSpace C μ g W
local notation "V" => relative C μ g W
local notation "Q" => ops C μ g W

theorem HaarIntegrates.left {n : ℕ} {x : Node H} {F : Node H → Gr A} {f : Gr A}
    (h : HaarIntegrates (μ := μ) (g := g) (W := W) n x F f)
    (a : Gr ℝ) (ha : Within x.l a) :
    HaarIntegrates (μ := μ) (g := g) (W := W) n x (fun y => mapHom (algebraMap ℝ A) (flip n a) * F y)
      (mapHom (algebraMap ℝ A) a * f) := by
  intro I hi
  simp only [ha.extra_mul _ n I hi]
  rw [Gr.mul_apply]
  simp only [mapHom_apply,← Algebra.smul_def]
  apply HaarTransition.Iter.sum
  intro J _
  exact ((h (I \ J) (fun i hm => hi i (Finset.mem_sdiff.mp hm).1)).smul (a J)).zsmul _

theorem relativeHaarWord_iff {n : ℕ} {T : AddMonoid.End V} {F : Field H} :
    RelativeHaarWord n T F ↔ ∀ x : Node H, x.Tail → ∀ u : V,
      HaarIntegrates (μ := μ) (g := g) (W := W) n x
        (fun y => nodeIntegrand C x.l n u (F x.l y) y) (nodeCenter x (T u)) := by
  constructor
  · intro h x hx u I hi
    simpa only [flip_one,map_one,one_mul] using h x hx u I hi 1 (Within.one _)
  intro h x hx u I hi a ha
  refine ((h x hx u).left a ha I hi).congr fun y _ => ?_
  simp only [nodeIntegrand,map_mul,mul_smul_comm,mul_assoc]

namespace RelativeHaarWord

variable {m n : ℕ} {T T' : AddMonoid.End (relative C μ g W)} {F G : Field H}

theorem add (h : RelativeHaarWord n T F) (k : RelativeHaarWord n T' G) :
    RelativeHaarWord n (T+T') (fun l y => F l y+G l y) := by
  rw [relativeHaarWord_iff] at h k ⊢
  intro x hx u I hi
  have he : nodeCenter x ((T+T') u) I = nodeCenter x (T u) I+nodeCenter x (T' u) I := by
    simp only [nodeCenter,nodeRead_eq (x.move (-x.v x.l)) _ hi]
    rfl
  rw [he]
  refine ((h x hx u I hi).add (k x hx u I hi)).congr fun y _ => ?_
  simp only [nodeIntegrand,map_add,add_mul,Gr.smul_apply,Gr.add_apply,smul_add]

theorem sub (h : RelativeHaarWord n T F) (k : RelativeHaarWord n T' G) :
    RelativeHaarWord n (T-T') (fun l y => F l y-G l y) := by
  rw [relativeHaarWord_iff] at h k ⊢
  intro x hx u I hi
  have he : nodeCenter x ((T-T') u) I = nodeCenter x (T u) I-nodeCenter x (T' u) I := by
    simp only [nodeCenter,nodeRead_eq (x.move (-x.v x.l)) _ hi]
    rfl
  rw [he]
  refine ((h x hx u I hi).sub (k x hx u I hi)).congr fun y _ => ?_
  simp only [nodeIntegrand,map_sub,sub_mul,Gr.smul_apply,Gr.sub_apply,smul_sub]

theorem zero (n : ℕ) : RelativeHaarWord n (0 : AddMonoid.End V) (fun _ _ => 0) := by
  rw [relativeHaarWord_iff]
  intro x hx u I hi
  have he : nodeCenter x (0 : V) I = 0 := by
    rw [nodeCenter,nodeRead_eq (x.move (-x.v x.l)) _ hi]
    rfl
  rw [show (0 : AddMonoid.End V) u = 0 from rfl,he]
  refine (HaarTransition.Iter.zero _ _ _).congr fun y _ => ?_
  simp [nodeIntegrand]

theorem sum {ι : Type*} {s : Finset ι} {T : ι → AddMonoid.End V}
    {F : ι → Field H} (h : ∀ i ∈ s, RelativeHaarWord n (T i) (F i)) :
    RelativeHaarWord n (∑ i ∈ s, T i) (fun l y => ∑ i ∈ s, F i l y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (C := C) (μ := μ) (g := g) (W := W) n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem mul (ht : RelativeHaarWord m T F) (hq : RelativeHaarWord n T' G)
    (hf : WordPast m F) (d : ℕ)
    (he : ∀ l, 0 ≤ l → ∀ y, bar (F l y) = (-1:ℤ)^(m+d) • F l y) :
    RelativeHaarWord (m+n) (T*T') (fun l y => (-1:ℤ)^(n*d) • (F l y*G (l+m) y)) := by
  intro x hx u I hi a ha
  apply (ht x hx (T' u) I hi a ha).bind
  intro y h
  obtain ⟨hxy,hl⟩ := nodeReach h
  obtain ⟨hw,hq'⟩ := hf x.l x.hl y hl
  have hj : ∀ i ∈ I ∪ extra x.l m, i ≤ y.l := hl.symm ▸ extra_le hi m
  have hb := ((ha.flip m).mono hxy.le).mul hw
  apply (((hq y (nodeTail_reach hx h) u _ hj _ hb).smul (C.z y.b x.l (x.l+m) y.v)).zsmul
    ((-1:ℤ)^(m*I.card))).congr
  intro z hz
  have hyz := (nodeReach hz).1
  simp only [nodeIntegrand,Gr.smul_apply]
  rw [extra_card hi,flip_mul,← flip_add,flip_parity (he x.l x.hl y),
    ← hq' z hyz,← hyz.z C x.hl (by omega) hl.ge,hl,extra_union,Finset.union_assoc,
    Nat.cast_add,← add_assoc x.l,C.z_concat z.tame z.v x.l (x.l+m) (x.l+m+n)]
  simp only [smul_mul_assoc,mul_smul_comm,map_zsmul,Gr.smul_apply,mul_assoc]
  rw [smul_comm (C.z z.b x.l (x.l+m) z.v),← mul_smul (C.z z.b x.l (x.l+m) z.v),smul_comm (C.z _ _ _ _ * C.z _ _ _ _),
    smul_comm (C.z _ _ _ _ * C.z _ _ _ _)]
  simp only [smul_smul,← pow_add,add_assoc]
  rw [show m*I.card + (n*(I.card+m)+n*(m+d)) =
    (m+n)*I.card+n*d+(n*m+n*m) by ring,pow_add _ _ (n*m+n*m),
    Even.neg_one_pow ⟨_,rfl⟩,mul_one]

end RelativeHaarWord

local notation "Wop" n => coeff n (Univ.W (E : AddMonoid.End U) (HaarPathDomain.y (domain C μ g W)) (D*D-1))

theorem relativeW (n : ℕ) : RelativeHaarWord n (Q.w n) (weight n (Wfield C n)) :=
  (HaarWord.wordW n).cut (fun l y t => (basic_W C y.tame n l).time y.v t)
    (fun l y _ hs => interior_W C y.tame hs y.v n l)

private theorem relativeWW (m n : ℕ) : RelativeHaarWord (m+n) (Q.w m*Q.w n)
    (fun l y => (-1:ℤ)^n • (weight m (Wfield C m) l y * weight n (Wfield C n) (l+m) y)) := by
  have h := (relativeW m).mul (relativeW n) (past_W C m).weight 1
    (fun l _ y => (Degree.smul _ (degree_W C y.tame y.v m l)).parity)
  simpa only [Nat.mul_one] using h

def deltaOp (m n : ℕ) := Q.w m*Q.w n-Q.cut (Wop m*Wop n)

private theorem deltaWord (m n : ℕ) : RelativeHaarWord (m+n) (deltaOp (C := C) (μ := μ) (g := g) (W := W) m n)
    (delta C m n) := by
  have hs := (HaarWord.wordW (C := C) (μ := μ) (g := g) (W := W) m).mul
    (HaarWord.wordW n) (past_W C m) 1 (fun l _ y => (degree_W C y.tame y.v m l).parity)
  have hw : HaarWord (m+n) (Wop m*Wop n) (squareField C m n) := by
    simpa only [Nat.mul_one,squareField,Wfield] using hs
  have he := (relativeWW m n).sub (hw.cut (squareInvariant C m n) (squareHorizontal C m n))
  refine Eq.mp (congrArg (RelativeHaarWord (m+n) (deltaOp m n)) ?_) he
  funext l y
  simp only [delta,weight,squareField,smul_mul_assoc,mul_smul_comm,sub_smul,mul_smul,smul_sub]
  rw [smul_comm (cut (len y.v l (m+n))),smul_comm (cut (len y.v (l+m) n))]

variable {x : Node H} {S : Finset ℤ} {n : ℕ}

private theorem haarIntegrates_of_old {f : Gr A} {F : Node H → Gr A} (hs : x.Covers S)
    (hf : ∀ I, (∀ i ∈ I, i ≤ x.l) → interior S f I = 0)
    (hF : ∀ y, (nodeTree μ g W).Reach n x y → ∀ I, (∀ i ∈ I, i ≤ y.l) →
      interior (S ∪ extra x.l n) (F y) I = 0)
    (h : ∀ (I : Finset ℤ), (∀ i ∈ I, i ≤ x.l) → x.l ∉ I → (nodeTree μ g W).Iter n x
      (fun y => (-1:ℤ)^(n*I.card) • F y (I ∪ extra x.l n)) (f I)) :
    HaarIntegrates (μ := μ) (g := g) (W := W) n x F f := by
  intro I hi
  by_cases hl : x.l ∈ I
  swap
  · exact h I hi hl
  let J := I.erase x.l
  have hj : ∀ i ∈ J, i ≤ x.l := fun i he => hi i (Finset.mem_erase.mp he).2
  let r := (-1:ℤ)^(n*I.card)
  have hh (i : ℤ) (hS : i ∈ S.erase x.l) :
      (nodeTree μ g W).Iter n x (fun y => r • ins i (F y) (J ∪ extra x.l n)) (ins i f J) := by
    obtain ⟨hne,hS⟩ := Finset.mem_erase.mp hS
    by_cases he : i ∈ J
    · simp only [ins_apply,he,Finset.mem_union,true_or,ite_true,smul_zero]
      exact HaarTransition.Iter.zero _ _ _
    have hk : ∀ j ∈ insert i J, j ≤ x.l := by
      intro j hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hs.old _ hS
      exact hj _ hk
    have hc : (insert i J).card = I.card := by
      rw [Finset.card_insert_of_notMem he,show J = I.erase x.l from rfl,Finset.card_erase_of_mem hl]
      have := Finset.card_pos.mpr ⟨_,hl⟩
      omega
    rw [ins_apply,ite_eq_right he]
    refine ((h _ hk (by simp [Ne.symm hne,J])).zsmul _).congr fun y _ => ?_
    rw [ins_extra _ (hs.old _ hS) _ _ he,hc,smul_comm]
  have ht : (nodeTree μ g W).Iter n x (fun y => r • interior S (F y) (J ∪ extra x.l n))
      (interior S f J) := by
    rw [hf J hj]
    refine (HaarTransition.Iter.zero _ _ _).congr fun y hy => ?_
    rw [← interior_extra,hF y hy _ (fun i h' => (extra_le hj n i h').trans (nodeReach hy).2.ge),
      smul_zero]
  have hr := ht.sub (HaarTransition.Iter.sum hh)
  simp only [interior_apply,Gr.add_apply,Gr.sum_apply,← Finset.smul_sum,← smul_sub,
    ← Finset.add_sum_erase S _ hs.here,add_sub_cancel_right] at hr
  have hne : x.l ∉ J := Finset.notMem_erase _ _
  have hk : insert x.l J = I := Finset.insert_erase hl
  rw [ins_apply,ite_eq_right hne,hk] at hr
  have ha := hr.zsmul ((-1:ℤ)^(I.filter (· < x.l)).card)
  rw [smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul] at ha
  refine ha.congr fun y _ => ?_
  rw [ins_extra _ le_rfl _ _ hne,hk,smul_comm r,smul_smul,← pow_add,
    Even.neg_one_pow ⟨_,rfl⟩,one_smul]

abbrev plusGrad (n : ℕ) := (clock C μ g W).applyTo (clock C μ g W).slope (Wop n)

def gradFieldOf (n d : ℕ) (F : Field H) : Field H := fun l y =>
  (-1:ℤ)^(n+d) • (dcut y.v l n * F l y)

private theorem center_gradient (x : Node H) (u : V) (T : AddMonoid.End U) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) (hl : x.l ∉ I) :
    nodeCenter x ((clock C μ g W).applyTo (clock C μ g W).slope T u) I =
      nodeRead (x.move (-x.v x.l)) (T ((clock C μ g W).slope u)) I := by
  let y := x.move (-x.v x.l)
  let a := T ((clock C μ g W).slope u)
  change nodeRead y (eval C μ g W a).val I = _
  rw [nodeRead_eq _ _ hi,nodeRead_eq _ _ hi]
  apply ((reset_eq a).restrict _ _ _).symm
  · simp [y,row,Row.atCut,move,Gr.translate]
  simp [y,row,Row.atCut,move,sub_eq_zero,hl]

private theorem grad_move {x y : Node H} {n d : ℕ} (F : Field H) (hF : Degree (n+d) (F x.l y))
    (u : V) (hx : x.Tail) (hy : (nodeTree μ g W).Reach n x y)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) (hl : x.l ∉ I) :
    let t := -x.v x.l
    (mapHom (algebraMap ℝ A) (F x.l y) *
        nodeRead (y.move t) ((clock C μ g W).slope u)) (I ∪ extra x.l n) =
      (mapHom (algebraMap ℝ A) (gradFieldOf n d F x.l y) * nodeCenter y u) (I ∪ extra x.l n) := by
  intro t
  obtain ⟨hp,he⟩ := nodeReach hy
  have ht : (y.move t).Tail := nodeTail_reach hx hy
  have htime : (y.move t).v (y.move t).l = len y.v x.l n := by
    change y.v y.l + -x.v x.l = _
    rw [len,he,hp.cuts _ le_rfl,sub_eq_add_neg]
  have hcent : nodeCenter (y.move t) u = nodeCenter y u := by
    unfold nodeCenter
    have hv : Gr.translate (Gr.translate y.v t) (-(Gr.translate y.v t y.l)) =
        Gr.translate y.v (-y.v y.l) := by
      funext i; simp only [Gr.translate]; ring
    unfold nodeRead move
    simp only [hv]
  have hnot : x.l ∉ I ∪ extra x.l n := by simp [hl,extra]
  have hd : (F x.l y * dv (x.l+n)) = (-1:ℤ)^(n+d) • (dv (x.l+n) * F x.l y) := by
    rw [← bar_bar (F x.l y)]
    rw [bar_mul_dv,bar_bar,hF.parity,mul_smul_comm]
  rw [Gr.mul_congr (fun _ _ => rfl) (fun J hj => nodeSlope ht u J
    (fun i hm => (extra_le hi n i (hj hm)).trans he.ge)),nodeNormal,htime,hcent,
    show (y.move t).l = x.l+n from he,mul_smul_comm,← mul_assoc,
    ← mapHom_dv (algebraMap ℝ A),← map_mul,hd,gradFieldOf,dcut,smul_mul_assoc,
    sub_mul,map_zsmul,map_zsmul,mapReal_smul,map_sub,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,sub_mul,map_mul,mapHom_dv,mul_assoc]
  simp only [map_mul,mapHom_dv,mul_assoc,Gr.smul_apply,Gr.sub_apply,dv_mul_apply,ite_eq_right hnot,sub_zero]
  rw [smul_comm]

theorem HaarWord.gradient {n d : ℕ} {T : AddMonoid.End U} {F : Field H}
    (hword : HaarWord n T F) (hInv : Invariant F) (hHor : Horizontal n F)
    (hDeg : ∀ l, 0 ≤ l → ∀ y, Degree (n+d) (F l y)) :
    RelativeHaarWord n ((clock C μ g W).applyTo (clock C μ g W).slope T) (gradFieldOf n d F) := by
  have hHorizontal : Horizontal n (gradFieldOf n d F) := by
    intro l y S hs h
    rw [gradFieldOf,map_zsmul,interior_mul,dcut,Node.interior_smul,map_sub,interior_dv,interior_dv,
      ite_eq_left (h l le_rfl (by omega)),ite_eq_left (h (l+n) (by omega) le_rfl),sub_self,smul_zero,
      zero_mul,hHor l y S hs h,mul_zero,add_zero,smul_zero]
  rw [relativeHaarWord_iff]
  intro x hx u
  obtain ⟨S,hs,hj⟩ := cover hx
  refine haarIntegrates_of_old hs (nodeCenter_horizontal _ hs hj) ?_ ?_
  · intro y hy J hJ
    obtain ⟨hp,hl⟩ := nodeReach hy
    exact nodeIntegrand_horizontal _ _ _ _ (hs.extend hp hl) (nodeCovers_jumps hs hj hy)
      (hHorizontal x.l y _ (nodeCovers_jumps hs hj hy) (hs.range n)) J hJ
  intro I hi hl
  rw [center_gradient x u T I hi hl]
  let t := -x.v x.l
  have h := move_iter t (hword (x.move t) ((clock C μ g W).slope u)
    I hi 1 (Within.one _))
  simp only [flip_one,map_one,one_mul] at h
  refine h.congr fun y hy => ?_
  change (-1:ℤ)^(n*I.card) • (C.z y.b x.l (x.l+n) (Gr.translate y.v t) •
    (mapHom (algebraMap ℝ A) (F x.l (y.move t)) *
      nodeRead (y.move t) ((clock C μ g W).slope u)) (I ∪ extra x.l n)) = _
  rw [C.translate_z y.tame,hInv x.l y t,grad_move F (hDeg x.l x.hl y) u hx hy I hi hl,nodeIntegrand,Gr.smul_apply]

private theorem relativeGrad (n : ℕ) : RelativeHaarWord n (plusGrad (C := C) (μ := μ) (g := g) (W := W) n)
    (gradField C n) := by
  exact (HaarWord.wordW n).gradient (d := 1)
    (fun l y t => (basic_W C y.tame n l).time y.v t)
    (fun l y _ hs => interior_W C y.tame hs y.v n l)
    (fun l _ y => degree_W C y.tame y.v n l)

theorem r_op (n : ℕ) :
    Q.r n = plusGrad n-∑ i ∈ Finset.range (n+1), deltaOp i (n-i) := by
  let w := Univ.W Q.e Q.y Q.h
  rw [Calculus.r,Calculus.sq,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i w * coeff j w) n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.w i * Q.w j) n,map_sum]
  simp only [deltaOp,Finset.sum_sub_distrib]
  have he : Q.grad (coeff n w) = -plusGrad n := rfl
  rw [he]
  abel

theorem relativeR (n : ℕ) : RelativeHaarWord n (Q.r n) (Rfield C n) := by
  rw [r_op,r_field]
  refine (relativeGrad n).sub (RelativeHaarWord.sum fun i hi => ?_)
  have h := deltaWord (C := C) (μ := μ) (g := g) (W := W) i (n-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at h
  exact h

theorem relativeWR (n : ℕ) :
    RelativeHaarWord n (∑ i ∈ Finset.range (n+1), Q.w i*Q.r (n-i))
      (fun l y => ∑ i ∈ Finset.range (n+1), (-1:ℤ)^(n-i) •
        (cut (len y.v l i) • (Wfield C i l y*Rfield C (n-i) (l+i) y))) := by
  refine RelativeHaarWord.sum fun i hi => ?_
  have he := (relativeW (C := C) (μ := μ) (g := g) (W := W) i).mul (relativeR (n-i))
    (past_W C i).weight 1 (fun l _ y => (Degree.smul _ (degree_W C y.tame y.v i l)).parity)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at he
  simpa only [weight,Nat.mul_one,smul_mul_assoc] using he

end Bost.LocallyCompact.haarPathSpace
