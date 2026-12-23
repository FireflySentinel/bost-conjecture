module

public import Bost.LocallyCompact.HaarNodeWord
public import Bost.An.Ops.WordK

@[expose] public section

noncomputable section
open Function PowerSeries

namespace Bost.LocallyCompact.haarPathSpace

open Bost.An Bost.An.Ops Gr Node

variable {H M : Type} {A : Type*} [Group H] [MeasurableSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}

local notation "U" => haarPathSpace C μ g W

def nodeProbe (x : Node H) (a : Gr ℝ) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    U →+ A where
  toFun u := (mapHom (algebraMap ℝ A) a * nodeRead x u) I
  map_zero' := by
    rw [Gr.mul_apply]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [nodeRead_eq _ _ (fun i h => hi i (Finset.mem_sdiff.mp h).1)]
    change _ • (_ * (0:A)) = _
    rw [mul_zero,smul_zero]
  map_add' u v := by
    simp only [Gr.mul_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hj : ∀ i ∈ I \ J, i ≤ x.l := fun i h => hi i (Finset.mem_sdiff.mp h).1
    rw [nodeRead_eq _ _ hj,nodeRead_eq _ _ hj,nodeRead_eq _ _ hj,← smul_add,← mul_add]
    rfl

def HaarWord (n : ℕ) (T : AddMonoid.End U) (F : Field H) : Prop :=
  ∀ (x : Node H) (u : U) (I : Finset ℤ), (∀ i ∈ I, i ≤ x.l) →
    ∀ a : Gr ℝ, Within x.l a →
    (nodeTree μ g W).Iter n x (fun y => (-1:ℤ)^(n*I.card) •
      (C.z y.b x.l (x.l+n) y.v •
        (mapHom (algebraMap ℝ A) (flip n a * F x.l y) * nodeRead y u) (I ∪ extra x.l n)))
      ((mapHom (algebraMap ℝ A) a * nodeRead x (T u)) I)

namespace HaarWord

variable {m n : ℕ} {T Q : AddMonoid.End (haarPathSpace C μ g W)} {F G : Field H}

theorem step (z : Bool) : HaarWord 1 (stepOp C μ g W z) (Node.form C z) := by
  intro x u I hI a ha
  have he : I ∪ extra x.l 1 = insert (x.l+1) I := by
    ext i
    simp only [extra,Finset.mem_union,Finset.mem_Ioc,Finset.mem_insert]
    rw [or_comm]; exact or_congr (by omega) Iff.rfl
  have hm : (nodeTree μ g W).Iter 1 x
      (fun y => (-1:ℤ)^I.card •
        (mapHom (algebraMap ℝ A) (bar a) * nodeFactor z x.l y u) (insert (x.l+1) I))
      ((mapHom (algebraMap ℝ A) a * nodeRead x (stepOp C μ g W z u)) I) := by
    simp only [ha.at_insert _ _ hI]
    rw [Gr.mul_apply]
    simp only [mapHom_apply,← Algebra.smul_def]
    apply HaarTransition.Iter.sum
    intro J _
    exact ((nodeIter_step x z u (I \ J) (fun i h => hI i (Finset.mem_sdiff.mp h).1)).smul (a J)).zsmul _
  refine hm.congr fun y _ => ?_
  simp only [nodeFactor,mul_smul_comm,Gr.smul_apply,he,flip,one_mul,Nat.cast_one,map_mul,mul_assoc]

private theorem node_curvature (x : Node H) (u : U) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ x.l) :
    nodeRead x (((D : AddMonoid.End U)*D-1) u) I =
      (mapHom (algebraMap ℝ A) (C.omega x.b x.l x.v-1)*nodeRead x u) I := by
  rw [nodeRead_eq _ _ hI,H_apply,← x.cuts.start_omega C x.tame x.hl,Gr.pull,nodeRead,State.atCut,pull,
    ← map_one (push (Reidx.shift x.l)),← map_sub,← push_mapHom,← map_mul,push_shift_apply,map_one]
  rfl

theorem curvature : HaarWord 0 ((D : AddMonoid.End U)*D-1) (fun l y => C.omega y.b l y.v-1) := by
  intro x u I hI a _
  simp only [HaarTransition.Iter,zero_mul,pow_zero,one_smul,Nat.cast_zero,add_zero,
    Conn.z,Conn.logZ,intervalIntegral.integral_same,Real.exp_zero,flip,extra,
    Finset.Ioc_self,Finset.union_empty,map_mul,mul_assoc]
  rw [Gr.mul_apply,Gr.mul_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [node_curvature x u (I \ J) (fun i hi => hI i (Finset.mem_sdiff.mp hi).1)]

theorem mul (ht : HaarWord m T F) (hq : HaarWord n Q G)
    (hf : WordPast m F) (d : ℕ)
    (he : ∀ l, 0 ≤ l → ∀ y, bar (F l y) = (-1:ℤ)^(m+d) • F l y) :
    HaarWord (m+n) (T*Q) (fun l y => (-1:ℤ)^(n*d) • (F l y*G (l+m) y)) := by
  intro x u I hi a ha
  apply (ht x (Q u) I hi a ha).bind
  intro y h
  obtain ⟨hxy,hl⟩ := nodeReach h
  obtain ⟨hw,hq'⟩ := hf x.l x.hl y hl
  have hj : ∀ i ∈ I ∪ extra x.l m, i ≤ y.l := hl.symm ▸ extra_le hi m
  have hb := ((ha.flip m).mono hxy.le).mul hw
  apply (((hq y u _ hj _ hb).smul (C.z y.b x.l (x.l+m) y.v)).zsmul ((-1:ℤ)^(m*I.card))).congr
  intro z hz
  have hyz := (nodeReach hz).1
  rw [extra_card hi,flip_mul,← flip_add,flip_parity (he x.l x.hl y),← hq' z hyz,← hyz.z C x.hl (by omega) hl.ge,
    hl,extra_union,Finset.union_assoc,Nat.cast_add,← add_assoc x.l,C.z_concat z.tame z.v x.l (x.l+m) (x.l+m+n)]
  simp only [smul_mul_assoc,mul_smul_comm,map_zsmul,Gr.smul_apply,mul_assoc]
  rw [smul_comm (C.z z.b x.l (x.l+m) z.v),← mul_smul (C.z z.b x.l (x.l+m) z.v),smul_comm (C.z _ _ _ _ * C.z _ _ _ _),
    smul_comm (C.z _ _ _ _ * C.z _ _ _ _)]
  simp only [smul_smul,← pow_add,add_assoc]
  rw [show m*I.card + (n*(I.card+m)+n*(m+d)) = (m+n)*I.card+n*d+(n*m+n*m) by ring,pow_add _ _ (n*m+n*m),
    Even.neg_one_pow ⟨_,rfl⟩,mul_one]

theorem add (h : HaarWord n T F) (k : HaarWord n Q G) :
    HaarWord n (T+Q) (fun l y => F l y+G l y) := by
  intro x u I hi a ha
  change (nodeTree μ g W).Iter _ _ _ (nodeProbe x a I hi (T u+Q u))
  rw [map_add]
  refine ((h x u I hi a ha).add (k x u I hi a ha)).congr fun y _ => ?_
  simp only [mul_add,map_add,add_mul,Gr.add_apply,smul_add]

theorem zero (n : ℕ) : HaarWord n (0 : AddMonoid.End U) (fun _ _ => 0) := by
  intro x u I hi a _
  change (nodeTree μ g W).Iter _ _ _ (nodeProbe (C := C) x a I hi 0)
  rw [map_zero]
  refine (HaarTransition.Iter.zero _ _ _).congr fun y _ => ?_
  simp

theorem sum {ι : Type*} {s : Finset ι} {T : ι → AddMonoid.End U} {F : ι → Field H}
    (h : ∀ i ∈ s, HaarWord n (T i) (F i)) :
    HaarWord n (∑ i ∈ s, T i) (fun l y => ∑ i ∈ s, F i l y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (C := C) (μ := μ) (g := g) (W := W) n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem prependE (h : HaarWord n T F) :
    HaarWord (n+1) (E*T) (fun l y => (-1:ℤ)^n • F (l+1) y) := by
  have hs : HaarWord 1 (E : AddMonoid.End U) (fun _ _ => 1) := by
    simpa only [stepOp,Bool.false_eq_true,ite_false,Node.form] using step (C := C) (μ := μ) (g := g) (W := W) false
  have hf : WordPast 1 (H:=H) (fun _ _ => 1) :=
    fun _ _ _ _ => ⟨Within.one _,fun _ _ => rfl⟩
  have he := hs.mul h hf 1 (by intros; simp)
  rw [Nat.add_comm] at he
  simpa only [Nat.mul_one,one_mul,Nat.cast_one] using he

theorem prependY (h : HaarWord n T F) :
    HaarWord (n+1) ((domain C μ g W).y*T) (fun l y => C.y y.b l (l+1) y.v * F (l+1) y) := by
  have hf : WordPast 1 (Node.form C true) := by
    intro l hl x hx
    exact past_y C hl (by omega : l ≤ l+1) x (by omega)
  have he := (step (C := C) (μ := μ) (g := g) (W := W) true).mul h hf 0 (by
    intro l hl y
    exact (Degree.oneForm _).parity)
  rw [Nat.add_comm] at he
  simpa only [stepOp,ite_true,Node.form,Nat.mul_zero,pow_zero,one_smul,Nat.cast_one] using he

theorem prependEE (h : HaarWord n T F) :
    HaarWord (n+2) ((E : AddMonoid.End U)*E*T) (fun l y => -F (l+2) y) := by
  have he := h.prependE.prependE
  have eq : (-1:ℤ)^(n+1) * (-1)^n = -1 := by
    rw [← pow_add,show n+1+n=n+n+1 by omega,pow_succ,Even.neg_one_pow ⟨_,rfl⟩,one_mul]
  simpa only [smul_smul,eq,neg_one_smul,add_assoc,← mul_assoc] using he

local notation "k" => Univ.k (E : AddMonoid.End U) (HaarPathDomain.y (domain C μ g W)) (D*D-1)
local notation "K" n => Word.K C n

theorem pairK {n i : ℕ} (hi : i ≤ n) (ha : HaarWord i (k i) (K i)) (hb : HaarWord (n-i) (k (n-i)) (K (n-i))) :
    HaarWord n (k (min i n)*k (n-i)) (fun l y => K (min i n) l y*K (n-i) (l+i) y) := by
  have hf : WordPast i (K i) := fun l hl x hx => past_K C i hl x hx.ge
  have he := ha.mul hb hf 2 (fun l _ y => (Kernel.degree_K C y.tame y.v i l).parity)
  rw [min_eq_left hi]
  simpa only [Nat.add_sub_of_le hi,Even.neg_one_pow (even_two.mul_left (n-i)),one_smul] using he

theorem wordK (n : ℕ) : HaarWord n (k n) (K n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [Word.K,Univ.k,Kernel.K]
      exact curvature
    | 1 =>
      simp only [Word.K,Univ.k,Kernel.K]
      exact curvature.prependY
    | n+2 =>
      have hq : HaarWord n (∑ i ∈ Finset.range (n+1), k (min i n)*k (n-i))
          (fun l y => ∑ i ∈ Finset.range (n+1), K (min i n) l y*K (n-i) (l+i) y) := by
        refine sum fun i hi => ?_
        have := Finset.mem_range.mp hi
        exact pairK (by omega) (ih i (by omega)) (ih (n-i) (by omega))
      have he := (ih (n+1) (by omega)).prependY.add hq.prependEE
      simpa only [Word.K,Univ.k,Kernel.K,sub_eq_add_neg] using he

theorem wordW (n : ℕ) :
    HaarWord n (coeff n (Univ.W (E : AddMonoid.End U) (domain C μ g W).y (D*D-1)))
      (fun l y => Kernel.W C y.b y.v n l) := by
  cases n with
  | zero =>
    simp only [Univ.W,Univ.coeff_seg_zero,Kernel.W]
    exact zero 0
  | succ n =>
    simp only [Univ.W,Univ.coeff_seg_succ,Univ.coeff_K,Kernel.W]
    exact (wordK n).prependE

end HaarWord
end Bost.LocallyCompact.haarPathSpace
