module

public import Bost.LocallyCompact.HaarNested
public import Bost.LocallyCompact.HaarPathClock
public import Bost.An.Ops.Action

@[expose] public section

noncomputable section
open Function Filter MeasureTheory Set

namespace Bost.LocallyCompact.haarPathSpace

open Bost.An Bost.An.Ops Gr Node

variable {H M : Type} {A : Type*} [Group H] [MeasurableSpace M]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}

local notation "U" => haarPathSpace C μ g W

def nodeTree (μ : Measure M) (g : H → M → H) (W : H → M → A →L[ℝ] A) :
    HaarTransition M (Node H) A where
  measure := μ
  time x := x.v x.l
  next x t s := x.advance (g x.c t) s
  weight x := W x.c

omit [Group H] [CompleteSpace A] in
theorem nodeReach {n : ℕ} {x y : Node H} (h : (nodeTree μ g W).Reach n x y) :
    x.Prefix y ∧ y.l = x.l+n := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst y
    exact ⟨⟨le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩,by simp⟩
  | succ n ih =>
    obtain ⟨j,t,ht,hr⟩ := h
    obtain ⟨hp,he⟩ := ih hr
    have ht' : x.v x.l < t := ht
    refine ⟨(prefix_advance (g x.c j) ht').trans hp,?_⟩
    change y.l = (x.advance (g x.c j) t).l+n at he
    simp only [Node.advance,dite_eq_left ht'] at he
    omega

def nodeRead (x : Node H) (u : U) : Gr A :=
  (rep u).atCut x.b x.tame x.l x.c x.v

theorem nodeRead_eq (x : Node H) (u : U) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ x.l) :
    nodeRead x u I = u.val (x.row I hI) := by
  rw [nodeRead,State.atCut_apply _ _ _ _ _ (x.cuts.before x.hl) _ _ hI,(test u).read]
  rfl

theorem D_apply (u : U) (j : Row H) :
    (D u).val j = cov (C.liftForm A j.x.b 0) (rep u j.x j.c) j.v j.I := (test u).diff j

theorem D_square (u : U) (j : Row H) :
    (D (D u)).val j = (mapHom (algebraMap ℝ A) (C.omega j.x.b 0 j.v) * rep u j.x j.c j.v) j.I := by
  let a := C.liftForm A j.x.b 0
  let f := rep u j.x j.c
  have he (v : ℤ → ℝ) (hv : Ordered v) (I : Finset ℤ) (hI : I ⊆ j.I) :
      rep (D u) j.x j.c v I = cov a f v I := by
    let k : Row H := ⟨j.x,j.c,v,hv,I,fun i hi => j.old _ (hI hi)⟩
    exact ((test (D u)).read k).trans (D_apply u k)
  rw [D_apply]
  change cov a _ _ _ = _
  rw [← show cov a (cov a f) j.v = mapHom (algebraMap ℝ A) (C.omega j.x.b 0 j.v) * f j.v from
    C.cov_square j.x.tame 0 ((test u).smooth j.x j.c) j.v]
  conv_lhs => rw [cov,Gr.add_apply]
  conv_rhs => rw [cov,Gr.add_apply]
  congr 1
  · rw [d_apply,d_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [j.hv.perturb i (j.old i hi)] with t ht
    exact he _ ht _ (Finset.erase_subset _ _)
  exact Gr.mul_congr (fun _ _ => rfl) (he j.v j.hv)

theorem H_apply (u : U) (j : Row H) :
    ((D * D - 1 : AddMonoid.End U).toFun u).val j =
      (mapHom (algebraMap ℝ A) (C.omega j.x.b 0 j.v-1)*rep u j.x j.c j.v) j.I := by
  change (D (D u)).val j-u.val j = _
  rw [D_square,← (test u).read j,map_sub,map_one,sub_mul,one_mul,Gr.sub_apply]
  rfl

def stepOp (C : Conn H) (μ : Measure M) (g : H → M → H) (W : H → M → A →L[ℝ] A) (z : Bool) :
    AddMonoid.End (haarPathSpace C μ g W) :=
  if z then (domain C μ g W).y else E

def nodeFactor (z : Bool) (l : ℤ) (y : Node H) (u : U) :=
  C.z y.b l (l+1) y.v • (mapHom (algebraMap ℝ A) (Node.form C z l y) * nodeRead y u)

private theorem until_front {v w : ℤ → ℝ} (h : Until v w) (u : U)
    (x : History H) (c : H) (I : Finset ℤ) :
    (rep u).front x c v I = (rep u).front x c w I := by
  have he : (rep u) (x.next c) c (v ∘ Reidx.shift 1) = (rep u) (x.next c) c (w ∘ Reidx.shift 1) := by
    apply ((test u).supported (x.next c) c).eq
    intro i hi
    have hi₀ : i ≤ 0 := by
      rcases History.mem_cuts.mp hi with rfl|hi
      · exact le_rfl
      · by_contra! h'
        exact hi (by rw [(x.next c).tail i h'.le,(x.next c).tail (i+1) (by omega)])
    exact h (i+1) (by omega)
  rw [State.front,pull,pull,he]

private theorem until_piece {v w : ℤ → ℝ} (h : Until v w) (u : U)
    (x : History H) (c : H) (z : Bool) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ 1) :
    Node.piece z C (rep u) x c v I = Node.piece z C (rep u) x c w I := by
  have ht (J : Finset ℤ) :
      (rep u).transport C x c v J = (rep u).transport C x c w J := by
    simp only [State.transport,Conn.along,Conn.z,Gr.smul_apply,h.logZ C x c,until_front h u x c J]
  cases z
  · exact ht I
  · simp only [Node.piece,ite_true,Conn.bend]
    exact Gr.mul_congr
      (fun J hJ => by rw [mapHom_apply,mapHom_apply,h.y C x c J (fun i hi => hI i (hJ hi))])
      (fun J _ => ht J)

theorem nodePiece_step (x : Node H) (z : Bool) (u : U) (c : H) {t : ℝ} (ht : x.v x.l < t)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ x.l) :
    Node.piece z C (rep u) x.chart c (update x.time 1 t) (insert 1 (I.image (·-x.l))) =
      nodeFactor z x.l (x.advance c t) u (insert (x.l+1) I) := by
  let y := x.advance c t
  obtain ⟨hl,hc,hb,he⟩ := x.advanced c ht
  have hi : ∀ i ∈ insert 1 (I.image (·-x.l)), i ≤ 1 := by
    intro i h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact le_rfl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    have := hI _ hj
    omega
  have ha : push (Reidx.shift x.l)
      (Node.piece z C (rep u) x.chart c (y.v ∘ Reidx.shift x.l)) = nodeFactor z x.l y u := by
    have hp : x.Prefix y := prefix_advance c ht
    have htr := y.cuts.transport C y.tame x.hl (rep u)
    have hbe := y.cuts.bend C y.tame x.hl (rep u)
    change y.l = x.l+1 at hl
    change y.c = c at hc
    change y.b _ = c at hb
    rw [chart_eq hp,hb] at htr hbe
    cases z
    · simpa only [Node.piece,Node.form,nodeFactor,nodeRead,hl,hc,Bool.false_eq_true,ite_false,map_one,one_mul]
        using htr
    simpa only [Node.piece,Node.form,nodeFactor,nodeRead,hl,hc,ite_true,mul_smul_comm] using hbe
  rw [← ha,push_shift_apply,Finset.image_insert,show x.l+1-x.l = 1 by omega]
  exact until_piece he u x.chart c z _ hi

private theorem nodePiece_cd (z : Bool) (u : U) (x : History H) (c : H) :
    GCD 1 (Node.piece z C (rep u) x c) := by
  have ht := C.along_cd (x.tame_extend c) (((test u).firstSmooth (x.next c) c).pull (Reidx.shift 1))
  cases z
  · exact ht
  exact (((Kernel.cd_y C (x.tame_extend c) 0 1).of_le (by exact_mod_cast (le_top : (1:ℕ∞) ≤ ⊤))).mapHom
    _ (algebraMapCLM ℝ A).continuous).mul ht

private theorem nodePiece_top (z : Bool) (u : U) (x : History H) (c : H)
    (v : ℤ → ℝ) (ht : limit u ≤ v 1) : Node.piece z C (rep u) x c v = 0 := by
  have he : (rep u).front x c v = 0 := by
    rw [State.front,pull,(test u).top,map_zero]
    simpa only [Function.comp_apply,Reidx.shift_apply,zero_add] using ht
  cases z <;> simp [Node.piece,Conn.bend,State.transport,Conn.along,he]

private theorem nodePiece_ioi (z : Bool) (u : U) (x : History H) (c : H)
    (v : ℤ → ℝ) (I : Finset ℤ) {B : ℝ} (hl : limit u ≤ B) (hb : v 0 ≤ B) :
    let f := fun t => Node.piece z C (rep u) x c (update v 1 t) I
    IntegrableOn f (Ioi (v 0)) ∧ (∫ t in v 0..B, f t) = ∫ t in Ioi (v 0), f t := by
  let f := fun t => Node.piece z C (rep u) x c (update v 1 t) I
  have he : EqOn f 0 (Ioi B) := by
    intro t ht
    have h : limit u ≤ update v 1 t 1 := by rw [update_self]; exact hl.trans (le_of_lt ht)
    exact congrArg (fun a : Gr A => a I) (nodePiece_top z u x c _ h)
  have hz : IntegrableOn f (Ioi B) :=
    (integrableOn_congr_fun he measurableSet_Ioi).mpr (integrable_zero _ _ _)
  have hi := (((nodePiece_cd z u x c) I).differentiable_update le_rfl 1 v).continuous
    |>.intervalIntegrable (μ := volume) (v 0) B
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi hb]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi).union hz
  change (∫ t in v 0..B, f t) = ∫ t in Ioi (v 0), f t
  rw [← intervalIntegral.integral_interval_add_Ioi' hi hz,setIntegral_congr_fun measurableSet_Ioi he]
  simp [f]

theorem nodeIter_step (x : Node H) (z : Bool) (u : U) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ x.l) :
    (nodeTree μ g W).Iter 1 x (fun y => (-1 : ℤ)^I.card •
      nodeFactor z x.l y u (insert (x.l+1) I)) (nodeRead x (stepOp C μ g W z u) I) := by
  let j := x.row I hI
  let K := insert 1 (I.image (· - x.l))
  let f := fun k t => Node.piece z C (rep u) x.chart (g x.c k) (update x.time 1 t) K
  let q := domain C μ g W
  let B := q.upper j u
  obtain ⟨hL,_,hB⟩ := q.le_upper j u
  have hfi (k : M) : IntegrableOn (f k) (Ioi (x.v x.l)) ∧
      (∫ t in x.v x.l..B, f k t) = ∫ t in Ioi (x.v x.l), f k t := by
    have h := nodePiece_ioi z u x.chart (g x.c k) x.time K (B:=B) hL hB.le
    simpa only [f,Node.time,Function.comp_apply,Reidx.shift_apply,zero_add] using h
  let f' := fun k t => (-1 : ℤ)^I.card • f k t
  refine ⟨f',⟨fun k => ?_,?_⟩,?_⟩
  · change IntegrableOn (fun t => (-1 : ℤ)^I.card • f k t) (Ioi (x.v x.l))
    unfold IntegrableOn
    simpa only [Pi.smul_def,Int.cast_smul_eq_zsmul] using
      (hfi k).1.smul (((-1 : ℤ)^I.card : ℤ) : ℝ)
  · rw [nodeRead_eq _ _ hI]
    have he : ∀ k : M, (nodeTree μ g W).density x f' k =
        W j.c k (segInt B (Node.piece z C (rep u) x.chart (g j.c k)) x.time j.I) := by
      intro k
      have hc : j.I.card = I.card :=
        Finset.card_image_of_injective _ (fun _ _ h => sub_left_injective h)
      change W x.c k (∫ t in Ioi (x.v x.l), (-1:ℤ)^I.card • f k t) =
        W x.c k ((-1:ℤ)^j.I.card • ∫ t in x.time 0..B, f k t)
      rw [hc]
      have hint : (∫ t in Ioi (x.v x.l), (-1 : ℤ)^I.card • f k t) =
          (-1 : ℤ)^I.card • ∫ t in Ioi (x.v x.l), f k t := by
        simp_rw [← Int.cast_smul_eq_zsmul ℝ]
        exact integral_smul _ _
      have ht0 : x.time 0 = x.v x.l := by
        simp only [Node.time,Function.comp_apply,Reidx.shift_apply,zero_add]
      rw [hint, ← (hfi k).2, ht0]
    rw [funext he]
    cases z
    · exact (test u).integral j B hL hB
    · exact ⟨q.integralPaths.int_bend j u, ((q.integralPaths.bend j u).trans
        ((test (q.y u)).read j))⟩
  · intro k t ht
    exact congrArg ((-1:ℤ)^I.card • ·) (nodePiece_step x z u (g x.c k) ht I hI).symm

end Bost.LocallyCompact.haarPathSpace
