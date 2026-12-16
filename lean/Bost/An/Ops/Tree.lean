import Bost.An.Ops.Branch

/-! # The one-letter formula on the tree -/
noncomputable section
open Function MeasureTheory
namespace Bost.An.Ops.Node
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

omit [Group H] in
theorem chart_eq {x y : Node H} (h : x.Prefix y) :
    History.atCut y.b y.tame x.l = x.chart := by
  have he : (History.atCut y.b y.tame x.l).b = x.chart.b :=
    funext fun i => h.labels (min i 0 + x.l) (by omega)
  generalize History.atCut y.b y.tame x.l = a at *
  generalize x.chart = b at *
  cases a; cases b; congr

omit [Group H] in
theorem advanced (x : Node H) (g : H) {t : ℝ} (ht : x.v x.l < t) :
    (x.advance g t).l = x.l+1 ∧ (x.advance g t).c = g ∧
    (x.advance g t).b (x.l+1) = g ∧
    Until (update x.time 1 t) ((x.advance g t).v ∘ Reidx.shift x.l) := by
  rw [advance,dite_eq_left ht]
  refine ⟨rfl,rfl,?_,?_⟩
  · simp [letters]
  intro i hi
  change update x.time 1 t i = x.times t (i+x.l)
  by_cases he : i = 1
  · simp [he,times]
  rw [update_of_ne he,times,ite_eq_left (by omega : i+x.l ≤ x.l)]
  rfl

def factor (C : Conn H) (z : Bool) (l : ℤ) (y : Node H) (u : space C p) :=
  C.z y.b l (l+1) y.v • (mapHom (algebraMap ℝ A) (form C z l y) * y.read u)

theorem piece_step (x : Node H) (z : Bool) (u : space C p) (g : H)
    {t : ℝ} (ht : x.v x.l < t) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ x.l) :
    piece z C (space.rep u) x.chart g (update x.time 1 t) (insert 1 (I.image (·-x.l))) =
      factor C z x.l (x.advance g t) u (insert (x.l+1) I) := by
  let y := x.advance g t
  obtain ⟨hl,hc,hb,he⟩ := x.advanced g ht
  have hv : Ordered (update x.time 1 t ∘ Reidx.shift 1) :=
    (x.cuts.before x.hl).advance (by simpa [time] using ht)
  have hw : Ordered ((y.v ∘ Reidx.shift x.l) ∘ Reidx.shift 1) := by
    have h : (y.v ∘ Reidx.shift x.l) ∘ Reidx.shift 1 = y.v ∘ Reidx.shift y.l := by
      funext i
      change y.v (i+1+x.l) = y.v (i+(x.advance g t).l)
      rw [hl]; congr 1; omega
    rw [h]; exact y.cuts.before y.hl
  have hi : ∀ i ∈ insert 1 (I.image (·-x.l)), i ≤ 1 := by
    intro i h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact le_rfl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    have := hI _ hj
    omega
  have ha : push (Reidx.shift x.l)
      (piece z C (space.rep u) x.chart g (y.v ∘ Reidx.shift x.l)) = factor C z x.l y u := by
    have hp : x.Prefix y := prefix_advance g ht
    have htr := y.cuts.transport C y.tame x.hl (space.rep u)
    have hbe := y.cuts.bend C y.tame x.hl (space.rep u)
    change y.l = x.l+1 at hl
    change y.c = g at hc
    change y.b _ = g at hb
    rw [chart_eq hp,hb] at htr hbe
    cases z
    · simpa only [piece,form,factor,read,hl,hc,Bool.false_eq_true,ite_false,map_one,one_mul]
        using htr
    simpa only [piece,form,factor,read,hl,hc,ite_true,mul_smul_comm] using hbe
  rw [← ha,push_shift_apply,Finset.image_insert,show x.l+1-x.l = 1 by omega]
  cases z
  · exact he.transport C x.chart g u hv hw _ hi
  exact he.bend C x.chart g u hv hw _ hi

theorem iter_step (x : Node H) (z : Bool) (u : space C p)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ x.l) :
    (tree p).Iter 1 x (fun y => (-1 : ℤ)^I.card •
      factor C z x.l y u (insert (x.l+1) I)) (x.read (op C p z u) I) := by
  let j := x.row I hI
  let K := insert 1 (I.image (· - x.l))
  let f := fun g t => piece z C (space.rep u) x.chart g (update x.time 1 t) K
  let q := space.domain C p
  let B := q.bound j u
  obtain ⟨hL,_,hB⟩ := q.le_bound j u
  have hfi (g : H) : IntegrableOn (f g) (Set.Ioi (x.v x.l)) ∧
      (∫ t in x.v x.l..B, f g t) = ∫ t in Set.Ioi (x.v x.l), f g t := by
    have h := piece_ioi (C:=C) z u x.chart g x.time K (B:=B) hL hB.le
    simpa only [f,time,Function.comp_apply,Reidx.shift_apply,zero_add] using h
  rw [show (1:ℕ) = 0+1 by rfl,Transition.Iter]
  refine ⟨fun g t => (-1 : ℤ)^I.card • f g t,⟨fun g => (by simp only [← Int.cast_smul_eq_zsmul ℝ ((-1:ℤ)^I.card)]; exact (hfi g).1.smul (((-1:ℤ)^I.card:ℤ):ℝ)),?_⟩,?_⟩
  · rw [read_eq _ _ hI]
    have hs : HasSum (fun g => p (x.c⁻¹*g) *
        segInt B (piece z C (space.rep u) x.chart g) x.time j.I) ((op C p z u).val j) := by
      cases z
      · exact space.E_apply u j hL hB
      exact space.curvature C p u j
    refine hs.congr_fun fun g => ?_
    have hc : j.I.card = I.card :=
      Finset.card_image_of_injective _ (fun _ _ h => sub_left_injective h)
    change p (x.c⁻¹*g) * (∫ t in Set.Ioi (x.v x.l), (-1 : ℤ)^I.card • f g t) =
      p (x.c⁻¹*g) * ((-1 : ℤ)^j.I.card • ∫ t in x.time 0..B, f g t)
    simp only [← Int.cast_smul_eq_zsmul ℝ ((-1:ℤ)^I.card)]
    rw [hc,← Int.cast_smul_eq_zsmul ℝ ((-1:ℤ)^I.card),integral_smul,← (hfi g).2,show x.time 0 = x.v x.l by simp [time]]
  intro g t ht
  rw [Transition.Iter]
  exact congrArg ((-1 : ℤ)^I.card • ·) (piece_step x z u g ht I hI).symm

end Bost.An.Ops.Node
