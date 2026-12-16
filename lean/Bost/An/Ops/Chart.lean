import Bost.An.Ops.WeightedAction
import Bost.An.Rows.Order

/-! # Identification of the terminal history with the normalized chart -/
noncomputable section
namespace Bost.An.Rows.Chart
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {m : ℕ}
variable (x : Chart H) (t : Fin x.m → ℝ) (u : Fin m → ℝ)
    (g : Fin (m+1) → H) (J : Finset ℤ) (hJ : J ∈ choices m)

def column (hv : Before (x.clock t u) m) : Row H :=
  space.colRow (x.path g) (x.tame_path g) (x.clock t u) m hv (endPt g)
    (Column.ofAbsolute m J (mem_choices.mp hJ))

theorem column_marks (hv : Before (x.clock t u) m) :
    ∀ i ∈ (x.column t u g J hJ hv).I, -(m:ℤ) < i ∧ i < 0 := by
  intro i hi
  change i ∈ J.image (· - (m:ℤ)) at hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  have := Finset.mem_Ioo.mp (mem_choices.mp hJ ha)
  omega

theorem column_same (hv : Before (x.clock t u) m) (hu : 1 ≤ time u m)
    (k : Row H) (hkI : k.I = J.image (· - (m:ℤ)))
    (hkv : k.v = (Chart.mk m g J hJ).v u) (hkb : k.x.b = (Chart.mk m g J hJ).b)
    (hkc : k.c = 1) : (x.column t u g J hJ hv).Same k (-(m:ℤ)) := by
  have hm : 0 < m := by
    by_contra! h
    obtain rfl : m = 0 := by omega
    norm_num at hu
  have hv' (i : ℤ) : (x.column t u g J hJ hv).v i =
      x.clock t u (i+m) - x.clock t u m := by
    simp [column,space.colRow,Row.atZero,Row.atCut]
  refine ⟨hkI.symm,by omega,?_,?_,?_,?_⟩
  · rw [hv',hv',neg_add_cancel,zero_add,clock_zero,clock_nonneg _ _ _ (by omega : 0 ≤ (m:ℤ))]
    linarith
  · rw [hkv,v_zero,v]
    norm_num [hm.ne']
  · intro i hi h0
    rw [hkv,hv',clock_nonneg _ _ _ (by omega : 0 ≤ i+(m:ℤ)),
      clock_nonneg _ _ _ (by omega : 0 ≤ (m:ℤ))]
    change _ = if 0 ≤ i then 0 else if i + m ≤ 0 then ((i+m:ℤ):ℝ) - 10
      else time u (i+m) - time u m
    split
    · obtain rfl : i = 0 := by omega
      simp
    rw [ite_eq_right (by omega : ¬i + (m:ℤ) ≤ 0)]
  intro i hi h0
  rw [hkc,hkb,inv_one,one_mul]
  change (endPt g)⁻¹ * x.path g (min i 0 + m) =
    (endPt g)⁻¹ * walk g (max 1 (min i 0 + m).toNat)
  rw [min_eq_left h0,path,ite_eq_right (by omega : ¬i + (m:ℤ) ≤ 0),max_eq_right (by omega)]

variable (L : WordLen H) (n ρ ζ : ℝ)

theorem column_apply (ht : Interior t) (hu : Interior u) (hl : 1 ≤ time u m)
    (f : space.relative C p) :
    space.weightedRow L n ρ ζ f (x.column t u g J hJ (x.before ht hu)) =
      space.weightedRow L n ρ ζ f ((Chart.mk m g J hJ).toRow u hu) :=
  space.weighted_congr L n ρ ζ f
    (x.column_same t u g J hJ (x.before ht hu) hl _ rfl rfl rfl rfl)
    (x.column_marks t u g J hJ (x.before ht hu))

def sample (f : space.relative C p) (hu : Interior u) (K : Finset ℤ) : A :=
  if h : K ∈ choices m then
    space.weightedRow L n ρ ζ f ((Chart.mk m g K h).toRow u hu)
  else 0

theorem entry_apply (ht : Interior t) (hu : Interior u) (hl : 1 ≤ time u m)
    (f : space.relative C p) (d : Piece)
    (hn : 0 < n) (hr : 1 ≤ ρ) (hz : 0 < ζ) :
    (∑ K ∈ choices m, x.entry d C L n ρ ζ t g K u • sample u g L n ρ ζ f hu K) =
      let v := x.clock t u
      let b := x.path g
      let a := d.form C b v m
      (C.z b 0 m v / Z L n ρ ζ v b x.mark) • ((-1 : ℝ)^(m*x.mark.card) •
        ((Gr.mapHom (algebraMap ℝ A) a * space.centered f b (x.tame_path g) v m
          (endPt g)) (x.mark ∪ future m))) := by
  have hlen : x.clock t u 0 + 1 ≤ x.clock t u m := by
    rw [clock_zero,zero_add,clock_nonneg _ _ _ (by omega : 0 ≤ (m:ℤ))]
    exact hl
  dsimp only
  rw [← space.weighted_action L n ρ ζ f d _ _ _ _ (x.before ht hu) _ _ x.old hlen
    (x.track ht.1 hu.1 g).mono hn hr hz,choices,← Column.sum_window]
  refine Finset.sum_congr rfl fun K hK => ?_
  have h : K.move m ∈ choices m := mem_choices.mpr ((Column.mem_window m K).mp hK)
  rw [sample,dite_eq_left h,← x.column_apply t u g _ h L n ρ ζ ht hu hl f,column,
    Column.ofAbsolute_move]
  rfl

end Bost.An.Rows.Chart
