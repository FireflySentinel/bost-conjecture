import Bost.An.Scalar.Bounds

/-!
# Products on a string of cuts

Order the factors as integrated one-forms, endpoint terms and then
curvatures. The last two families have even degree, so no signs are
introduced. A differentiated term has one exceptional factor between
two such products.
-/

noncomputable section
namespace Bost.An.Scalar.Frame
open Gr
variable {H : Type} [Group H] (F : Frame H)

def width (i : ℤ) := F.v (i+1) - F.v i
def Y (i j : ℤ) := ∫ s in F.v i..F.v (i+1), F.C.beta F.v F.b s j
def U (i j : ℤ) := F.C.beta F.v F.b (F.v i) j
def V (s : ℝ) := twoForm (F.C.M F.v F.b s)

theorem width_nn (i : ℤ) : 0 ≤ F.width i := sub_nonneg.mpr (F.mono (by omega))

theorem Y_le (i j : ℤ) : |F.Y i j| ≤ F.B * F.width i := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := F.v i) (b := F.v (i+1))
    (f := fun s => F.C.beta F.v F.b s j) (C := F.B)
    (fun s _ => by simpa using F.beta s j)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (F.mono (show i ≤ i+1 by omega)))] at h
  exact h

theorem bound_wedge (ys : List ℤ) (h : (ys.map F.width).sum ≤ 9) :
    F.Bound 1 F.E (wedge F.Y ys) := by
  refine ⟨le_rfl,F.Epos.le,fun I => ?_⟩
  by_cases hn : wedge F.Y ys I = 0
  · rw [hn,abs_zero]
    exact mul_nonneg F.Epos.le (F.w_nonneg le_rfl _)
  have hi := wedge_card F.Y ys I hn
  by_cases hy : ys = []
  · rw [hy] at hi ⊢
    have hh : I = ∅ := Finset.card_eq_zero.mp hi
    rw [hh]
    simpa [wedge,one_apply,w,wgt,Wt] using F.hE
  have hl : 0 < ys.length := List.length_pos_iff.mpr hy
  refine (abs_short_le F.Y ys I F.width F.width_nn h F.hB F.Y_le hn hl).trans
    ((F.short _ hl).trans ?_)
  rw [w,wgt,one_mul,hi,← mul_assoc]
  exact le_mul_of_one_le_right (mul_nonneg F.Epos.le
    (pow_nonneg (mul_nonneg F.hζ.le (Lk_nonneg F.hn.le _)) _)) (Kernel.wt_one _ _ F.hR)

theorem bound_pairs (ps : List ℤ) : F.Bound 1 1 (pairs F.U ps) := by
  refine ⟨le_rfl,zero_le_one,fun I => ?_⟩
  rw [one_mul]
  by_cases hn : pairs F.U ps I = 0
  · rw [hn,abs_zero]
    exact F.w_nonneg le_rfl _
  obtain ⟨hi,hu⟩ := abs_pairs_le F.U ps I F.hB (fun i j => F.beta _ j) hn
  by_cases hp : ps = []
  · exact hu.trans (by simpa [hp] using F.w_one I)
  have hl : 0 < ps.length := List.length_pos_iff.mpr hp
  apply hu.trans
  apply (F.pulse _ hl).trans
  rw [w,wgt,one_mul,hi]
  exact le_mul_of_one_le_right (pow_nonneg (mul_nonneg F.hζ.le (Lk_nonneg F.hn.le _)) _)
    (Kernel.wt_one _ _ F.hR)

def Range (ss : List ℝ) := ∀ s ∈ ss, s ∈ Set.Icc F.start (F.start + 9)

theorem bound_V (ss : List ℝ) (hs : F.Range ss) :
    F.Bound 1 1 (ss.map F.V).prod := by
  refine ⟨le_rfl,zero_le_one,fun I => ?_⟩
  rw [one_mul]
  by_cases h : I.card = 2 * ss.length
  · rw [w,one_mul]; exact F.curv ss I hs h
  · change |(ss.map fun s => twoForm (F.C.M F.v F.b s)).prod I| ≤ _
    rw [prod_twoForm_of_card_ne _ _ h,abs_zero]
    exact F.w_nonneg le_rfl _

def form (ys ps : List ℤ) (ss : List ℝ) :=
  wedge F.Y ys * (pairs F.U ps * (ss.map F.V).prod)

theorem V_commute (ss : List ℝ) (f : Gr ℝ) : Commute (ss.map F.V).prod f := by
  apply even_commute (fun _ _ => Commute.all _ _)
  induction ss with
  | nil => simp
  | cons i ss ih => simp [V,ih]

theorem form_mul (y p : List ℤ) (s : List ℝ) (y' p' : List ℤ) (s' : List ℝ) :
    F.form y p s * F.form y' p' s' = F.form (y++y') (p++p') (s++s') := by
  have h := (pairs_commute F.U p (wedge F.Y y')).mul_left (F.V_commute s (wedge F.Y y'))
  have hw : wedge F.Y (y++y') = wedge F.Y y * wedge F.Y y' := by simp [wedge]
  have hp : pairs F.U (p++p') = pairs F.U p * pairs F.U p' := by simp [pairs]
  rw [form,form,form,hw,hp,List.map_append,List.prod_append]
  rw [mul_assoc,← mul_assoc (pairs F.U p * _),h.eq]
  simp only [mul_assoc]
  rw [← mul_assoc (s.map F.V).prod,(F.V_commute s _).eq,mul_assoc]

def Core (t : ℝ) (f : Gr ℝ) : Prop :=
  ∃ y p s, (y.map F.width).sum ≤ t ∧ F.Range s ∧ f = F.form y p s

def Hit (t : ℝ) (f : Gr ℝ) : Prop :=
  ∃ (r u : ℝ) (x d y : Gr ℝ), r + u ≤ t ∧ F.Core r x ∧ F.Bound 1 F.P d ∧
    F.Core u y ∧ f = x * d * y

variable {F} {t t' : ℝ} {f g : Gr ℝ}

theorem Core.one (F : Frame H) {t : ℝ} (ht : 0 ≤ t) : F.Core t 1 :=
  ⟨[],[],[],by simpa using ht, by simp [Range], by simp [form,pairs,wedge]⟩

theorem Core.nn (h : F.Core t f) : 0 ≤ t := by
  obtain ⟨y,_,_,hy,_⟩ := h
  refine le_trans (List.sum_nonneg ?_) hy
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact F.width_nn _

theorem Core.mono (h : F.Core t f) (ht : t ≤ t') : F.Core t' f := by
  obtain ⟨y,p,s,hy,hs,hf⟩ := h
  exact ⟨y,p,s,hy.trans ht,hs,hf⟩

theorem Core.mul (h : F.Core t f) (k : F.Core t' g) : F.Core (t+t') (f*g) := by
  obtain ⟨y,p,s,hy,hs,rfl⟩ := h
  obtain ⟨y',p',s',hy',hs',rfl⟩ := k
  refine ⟨_,_,_,?_,?_,F.form_mul y p s y' p' s'⟩
  · simpa using add_le_add hy hy'
  · intro x hx
    exact (List.mem_append.mp hx).elim (hs x) (hs' x)

theorem Core.bound (h : F.Core t f) (ht : t ≤ 9) : F.Bound 4 F.E f := by
  obtain ⟨y,p,s,hy,hs,rfl⟩ := h
  have ha := (F.bound_wedge y (hy.trans ht)).raise (show (1:ℝ) ≤ 2 * 1 by norm_num)
  have hb := (F.bound_pairs p).mul (F.bound_V s hs)
  have h := ha.mul hb
  norm_num at h
  exact h

theorem Hit.of_bound (h : F.Bound 1 F.P f) (ht : 0 ≤ t) : F.Hit t f :=
  ⟨0,0,1,f,1,by simpa using ht,Core.one F le_rfl,h,Core.one F le_rfl,by simp⟩

theorem Hit.mono (h : F.Hit t f) (ht : t ≤ t') : F.Hit t' f := by
  obtain ⟨r,u,x,d,y,h₁,h₂⟩ := h
  exact ⟨r,u,x,d,y,h₁.trans ht,h₂⟩

theorem Hit.mul (h : F.Hit t f) (k : F.Core t' g) : F.Hit (t+t') (f*g) := by
  obtain ⟨r,u,x,d,y,h₁,hx,hd,hy,rfl⟩ := h
  exact ⟨r,u+t',x,d,y*g,by linarith,hx,hd,hy.mul k,mul_assoc _ _ _⟩

theorem Core.hit (h : F.Core t f) (k : F.Hit t' g) : F.Hit (t+t') (f*g) := by
  obtain ⟨r,u,x,d,y,h₁,hx,hd,hy,rfl⟩ := k
  exact ⟨t+r,u,f*x,d,y,by linarith,h.mul hx,hd,hy,by simp [mul_assoc]⟩

theorem Hit.bound (h : F.Hit t f) (ht : t ≤ 9) : F.Bound 16 (F.E * F.P * F.E) f := by
  obtain ⟨r,u,x,d,y,h₁,hx,hd,hy,rfl⟩ := h
  have h₂ := (hx.bound (by linarith [hy.nn])).mul (hd.raise (by norm_num : (1:ℝ) ≤ 4))
  have h₃ := (hy.bound (by linarith [hx.nn])).raise (by norm_num : (4:ℝ) ≤ 2*4)
  norm_num at h₂ h₃
  have h := h₂.mul h₃
  norm_num at h
  exact h

end Bost.An.Scalar.Frame
