module

public import Bost.An.Rows.ItineraryR

@[expose] public section

noncomputable section
open scoped ENNReal unitInterval
namespace Bost.An.Rows
open Kernel Ops
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {m : ℕ} {L : WordLen H} {a M ε : ℝ} {N : ℕ}

def tailProd (p : H → A) (q : Fin m → H) := ((List.ofFn q).map p).prod

omit [Group H] [NormedAlgebra ℝ A] in
theorem product_cons (p : H → A) (k : H) (q : Fin m → H) :
    product p (Fin.cons k q) = p k * tailProd p q := by simp [product,tailProd,List.ofFn_succ]

omit [Group H] [NormedAlgebra ℝ A] in
theorem tailProd_bound (p : H → A) (q : Fin m → H) :
    ‖tailProd p q‖ ≤ (∏ i, ‖p (q i)‖) * ‖(1:A)‖ := by
  have hl (l : List A) : ‖l.prod‖ ≤ (l.map norm).prod * ‖(1:A)‖ := by
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.prod_cons,List.map_cons,List.prod_cons,mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  simpa [tailProd,List.map_ofFn,Fin.prod_ofFn,Function.comp_def] using hl ((List.ofFn q).map p)

def qLength (L : WordLen H) (q : Fin m → H) (J : Finset ℤ) :=
  ∏ i ∈ J, ell L (fun j => walk (Fin.cons 1 q) j.toNat) i

theorem qLength_eq (L : WordLen H) (x : History H) (k : H) (q : Fin m → H)
    {J : Finset ℤ} (hj : J ∈ choices m) :
    ∏ i ∈ J, ell L (extendB x k q) i = qLength L q J := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have hp := (Finset.mem_Ioo.mp (mem_choices.mp hj hi)).1
  simp [ell,extendB,hp.not_ge,show ¬ i+1 ≤ 0 by omega,walk_cons _ _ (show 0 < i.toNat by omega),
    walk_cons _ _ (show 0 < (i+1).toNat by omega),mul_assoc]

theorem qLength_bound (L : WordLen H) (q : Fin m → H) {J : Finset ℤ} (hj : J ∈ choices m) :
    ‖qLength L q J‖ ≤ quad L q := by
  let b := fun j : ℤ => walk (Fin.cons 1 q) j.toNat
  have he (i : Fin m) : ell L b (pos i) = 1 + L.len (q i) := by
    have h : b (pos i+1) = b (pos i) * q i := by
      simpa [b,pos,show ((i.val:ℤ)+1+1).toNat = i.val+1+1 by omega] using walk_step (Fin.cons 1 q) i.succ
    simp [ell,h]
  have h1 (i : ℤ) : 1 ≤ ell L b i := le_add_of_nonneg_right (Nat.cast_nonneg _)
  change ‖∏ i ∈ J, ell L b i‖ ≤ _
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => zero_le_one.trans (h1 i))]
  have hs : J ⊆ future m := fun i hi => by
    obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp (mem_choices.mp hj hi)
    exact Finset.mem_Ioc.mpr ⟨hl,hr.le⟩
  refine (Finset.prod_le_prod_of_subset_of_one_le₀ hs (fun i _ => zero_le_one.trans (h1 i)) (fun i _ _ => h1 i)).trans ?_
  rw [future_prod,quad]
  exact Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (h1 _)) fun i _ => by
    rw [he]
    exact le_self_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by decide)

def qTime (n ρ ζ : ℝ) (J : Finset ℤ) (u : Fin m → ℝ) :=
  (ζ * Lk n J.card)^J.card * NN n ρ (time u) J

theorem qTime_cont (n ρ ζ : ℝ) (J : Finset ℤ) :
    Continuous (qTime (m:=m) n ρ ζ J) := by
  refine continuous_const.mul (continuous_finsetProd _ fun i _ =>
    Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num)))
  have hv := continuous_time (t:=fun x : Fin m → ℝ => x) continuous_id
  unfold nbr vth
  fun_prop

theorem Z_tail (L : WordLen H) (n ρ ζ : ℝ) (x : History H) (k : H) (q : Fin m → H)
    {J : Finset ℤ} (hj : J ∈ choices m) (v : ℤ → ℝ) (u : Fin m → ℝ) :
    Z L n ρ ζ (extendT v u) (extendB x k q) J = qLength L q J * qTime n ρ ζ J u := by
  have he (i : ℤ) (hi : i ∈ J) : extendT v u i = time u i := by
    obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp (mem_choices.mp hj hi)
    simp [extendT,hl.not_ge,hr.le]
  rw [Z,Wt_eq,qLength_eq _ _ _ _ hj,qTime,mul_left_comm]
  congr 2
  unfold NN
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : nbr n ρ (extendT v u) J i = nbr n ρ (time u) J i := by
    refine Finset.sum_congr rfl fun j hj' => ?_
    rw [he i hi,he j hj']
  rw [h]

omit [NormedAlgebra ℝ A] in
theorem tailSummable (p : H → A) (hp : Moment L a M (fun g => ‖p g‖ₑ)) (ha : 0 < a)
    (m : ℕ) : Summable (fun q : Fin m → H => quad L q * ‖tailProd p q‖) := by
  have hc := ENNReal.summable_toReal (ne_top_of_le_ne_top (ENNReal.pow_ne_top
    (n:=m) ENNReal.ofReal_ne_top) (charge_sum hp m))
  refine Summable.of_nonneg_of_le (fun q => mul_nonneg (zero_le_one.trans (quad_one L q))
    (norm_nonneg _)) ?_ (hc.mul_right ‖(1:A)‖)
  intro q
  have hq := zero_le_one.trans (quad_one L q)
  rw [charge_eq,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),letters,
    ENNReal.toReal_prod]
  simp only [toReal_enorm]
  calc
    _ ≤ quad L q * ((∏ i, ‖p (q i)‖) * ‖(1:A)‖) :=
      mul_le_mul_of_nonneg_left (tailProd_bound p q) hq
    _ = ((∏ i, ‖p (q i)‖) * quad L q) * ‖(1:A)‖ := by ring
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_left hq (Real.one_le_exp (by positivity))

variable [CompleteSpace A]
namespace Scale
variable (d : Scale L a M N ε) (p : H → A) (F : Sections H A)

def tailValue (J : ↥(choices m)) (q : Fin m → H) (u : Fin m → ℝ) : A :=
  (qLength L q J.val * qTime d.n d.ρ d.ζ J.val u) •
    (tailProd p q * ev (target (Fin.cons 1 q) J) u F)

omit [CompleteSpace A] in
theorem tailValue_cont (J : ↥(choices m)) (q : Fin m → H) :
    ContinuousOn (d.tailValue p F J q) (simplex m) :=
  (continuous_const.mul (qTime_cont _ _ _ _)).continuousOn.smul
    (continuousOn_const.mul (ev_cont (target (Fin.cons 1 q) J) F))

omit [CompleteSpace A] in
theorem tailValue_bound (hp : Moment L a M (fun g => ‖p g‖ₑ)) (J : ↥(choices m)) :
    ∃ w : (Fin m → H) → ℝ, Summable w ∧
      ∀ q u, u ∈ simplex m → ‖d.tailValue p F J q u‖ ≤ w q := by
  obtain ⟨D,hD⟩ := (compact_simplex m).exists_bound_of_continuousOn
    (qTime_cont d.n d.ρ d.ζ J.val).continuousOn
  refine ⟨_,(tailSummable p hp d.ha m).mul_right (D * ‖F‖),fun q u hu => ?_⟩
  rw [tailValue,norm_smul,norm_mul,mul_mul_mul_comm (quad L q)]
  exact mul_le_mul (mul_le_mul (qLength_bound _ _ J.property) (hD u hu) (norm_nonneg _)
    (zero_le_one.trans (quad_one _ _))) ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (ev_norm _ _ _) (norm_nonneg _))) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans (quad_one _ _)) ((norm_nonneg _).trans (hD u hu)))

end Scale
end Bost.An.Rows
