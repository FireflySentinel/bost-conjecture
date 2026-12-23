module

public import Bost.LocallyCompact.CosetConnectionLabels
public import Bost.LocallyCompact.CosetLabels
public import Bost.An.Rows.Coordinates
public import Bost.An.Ops.Minors
public import Bost.An.Ops.Smooth

@[expose] public section

noncomputable section
open Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Bost.An.Conn.RespectsCosetLabels

open Bost.An Bost.An.Gr Bost.An.Kernel

variable {G X : Type*} [Group G] [MulAction G X] {C : Conn G} {o : X}
  (hC : C.RespectsCosetLabels o) {b b' : ℤ → G} (hb : Tame b) (hb' : Tame b')
  (he : ∀ i, b i • o = b' i • o)

include hC hb hb' he

theorem endpoint (v : ℤ → ℝ) (l i : ℤ) : C.endpoint b v l i = C.endpoint b' v l i := by
  simp only [Conn.endpoint,hC b b' hb hb' he,hC.theta hb hb' he]

theorem omega (l : ℤ) : C.omega b l = C.omega b' l := by
  unfold Conn.omega
  congr 1
  funext v
  unfold Conn.form
  rw [funext (hC.endpoint hb hb' he v l)]

theorem y (l r : ℤ) (v : ℤ → ℝ) : C.y b l r v = C.y b' l r v := by
  unfold Conn.y
  simp_rw [hC.beta hb hb' he]

theorem K (v : ℤ → ℝ) (n : ℕ) (l : ℤ) : Kernel.K C b v n l = Kernel.K C b' v n l := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => rw [Kernel.K,Kernel.K,hC.omega hb hb' he]
    | 1 => rw [Kernel.K,Kernel.K,hC.omega hb hb' he,hC.y hb hb' he]
    | n+2 =>
      rw [Kernel.K,Kernel.K,hC.y hb hb' he,ih (n+1) (by omega)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [ih (min i n) (by omega),ih (n-i) (by omega)]

theorem W (v : ℤ → ℝ) (n : ℕ) (l : ℤ) : Kernel.W C b v n l = Kernel.W C b' v n l := by
  cases n with
  | zero => rfl
  | succ n => simp only [Kernel.W,hC.K hb hb' he]

theorem R (v : ℤ → ℝ) (n : ℕ) (l : ℤ) : Kernel.R C b v n l = Kernel.R C b' v n l := by
  simp only [Kernel.R,hC.W hb hb' he]

theorem S (v : ℤ → ℝ) (n : ℕ) (l : ℤ) : Kernel.S C b v n l = Kernel.S C b' v n l := by
  have hR : (fun u => Kernel.R C b u n l) = fun u => Kernel.R C b' u n l :=
    funext fun u => hC.R hb hb' he u n l
  have hconn : Kernel.connection C b v n l = Kernel.connection C b' v n l := by
    unfold Kernel.connection
    congr 1
    funext i
    simp only [hC.endpoint hb hb' he]
    rw [show C.logZ b l (l+n) = C.logZ b' l (l+n) from funext fun w => hC.logZ hb hb' he w l (l+n)]
  simp only [Kernel.S,hconn,hC.R hb hb' he,hC.W hb hb' he]

end Bost.An.Conn.RespectsCosetLabels

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Rows Bost.An.Kernel Bost.An.Gr

variable {G : Type*} [Group G] {m : ℕ}

def kernelLabels (x : History G) (u : Fin (m+1) → HaarLabel G) : ℤ → G :=
  extendB x (HaarLabel.groupValue (u 0)) (fun i => HaarLabel.groupValue (u i.succ))

theorem tame_kernelLabels (x : History G) (u : Fin (m+1) → HaarLabel G) : Tame (kernelLabels x u) :=
  extendB_tame ..

def kernelCutTimes (t : Fin m → NNReal) (i : Fin m) : ℝ := ∑ j ∈ Finset.Iic i, (t j : ℝ)

def kernelTimes (v : ℤ → ℝ) (t : Fin m → NNReal) : ℤ → ℝ := extendT v (kernelCutTimes t)

theorem kernelTimes_length (v : ℤ → ℝ) (t : Fin m → NNReal) :
    len (kernelTimes v t) 0 m = ∑ j, (t j : ℝ) := by
  cases m with
  | zero => simp [len]
  | succ m =>
    have he : (m+1:ℤ) = pos (Fin.last m) := by simp [pos]
    simp only [len,zero_add,kernelTimes,extendT,sub_self,sub_zero,
      ite_eq_right (show ¬ ((m+1:ℕ):ℤ) ≤ 0 by omega),ite_eq_left le_rfl]
    rw [Nat.cast_succ,he,time_pos,kernelCutTimes]
    have htop : Finset.Iic (Fin.last m) = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic,Finset.mem_univ,iff_true]
      exact Fin.le_last j
    rw [htop]

theorem kernelTimes_orderedOn (v : ℤ → ℝ) (t : Fin m → NNReal) {i j : ℤ}
    (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ m) : kernelTimes v t i ≤ kernelTimes v t j := by
  have hpos (a : Fin m) : kernelTimes v t (pos a) = kernelCutTimes t a := by
    have hp : 0 < pos a := by unfold pos; positivity
    have hm : pos a ≤ m := by unfold pos; omega
    simp only [kernelTimes,extendT,ite_eq_right (not_le.mpr hp),ite_eq_left hm,time_pos]
  by_cases hj₀ : j = 0
  · have hi₀ : i = 0 := by omega
    simp only [hi₀,hj₀,le_refl]
  let b : Fin m := ⟨(j-1).toNat,by omega⟩
  have hb : j = pos b := by dsimp only [pos,b]; omega
  by_cases hi₀ : i = 0
  · rw [hb,hpos,hi₀]
    simp only [kernelTimes,extendT,sub_self]
    exact Finset.sum_nonneg (fun k _ => NNReal.coe_nonneg (t k))
  let a : Fin m := ⟨(i-1).toNat,by omega⟩
  have ha : i = pos a := by dsimp only [pos,a]; omega
  rw [ha,hb,hpos,hpos]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr
    (show a ≤ b by change (i-1).toNat ≤ (j-1).toNat; omega)) (fun k _ _ => NNReal.coe_nonneg (t k))

theorem kernelTimes_mono (v : ℤ → ℝ) (hv : Monotone v) (t : Fin m → NNReal)
    (hT : (∑ j, (t j : ℝ)) ≤ 9) : Monotone (kernelTimes v t) := by
  have hmono : Monotone (kernelCutTimes t) := fun i j h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr h) (fun _ _ _ => NNReal.coe_nonneg _)
  have hnon (i : Fin m) : 0 ≤ kernelCutTimes t i := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hle (i : Fin m) : kernelCutTimes t i ≤ 9 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => NNReal.coe_nonneg _)).trans hT
  apply monotone_int_of_le_succ
  intro i
  change extendT v (kernelCutTimes t) i ≤ extendT v (kernelCutTimes t) (i+1)
  by_cases hi : i+1 ≤ 0
  · simp only [extendT,ite_eq_left hi,ite_eq_left (show i ≤ 0 by omega)]
    exact sub_le_sub_right (hv (by omega)) _
  by_cases hj : i+1 ≤ m
  · let a : Fin m := ⟨i.toNat,by omega⟩
    have ha : i+1 = pos a := by dsimp only [pos,a]; omega
    simp only [extendT,ite_eq_right hi,ite_eq_left hj]
    rw [ha,time_pos]
    by_cases hz : i = 0
    · simpa only [hz,ite_eq_left (show (0:ℤ) ≤ 0 by omega),sub_self] using hnon a
    let b : Fin m := ⟨(i-1).toNat,by omega⟩
    have hb : i = pos b := by dsimp only [pos,b]; omega
    rw [ite_eq_right (by omega : ¬ i ≤ 0),ite_eq_left (by omega : i ≤ (m:ℤ)),hb,time_pos]
    exact hmono (show b ≤ a by change (i-1).toNat ≤ i.toNat; omega)
  simp only [extendT,ite_eq_right hi,ite_eq_right hj]
  by_cases hz : i ≤ 0
  · rw [show i = 0 by omega]; norm_num
  rw [ite_eq_right hz]
  by_cases hm : i ≤ m
  · let a : Fin m := ⟨(i-1).toNat,by omega⟩
    have ha : i = pos a := by dsimp only [pos,a]; omega
    rw [ite_eq_left hm,ha,time_pos]
    have hpos : (0:ℝ) ≤ pos a := by unfold pos; positivity
    push_cast
    linarith [hle a]
  · rw [ite_eq_right hm]
    push_cast
    linarith

theorem continuous_kernelTimes (v : ℤ → ℝ) (i : ℤ) :
    Continuous fun t : Fin m → NNReal => kernelTimes v t i := by
  unfold kernelTimes extendT time
  split_ifs
  · exact continuous_const
  · exact continuous_finsetSum _ fun j _ => NNReal.continuous_coe.comp (continuous_apply j)
  all_goals exact continuous_const

private theorem continuous_kernelTimes_comp (v : ℤ → ℝ) {f : (ℤ → ℝ) → ℝ} (hf : CD ∞ f) :
    Continuous fun t : Fin m → NNReal => f (kernelTimes v t) := by
  classical
  let J := Finset.Icc (1:ℤ) m
  let base := kernelTimes v (0 : Fin m → NNReal)
  let w (t : Fin m → NNReal) (i : J) := kernelTimes v t i
  have hw : Continuous w := continuous_pi fun i => continuous_kernelTimes v i
  have he (t : Fin m → NNReal) : Function.updateFinset base J (w t) = kernelTimes v t := by
    funext i
    by_cases hi : i ∈ J
    · simp only [Function.updateFinset,hi,dite_true,w]
    · simp only [Function.updateFinset,hi,dite_false,base]
      have hh : i ≤ 0 ∨ (m:ℤ) < i := by
        by_contra! h
        exact hi (Finset.mem_Icc.mpr ⟨by omega,h.2⟩)
      rcases hh with h|h
      · simp only [kernelTimes,extendT,ite_eq_left h]
      · simp only [kernelTimes,extendT,ite_eq_right (not_le_of_gt h),
          ite_eq_right (show ¬ i ≤ 0 by omega)]
  have h := (hf J base).continuous.comp hw
  simpa only [Function.comp_def,he] using h

inductive ResidualKind
  | even | odd

def residualWordForm (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) : Gr ℝ :=
  match k with
  | .even => R C (kernelLabels x u) (kernelTimes v t) m 0
  | .odd => S C (kernelLabels x u) (kernelTimes v t) m 0

theorem atMost_residualWordForm (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) :
    AtMost (m+3) (residualWordForm k C x v u t) := by
  intro I hI
  cases k with
  | even => exact (degree_R C (tame_kernelLabels x u) _ m 0).gt I (by omega)
  | odd => exact (degree_S C (tame_kernelLabels x u) _ m 0).gt I hI

theorem residualWordForm_zero_of_length (k : ResidualKind) (C : Conn G) (x : History G)
    (v : ℤ → ℝ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (hout : (∑ j, (t j:ℝ)) < 2 ∨ (match k with | .even => 6 | .odd => 9) < ∑ j, (t j:ℝ)) :
    residualWordForm k C x v u t = 0 := by
  cases k with
  | even =>
    apply R_off_of_locally_ordered C (kernelLabels x u) (fun _ _ h₁ h₂ h₃ =>
      kernelTimes_orderedOn v t h₁ h₂ (by simpa using h₃))
    rwa [kernelTimes_length]
  | odd =>
    apply S_off_of_locally_ordered C (kernelLabels x u) (fun _ _ h₁ h₂ h₃ =>
      kernelTimes_orderedOn v t h₁ h₂ (by simpa using h₃))
    rwa [kernelTimes_length]

def residualWordCoefficient (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) : ℝ :=
  let b := kernelLabels x u
  let v' := kernelTimes v t
  Real.exp (C.logZ b 0 m v') * entry (residualWordForm k C x v u t) m I J

theorem residualWordCoefficient_congr {X : Type*} [MulAction G X] {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o) (k : ResidualKind) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) {u u' : Fin (m+1) → HaarLabel G} (t : Fin m → NNReal)
    (h : ∀ i, kernelLabels x u i • o = kernelLabels x u' i • o) :
    residualWordCoefficient k C x v I J u t = residualWordCoefficient k C x v I J u' t := by
  unfold residualWordCoefficient residualWordForm
  dsimp only
  rw [hC.logZ (tame_kernelLabels x u) (tame_kernelLabels x u') h _ _ _]
  cases k with
  | even => rw [hC.R (tame_kernelLabels x u) (tame_kernelLabels x u') h]
  | odd => rw [hC.S (tame_kernelLabels x u) (tame_kernelLabels x u') h]

theorem continuous_residualWordCoefficient_time (k : ResidualKind) (C : Conn G)
    (x : History G) (v : ℤ → ℝ) (I J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) :
    Continuous (residualWordCoefficient k C x v I J u) := by
  unfold residualWordCoefficient residualWordForm
  dsimp only
  refine (Real.continuous_exp.comp (continuous_kernelTimes_comp v
    (C.cd_logZ (tame_kernelLabels x u) 0 m))).mul ?_
  cases k with
  | even => exact continuous_kernelTimes_comp v (cd_entry (cd_R C (tame_kernelLabels x u) m 0) m I J)
  | odd => exact continuous_kernelTimes_comp v (cd_entry (cd_S C (tame_kernelLabels x u) m 0) m I J)

private theorem continuous_kernelTimes_initial_comp {V : Type*} [TopologicalSpace V]
    (v : ℤ → ℝ) (U : Finset ℤ) (initial : V → U.erase 0 → ℝ) (duration : V → Fin m → NNReal)
    (hi : Continuous initial) (hd : Continuous duration) {f : (ℤ → ℝ) → ℝ} (hf : CD ∞ f) :
    Continuous (fun z => f (kernelTimes (Function.updateFinset v (U.erase 0) (initial z)) (duration z))) := by
  classical
  let S := U.erase 0 ∪ Finset.Icc (1:ℤ) m
  let base := kernelTimes v (0 : Fin m → NNReal)
  let v' := fun z => Function.updateFinset v (U.erase 0) (initial z)
  let w := fun z (i : S) => kernelTimes (v' z) (duration z) i
  have hzero (z : V) : v' z 0 = v 0 := by simp [v',Function.updateFinset]
  have hc (j : ℤ) : Continuous fun z => v' z j := by
    by_cases hj : j ∈ U.erase 0
    · simpa only [v',Function.updateFinset,hj,dite_true,Function.comp_def] using
        (continuous_apply (⟨j,hj⟩ : ↑(U.erase 0))).comp hi
    · simpa only [v',Function.updateFinset,hj,dite_false] using (continuous_const : Continuous (fun _ : V => v j))
  have hw : Continuous w := by
    apply continuous_pi
    intro i
    unfold w kernelTimes extendT time
    split_ifs
    · exact (hc i).sub (hc 0)
    · refine continuous_finsetSum _ fun j _ => ?_
      exact NNReal.continuous_coe.comp ((continuous_apply j).comp hd)
    all_goals exact continuous_const
  have he (z : V) : Function.updateFinset base S (w z) = kernelTimes (v' z) (duration z) := by
    funext i
    by_cases h : i ∈ S
    · simp only [Function.updateFinset,h,dite_true,w]
    · have ho : i ∉ U.erase 0 := fun hi => h (Finset.mem_union_left _ hi)
      have hT : i ≤ 0 ∨ (m:ℤ) < i := by
        by_contra! hh
        exact h (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,hh.2⟩))
      simp only [Function.updateFinset,h,dite_false]
      rcases hT with hi | hi
      · simp only [base,kernelTimes,extendT,ite_eq_left hi,hzero,v',Function.updateFinset,ho,dite_false]
      · simp only [base,kernelTimes,extendT,ite_eq_right (by omega : ¬i ≤ 0),ite_eq_right (not_le.mpr hi)]
  have h := (hf S base).continuous.comp hw
  simpa only [Function.comp_def,he] using h

theorem continuous_residualWordCoefficient_initial {V : Type*} [TopologicalSpace V]
    (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ) (I J U : Finset ℤ)
    (u : Fin (m+1) → HaarLabel G) (initial : V → U.erase 0 → ℝ) (duration : V → Fin m → NNReal)
    (hi : Continuous initial) (hd : Continuous duration) :
    Continuous (fun z => residualWordCoefficient k C x
      (Function.updateFinset v (U.erase 0) (initial z)) I J u (duration z)) := by
  unfold residualWordCoefficient residualWordForm
  dsimp only
  let h := @continuous_kernelTimes_initial_comp m V _ v U initial duration hi hd
  refine (Real.continuous_exp.comp (h (C.cd_logZ (tame_kernelLabels x u) 0 m))).mul ?_
  cases k with
  | even => exact h (cd_entry (cd_R C (tame_kernelLabels x u) m 0) m I J)
  | odd => exact h (cd_entry (cd_S C (tame_kernelLabels x u) m 0) m I J)

section Joint

variable {X : Type*} [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X] [TopologicalSpace X]
  [ContinuousSMul G X] [DiscreteTopology X]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_kernelLabels (x : History G) (i : ℤ) :
    Continuous fun u : Fin (m+1) → HaarLabel G => kernelLabels x u i := by
  let g (u : Fin (m+1) → HaarLabel G) (j : Fin (m+1)) : G :=
    (Fin.cons (α := fun _ => G) (HaarLabel.groupValue (u 0)) (fun a => HaarLabel.groupValue (u a.succ))) j
  have hg (j : Fin (m+1)) : Continuous fun u => g u j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact HaarLabel.continuous_groupValue.comp (continuous_apply 0)
    · exact HaarLabel.continuous_groupValue.comp (continuous_apply j.succ)
  have hw (n : ℕ) : Continuous fun u => walk (g u) n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp only [walk_zero]; exact continuous_const
      | succ k =>
        by_cases hk : k < m+1
        · let j : Fin (m+1) := ⟨k,hk⟩
          have he (u : Fin (m+1) → HaarLabel G) : walk (g u) (k+1) = walk (g u) k*g u j :=
            walk_step (g u) j
          simp only [he]
          exact (ih k (by omega)).mul (hg j)
        · have hlt : m+1 < k+1 := by omega
          have he (u : Fin (m+1) → HaarLabel G) : walk (g u) (k+1) = walk (g u) (m+1) :=
            (walk_end _ hlt.le).trans (walk_end _ le_rfl).symm
          simp only [he]
          exact ih _ hlt
  unfold kernelLabels extendB
  split_ifs
  · exact continuous_const
  · exact hw _

private def kernelLabelKey (x : History G) (o : X) (u : Fin (m+1) → HaarLabel G) : Fin (m+1) → X :=
  fun j => kernelLabels x u ((j.val:ℤ)+1) • o

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [ContinuousSMul G X] [DiscreteTopology X] in
private theorem kernelLabelKey_eq (x : History G) (o : X) {u u' : Fin (m+1) → HaarLabel G}
    (h : kernelLabelKey x o u = kernelLabelKey x o u') (i : ℤ) :
    kernelLabels x u i • o = kernelLabels x u' i • o := by
  by_cases hi : i ≤ 0
  · simp only [kernelLabels,extendB,ite_eq_left hi]
  by_cases hm : i ≤ m+1
  · let j : Fin (m+1) := ⟨(i-1).toNat,by omega⟩
    have hj : (j.val:ℤ)+1 = i := by dsimp only [j]; omega
    simpa only [kernelLabelKey,hj] using congrFun h j
  · let j : Fin (m+1) := ⟨m,by omega⟩
    have hj := congrFun h j
    have he (u : Fin (m+1) → HaarLabel G) : kernelLabels x u i = kernelLabels x u ((m:ℤ)+1) := by
      simp only [kernelLabels,extendB,ite_eq_right hi,ite_eq_right (show ¬ (m:ℤ)+1 ≤ 0 by omega)]
      rw [walk_end _ (by omega : m+1 ≤ i.toNat),walk_end _ (by omega : m+1 ≤ ((m:ℤ)+1).toNat)]
    rw [he u,he u']
    exact hj

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_residualWordCoefficient (k : ResidualKind) {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o) (x : History G) (v : ℤ → ℝ) (I J : Finset ℤ) :
    Continuous (fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) =>
      residualWordCoefficient k C x v I J z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hkey : Continuous (fun u : Fin (m+1) → HaarLabel G => kernelLabelKey x o u) :=
    continuous_pi fun j => (continuous_kernelLabels x ((j.val:ℤ)+1)).smul continuous_const
  have hnear : ∀ᶠ w in 𝓝 z, kernelLabelKey x o w.1 = kernelLabelKey x o z.1 := by
    have hopen : IsOpen ({kernelLabelKey x o z.1} : Set (Fin (m+1) → X)) := isOpen_discrete _
    exact (hkey.comp continuous_fst).continuousAt (hopen.mem_nhds (mem_singleton _))
  have hc : Continuous (fun w : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) =>
      residualWordCoefficient k C x v I J z.1 w.2) :=
    (continuous_residualWordCoefficient_time k C x v I J z.1).comp continuous_snd
  exact hc.continuousAt.congr (hnear.mono fun w hw =>
    (residualWordCoefficient_congr hC k x v I J w.2 (kernelLabelKey_eq x o hw)).symm)

end Joint

end Bost.LocallyCompact.HaarWords
