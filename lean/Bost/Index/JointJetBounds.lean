module

public import Bost.Index.ConnJetBounds

@[expose] public section

noncomputable section
open Set Function MeasureTheory Metric
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Cn Bost.LocallyCompact

abbrev JointField := Var.Field

structure JointSmooth (f : JointField) : Prop where
  run : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E → ℤ → ℝ) (s : E → ℝ), (∀ i, ContDiff ℝ ∞ fun x => v x i) → ContDiff ℝ ∞ s →
      ContDiff ℝ ∞ fun x => f (v x) (s x)

namespace JointSmooth

variable {f g : JointField}

theorem const (c : ℝ) : JointSmooth (fun _ _ => c) := ⟨fun _ _ _ _ => contDiff_const⟩

theorem add (hf : JointSmooth f) (hg : JointSmooth g) : JointSmooth (fun v s => f v s+g v s) :=
  ⟨fun v s hv hs => (hf.run v s hv hs).add (hg.run v s hv hs)⟩

theorem neg (hf : JointSmooth f) : JointSmooth (fun v s => -f v s) := ⟨fun v s hv hs => (hf.run v s hv hs).neg⟩

theorem mul (hf : JointSmooth f) (hg : JointSmooth g) : JointSmooth (fun v s => f v s*g v s) :=
  ⟨fun v s hv hs => (hf.run v s hv hs).mul (hg.run v s hv hs)⟩

theorem along (hf : JointSmooth f) (a : Var.Axis) (v : Var.Path) (s : ℝ) :
    ContDiff ℝ ∞ (fun t => f (Var.V a v t) (Var.U a s t)) :=
  hf.run _ _ (Var.V_smooth a v) (Var.U_smooth a s)

theorem D (hf : JointSmooth f) (a : Var.Axis) : JointSmooth (Var.D a f) := by
  constructor
  intro E _ _ _ v s hv hs
  let F := fun z : E × ℝ => f (Var.V a (v z.1) z.2) (Var.U a (s z.1) z.2)
  have hF : ContDiff ℝ ∞ F := by
    apply hf.run
    · intro i
      cases a with
      | none => exact (hv i).comp contDiff_fst
      | some j =>
        by_cases h : i = j
        · subst j; simpa only [Var.V,Function.update_self] using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : E × ℝ → ℝ))
        · simpa only [Var.V,Function.update_of_ne h,Function.comp_def] using (hv i).comp contDiff_fst
    · cases a with
      | none => exact contDiff_snd
      | some j => exact hs.comp contDiff_fst
  have hbase : ContDiff ℝ ∞ fun x => Var.base a (v x) (s x) := by cases a with | none => exact hs | some j => exact hv j
  have h : ContDiff ℝ ∞ (fun x => fderiv ℝ F (x,Var.base a (v x) (s x)) ((0,1):E×ℝ)) :=
    ((hF.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk hbase)).clm_apply (contDiff_const (c := (0,1)))
  have he : (fun x => Var.D a f (v x) (s x)) = fun x => fderiv ℝ F (x,Var.base a (v x) (s x)) ((0,1):E×ℝ) := by
    funext x
    have hder := (((hF.differentiable (by simp)) (x,Var.base a (v x) (s x))).hasFDerivAt).comp_hasDerivAt
      (Var.base a (v x) (s x)) ((hasDerivAt_const _ x).prodMk (hasDerivAt_id _))
    exact hder.deriv
  rw [he]
  exact h

theorem jet (hf : JointSmooth f) (l : List Var.Axis) : JointSmooth (Var.jet l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.D i

end JointSmooth

theorem jointJet_add (l : List Var.Axis) {f g : JointField} (hf : JointSmooth f) (hg : JointSmooth g) :
    Var.jet l (fun v s => f v s+g v s) = fun v s => Var.jet l f v s+Var.jet l g v s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Var.jet,ih,Var.D]
    funext v s
    exact deriv_add ((hf.jet l).along a v s |>.differentiable (by simp) _)
      ((hg.jet l).along a v s |>.differentiable (by simp) _)

theorem jointJet_neg (l : List Var.Axis) (f : JointField) :
    Var.jet l (fun v s => -f v s) = fun v s => -Var.jet l f v s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Var.jet,ih]
    funext v s
    change deriv (-(fun t => Var.jet l f (Var.V a v t) (Var.U a s t))) (Var.base a v s) = _
    rw [deriv.neg]
    rfl

theorem jointJet_sub (l : List Var.Axis) {f g : JointField} (hf : JointSmooth f) (hg : JointSmooth g) :
    Var.jet l (fun v s => f v s-g v s) = fun v s => Var.jet l f v s-Var.jet l g v s := by
  simp only [sub_eq_add_neg]
  rw [jointJet_add l hf hg.neg,jointJet_neg]

theorem jointJet_mul_const (l : List Var.Axis) (c : ℝ) {f : JointField} (hf : JointSmooth f) :
    Var.jet l (fun v s => c*f v s) = fun v s => c*Var.jet l f v s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Var.jet,ih,Var.D]
    funext v s
    exact deriv_const_mul c ((hf.jet l).along a v s |>.differentiable (by simp) _)

def mixedBilTerms : List Var.Axis → BilAxes → List BilAxes
  | [], p => [p]
  | i::l, p => (mixedBilTerms l p).flatMap fun q => [(i::q.1,q.2),(q.1,i::q.2)]

theorem mixedBilTerms_count (l : List Var.Axis) (p : BilAxes) :
    (mixedBilTerms l p).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hlen (L : List BilAxes) : (L.flatMap fun q => [(i::q.1,q.2),(q.1,i::q.2)]).length = L.length*2 := by
      induction L with
      | nil => rfl
      | cons q L ih => simp [ih]; omega
    simp only [mixedBilTerms,List.length_cons,hlen,ih,pow_succ]

theorem mixedBilTerms_order (l : List Var.Axis) (p q : BilAxes) (hq : q ∈ mixedBilTerms l p) :
    q.1.length+q.2.length = p.1.length+p.2.length+l.length := by
  induction l generalizing q with
  | nil => simp [mixedBilTerms] at hq; subst q; simp
  | cons i l ih =>
    simp only [mixedBilTerms,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,or_false] at hq
    obtain ⟨q,hq,rfl|rfl⟩ := hq
    all_goals have h := ih q hq
    all_goals simp only [List.length_cons]
    all_goals omega

variable {G : Type*} [Group G]

theorem bil_weight_jointSmooth (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (k : ℝ×ℝ → ℝ) (hk : Integrable k) (hkm : Measurable k) (hzero : ∀ z ∉ box, k z = 0)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) {b : ℤ → G} (hb : Tame b) (p : BilAxes) :
    JointSmooth (fun v s => ∫ z, k z * Var.bil F K E b p.1 p.2 v s z) := by
  constructor
  intro T _ _ _ v s hv hs
  refine contDiff_timeWeight_integral (g := fun z : T × (ℝ×ℝ) => Var.bil F K E b p.1 p.2 (v z.1) (s z.1) z.2)
    box_compact hk hkm hzero ?_
  exact Var.bil_smooth F K hb hE p.1 p.2 (fun i => (hv i).comp contDiff_fst) (hs.comp contDiff_fst) contDiff_snd

theorem bil_weight_jointD (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (k : ℝ×ℝ → ℝ) (hk : Integrable k) (hzero : ∀ z ∉ box, k z = 0)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) {b : ℤ → G} (hb : Tame b) (p : BilAxes)
    (v : ℤ → ℝ) (s : ℝ) (i : Var.Axis) :
    Var.D i (fun v s => ∫ z, k z * Var.bil F K E b p.1 p.2 v s z) v s =
      (∫ z, k z * Var.bil F K E b (i::p.1) p.2 v s z) +
      (∫ z, k z * Var.bil F K E b p.1 (i::p.2) v s z) := by
  let f (a c : List Var.Axis) (t : ℝ × (ℝ×ℝ)) := Var.bil F K E b a c (Var.V i v t.1) (Var.U i s t.1) t.2
  have hc (a c : List Var.Axis) : Continuous (f a c) :=
    (Var.bil_smooth F K hb hE a c (fun j => (Var.V_smooth i v j).comp contDiff_fst)
      ((Var.U_smooth i s).comp contDiff_fst) contDiff_snd).continuous
  have hder (t : ℝ) (z : ℝ×ℝ) : HasDerivAt (fun t => f p.1 p.2 (t,z))
      (f (i::p.1) p.2 (t,z) + f p.1 (i::p.2) (t,z)) t :=
    Var.bil_shift F K hb hE p.1 p.2 i v s t z
  have h := (hasDerivAt_timeWeight_integral box_compact hk hzero (hc p.1 p.2)
    ((hc (i::p.1) p.2).add (hc p.1 (i::p.2))) hder (Var.base i v s)).deriv
  have hi (a c : List Var.Axis) : Integrable (fun z => k z * Var.bil F K E b a c v s z) :=
    integrable_timeWeight_mul box_compact hk hzero (Var.bil_smooth F K hb hE a c
      (w := fun _ : ℝ×ℝ => v) (fun _ => contDiff_const) (s := fun _ => s) contDiff_const contDiff_id).continuous
  unfold Var.D
  have he : (∫ z, k z*(Var.bil F K E b (i::p.1) p.2 v s z+Var.bil F K E b p.1 (i::p.2) v s z)) =
      (∫ z, k z*Var.bil F K E b (i::p.1) p.2 v s z)+(∫ z, k z*Var.bil F K E b p.1 (i::p.2) v s z) := by
    simp_rw [mul_add]
    exact integral_add (hi _ _) (hi _ _)
  rw [← he]
  simpa only [f,Pi.add_apply,Var.V_base,Var.U_base] using h

theorem jointJet_bil_weight (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (k : ℝ×ℝ → ℝ) (hk : Integrable k) (hkm : Measurable k) (hzero : ∀ z ∉ box, k z = 0)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) {b : ℤ → G} (hb : Tame b) (p : BilAxes)
    (l : List Var.Axis) (v : ℤ → ℝ) (s : ℝ) :
    Var.jet l (fun v s => ∫ z, k z * Var.bil F K E b p.1 p.2 v s z) v s =
      ((mixedBilTerms l p).map fun q => ∫ z, k z * Var.bil F K E b q.1 q.2 v s z).sum := by
  let f (q : BilAxes) (v : ℤ → ℝ) (s : ℝ) := ∫ z, k z * Var.bil F K E b q.1 q.2 v s z
  have hcd (q : BilAxes) : JointSmooth (f q) := bil_weight_jointSmooth F K k hk hkm hzero hE hb q
  have hsumcd (L : List BilAxes) : JointSmooth (fun v s => (L.map fun q => f q v s).sum) := by
    induction L with
    | nil => exact JointSmooth.const _
    | cons q L ih => exact (hcd q).add ih
  have hsum (L : List BilAxes) (i : Var.Axis) (v : ℤ → ℝ) (s : ℝ) :
      Var.D i (fun v s => (L.map fun q => f q v s).sum) v s =
        (L.map fun q => Var.D i (f q) v s).sum := by
    induction L with
    | nil => simp [Var.D]
    | cons q L ih =>
      simp only [List.map_cons,List.sum_cons]
      have h := deriv_add ((hcd q).along i v s |>.differentiable (by simp) (Var.base i v s))
        ((hsumcd L).along i v s |>.differentiable (by simp) (Var.base i v s))
      change Var.D i (fun w t => f q w t + (L.map fun a => f a w t).sum) v s = _
      rw [show Var.D i (fun w t => f q w t + (L.map fun a => f a w t).sum) v s = _ from h]
      change Var.D i (f q) v s + Var.D i (fun v s => (L.map fun a => f a v s).sum) v s = _
      rw [ih]
  induction l generalizing v s with
  | nil => simp [Var.jet,mixedBilTerms]
  | cons i l ih =>
    simp only [Var.jet,mixedBilTerms]
    rw [show Var.jet l (f p) = _ from funext fun v => funext (ih v)]
    rw [hsum]
    have he (q : BilAxes) : Var.D i (f q) v s =
        f (i::q.1,q.2) v s + f (q.1,i::q.2) v s := bil_weight_jointD F K k hk hzero hE hb q v s i
    simp_rw [he]
    let L := mixedBilTerms l p
    change (L.map fun q => f (i::q.1,q.2) v s + f (q.1,i::q.2) v s).sum =
      ((L.flatMap fun q => [(i::q.1,q.2),(q.1,i::q.2)]).map fun q => f q v s).sum
    induction L with
    | nil => rfl
    | cons q L ih => simp [List.flatMap_cons,ih,add_assoc]

theorem bil_weight_jointJet_bound (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hK : ∀ i j, |K i j| ≤ 1) (k : ℝ×ℝ → ℝ) (hk : Integrable k) (hkm : Measurable k)
    (hzero : ∀ z ∉ box, k z = 0) {E₀ : ℝ → ℝ} {δ t B : ℝ}
    (hδ : 0 < δ) (hE₀ : Dist E₀ t) (hB : 0 ≤ B) {n : ℕ} (hF : Var.Control n B F.Y)
    {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) (s : ℝ)
    (p : BilAxes) (l : List Var.Axis) (hn : p.1.length+p.2.length+l.length ≤ n) :
    |Var.jet l (fun v s => ∫ z, k z * Var.bil F K (cv δ E₀) b p.1 p.2 v s z) v s| ≤
      (2:ℝ)^l.length*((Var.jetCN n*B)^2*(max 1 δ⁻¹)^n*(∫ z, |k z|)) := by
  let E := cv δ E₀
  have hs := cv_smooth hδ hE₀.locInt
  let M := (Var.jetCN n*B)^2*(max 1 δ⁻¹)^n
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨S,hS⟩ := Var.J_labels F (E := E) hb
  have hbd (q : BilAxes) (hq : q.1.length+q.2.length ≤ n) (z : ℝ×ℝ) :
      |Var.bil F K E b q.1 q.2 v s z| ≤ M := by
    have hi (l : List Var.Axis) (u : ℝ) (hl : l.length ≤ n) :
        (∑ i ∈ S, |Var.J F E b l v u i|) ≤ Var.jetCN n*(δ⁻¹)^l.length*B :=
      Var.vector_bound_general hδ hb hv hE₀ hB (fun o S => F.smooth S o) F.finite_supp hF u l hl S
    refine (pair_abs_fin hK (hS q.1 v _) (hS q.2 v _)).trans ?_
    refine (mul_le_mul (hi q.1 _ (by omega)) (hi q.2 _ (by omega)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (by have := Var.jetCN_one n; positivity)).trans ?_
    calc _ = (Var.jetCN n*B)^2*(δ⁻¹)^(q.1.length+q.2.length) := by rw [pow_add]; ring
      _ ≤ M := by
        refine mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) (le_max_right _ _) _).trans
            (pow_le_pow_right₀ (le_max_left 1 δ⁻¹) hq)) (sq_nonneg _)
  have hi (q : BilAxes) : Integrable (fun z => k z * Var.bil F K E b q.1 q.2 v s z) :=
    integrable_timeWeight_mul box_compact hk hzero (Var.bil_smooth F K hb hs q.1 q.2
      (w := fun _ : ℝ×ℝ => v) (fun _ => contDiff_const) (s := fun _ => s) contDiff_const contDiff_id).continuous
  rw [jointJet_bil_weight F K k hk hkm hzero hs hb p l v s]
  refine (Var.sum_bound _ _ (B := M*(∫ z, |k z|)) ?_).trans ?_
  · intro q hq
    have hqn : q.1.length+q.2.length ≤ n := (mixedBilTerms_order l p q hq).le.trans hn
    change ‖∫ z, k z*Var.bil F K E b q.1 q.2 v s z‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hi q).norm (hk.abs.const_mul _) fun z => ?_
    rw [Real.norm_eq_abs,abs_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbd q hqn z) (abs_nonneg _)
  · rw [mixedBilTerms_count,Nat.cast_pow,Nat.cast_ofNat]

def ConnJointBound (C : Conn G) (q : ℕ) (M : ℝ) : Prop :=
  ∀ (b : ℤ → G) (v : ℤ → ℝ) (s : ℝ) (l : List Var.Axis), Tame b → Monotone v → l.length ≤ q →
    |Var.jet l (fun w t => C.theta w b t) v s| ≤ M ∧
    (∀ i, |Var.jet l (fun w t => C.a w b t i) v s| ≤ M) ∧
    (∀ i j, |Var.jet l (fun w t => C.M w b t i j) v s| ≤ M) ∧
    (∀ i, |Var.jet l (fun w t => C.beta w b t i) v s| ≤ M)

theorem ConnJointBound.mono {C : Conn G} {q : ℕ} {M M' : ℝ} (h : ConnJointBound C q M) (hM : M ≤ M') :
    ConnJointBound C q M' := by
  intro b v s l hb hv hl
  obtain ⟨ht,ha,hm,hβ⟩ := h b v s l hb hv hl
  exact ⟨ht.trans hM,fun i => (ha i).trans hM,fun i j => (hm i j).trans hM,fun i => (hβ i).trans hM⟩

theorem cosetLayer_jointBound (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j) (hK : ∀ i j, |K i j| ≤ 1)
    (k : ℝ×ℝ → ℝ) (hk : Integrable k) (hkm : Measurable k) (hzero : ∀ z ∉ box, k z = 0)
    {E₀ : ℝ → ℝ} {δ t B : ℝ} (hδ : 0 < δ) (hE₀ : Dist E₀ t) (ht : t+δ < 1/8)
    (hB : 0 ≤ B) (q : ℕ) (hF : Var.Control (q+2) B F.Y) :
    let C := cosetLayerConnection F K hKg k hk hkm hzero (cv δ E₀)
      (cv_smooth hδ hE₀.locInt) (hE₀.cv hδ) ht
    ConnJointBound C q (2*(2:ℝ)^q*((Var.jetCN (q+2)*B)^2*(max 1 δ⁻¹)^(q+2)*(∫ z, |k z|))) := by
  intro C b v s l hb hv hl
  let E := cv δ E₀
  let hs := cv_smooth hδ hE₀.locInt
  let M := (2:ℝ)^q*((Var.jetCN (q+2)*B)^2*(max 1 δ⁻¹)^(q+2)*(∫ z, |k z|))
  let f (p : BilAxes) (w : ℤ → ℝ) (t : ℝ) := ∫ z, k z * Var.bil F K E b p.1 p.2 w t z
  have hM : 0 ≤ M := by
    dsimp only [M]
    have hi := integral_nonneg (μ := volume) (fun z => abs_nonneg (k z))
    positivity
  have hcd (p : BilAxes) : JointSmooth (f p) := bil_weight_jointSmooth F K k hk hkm hzero hs hb p
  have hbd (p : BilAxes) (hp : p.1.length+p.2.length ≤ 2) : |Var.jet l (f p) v s| ≤ M := by
    refine (bil_weight_jointJet_bound F K hK k hk hkm hzero hδ hE₀ hB hF hb v hv s p l (by omega)).trans ?_
    dsimp [M]
    have hi := integral_nonneg (μ := volume) (fun z => abs_nonneg (k z))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
  have hint (p : BilAxes) (w : ℤ → ℝ) (t : ℝ) : Integrable (fun z => k z*Var.bil F K E b p.1 p.2 w t z) :=
    integrable_timeWeight_mul box_compact hk hzero (Var.bil_smooth F K hb hs p.1 p.2
      (w := fun _ : ℝ×ℝ => w) (fun _ => contDiff_const) (s := fun _ => t) contDiff_const contDiff_id).continuous
  have hsub (p r : BilAxes) (w : ℤ → ℝ) (t : ℝ) :
      (∫ z, k z*(Var.bil F K E b p.1 p.2 w t z - Var.bil F K E b r.1 r.2 w t z)) = f p w t - f r w t := by
    simp_rw [mul_sub]
    exact integral_sub (hint p w t) (hint r w t)
  have hneg (p : BilAxes) (hp : p.1.length+p.2.length ≤ 2) :
      |Var.jet l (fun w t => -f p w t) v s| ≤ 2*M := by
    rw [jointJet_neg,abs_neg]
    exact (hbd p hp).trans (by linarith)
  have hdif (p r : BilAxes) (hp : p.1.length+p.2.length ≤ 2) (hr : r.1.length+r.2.length ≤ 2) :
      |Var.jet l (fun w t => f p w t - f r w t) v s| ≤ 2*M := by
    rw [jointJet_sub l (hcd p) (hcd r)]
    exact ((abs_sub _ _).trans (add_le_add (hbd p hp) (hbd r hr))).trans_eq (by ring)
  refine ⟨?_,?_,?_,?_⟩
  · have ht' (w : ℤ → ℝ) (t : ℝ) : C.theta w b t = -f ([none],[]) w t := by
      unfold C
      rw [cosetLayerConnection_theta _ _ _ _ _ _ _ _ _ _ _ w hb t]
      rfl
    rw [show (fun w t => C.theta w b t) = _ from funext fun w => funext (ht' w)]
    simpa only [M,mul_assoc] using hneg ([none],[]) (by simp)
  · intro i
    have ha (w : ℤ → ℝ) (t : ℝ) : C.a w b t i = -f ([some i],[]) w t := by
      simp only [C,cosetLayerConnection,hb,ite_true]
      change -(∫ z, k z * layF F K E b t i w z) = _
      have he (z : ℝ×ℝ) : Var.bil F K E b [some i] [] w t z = layF F K E b t i w z := by
        unfold Var.bil
        rw [Var.J_cut F hb hs]
        rfl
      simp only [f,he]
    rw [show (fun w t => C.a w b t i) = _ from funext fun w => funext (ha w)]
    simpa only [M,mul_assoc] using hneg ([some i],[]) (by simp)
  · intro i j
    have hm (w : ℤ → ℝ) (t : ℝ) : C.M w b t i j = f ([some i],[some j]) w t - f ([some j],[some i]) w t := by
      unfold C
      rw [cosetLayerConnection_M_bil _ _ _ _ _ _ _ hs (hE₀.cv hδ) ht w hb t i j]
      exact hsub ([some i],[some j]) ([some j],[some i]) w t
    rw [show (fun w t => C.M w b t i j) = _ from funext fun w => funext (hm w)]
    simpa only [M,mul_assoc] using hdif ([some i],[some j]) ([some j],[some i]) (by simp) (by simp)
  · intro i
    have hβ (w : ℤ → ℝ) (t : ℝ) : C.beta w b t i = f ([none],[some i]) w t - f ([some i],[none]) w t := by
      unfold C
      rw [cosetLayerConnection_beta_bil _ _ _ _ _ _ _ hs (hE₀.cv hδ) ht w hb t i]
      exact hsub ([none],[some i]) ([some i],[none]) w t
    rw [show (fun w t => C.beta w b t i) = _ from funext fun w => funext (hβ w)]
    simpa only [M,mul_assoc] using hdif ([none],[some i]) ([some i],[none]) (by simp) (by simp)

theorem cdfSampledLayer_jointBound (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j) (hK : ∀ i j, |K i j| ≤ 1)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) (j : ℕ) (ht : (∑ k ∈ Finset.range (j+1), δ k) < 1/8)
    {B : ℝ} (hB : 0 ≤ B) (q : ℕ) (hF : Var.Control (q+2) B F.Y) :
    let C := sampledLayerConnection F K hKg hd ds hds hsize (cdf δ j) (cdf_smooth hδ j) (cdf_dist' hδ j) ht
    ConnJointBound C q (2*(2:ℝ)^q*((Var.jetCN (q+2)*B)^2*(max 1 (δ j)⁻¹)^(q+2)*
      (∫ z, |sampledTimeWeight d (timeCentreChain (-1/2) ds) z|))) := by
  dsimp only
  let σ := timeCentreChain (-1/2) ds
  let : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) ds hds
  have hσ := ae_timeCentreChain_mem_Icc (-1/2) ds hds
  let k := sampledTimeWeight d σ
  have hk := (sampledTimeWeight_integrable hd σ hσ).1
  have hm := measurable_sampledTimeWeight hd σ
  have hz (z : ℝ×ℝ) (h : z ∉ box) : k z = 0 := by
    by_contra h'
    obtain ⟨ht,hu⟩ := sampledTimeWeight_support hd σ hσ h'
    exact h ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  unfold sampledLayerConnection
  cases j with
  | zero =>
    have ht' : (0:ℝ)+δ 0 < 1/8 := by simpa using ht
    exact cosetLayer_jointBound F K hKg hK k hk hm hz (hδ 0) heav_dist ht' hB q hF
  | succ j =>
    have ht' : (∑ k ∈ Finset.range (j+1), δ k)+δ (j+1) < 1/8 := by
      rw [Finset.sum_range_succ] at ht
      exact ht
    exact cosetLayer_jointBound F K hKg hK k hk hm hz (hδ (j+1)) (cdf_dist' hδ j) ht' hB q hF

theorem conn_a_jointSmooth (C : Conn G) {b : ℤ → G} (hb : Tame b) (j : ℤ) :
    JointSmooth (fun v s => C.a v b s j) := by
  constructor
  intro E _ _ _ v s hv hs
  let T := hb.toFinset
  have he : (fun x => C.a (v x) b (s x) j) = fun x => C.a (updateFinset 0 T (fun i => v x i)) b (s x) j := by
    funext x
    exact C.irrel _ _ _ _ _ fun i hi => by simp [updateFinset,hb.mem_toFinset.mpr hi,T]
  rw [he]
  have hcoords : ContDiff ℝ ∞ (fun x : E => fun i : T => v x i) := contDiff_pi.mpr fun i => hv i
  exact (C.smooth b hb T 0 j).comp (hcoords.prodMk hs)

theorem jointJet_sum {I : Type*} (S : Finset I) (l : List Var.Axis) (f : I → JointField)
    (hf : ∀ i ∈ S, JointSmooth (f i)) :
    Var.jet l (fun v s => ∑ i ∈ S, f i v s) = fun v s => ∑ i ∈ S, Var.jet l (f i) v s := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Var.jet,ih,Var.D]
    funext v s
    exact (HasDerivAt.fun_sum fun j hj => (((hf j hj).jet l).along i v s |>.differentiable (by simp) _).hasDerivAt).deriv

theorem conn_theta_jointSmooth (C : Conn G) {b : ℤ → G} (hb : Tame b) : JointSmooth (fun v s => C.theta v b s) := by
  constructor
  intro E _ _ _ v s hv hs
  simp_rw [C.theta_eq hb]
  exact (ContDiff.sum fun j _ => (conn_a_jointSmooth C hb j).run v s hv hs).neg

theorem conn_M_jointSmooth (C : Conn G) {b : ℤ → G} (hb : Tame b) (i j : ℤ) : JointSmooth (fun v s => C.M v b s i j) := by
  change JointSmooth (fun v s => Var.D (some i) (fun w t => C.a w b t j) v s-
    Var.D (some j) (fun w t => C.a w b t i) v s)
  exact ((conn_a_jointSmooth C hb j).D (some i)).add (((conn_a_jointSmooth C hb i).D (some j)).neg)

theorem conn_beta_jointSmooth (C : Conn G) {b : ℤ → G} (hb : Tame b) (i : ℤ) : JointSmooth (fun v s => C.beta v b s i) := by
  constructor
  intro E _ _ _ v s hv hs
  simp_rw [Scalar.beta_fin _ hb]
  exact (ContDiff.sum fun j _ => (conn_M_jointSmooth C hb j i).run v s hv hs).neg

theorem jointJet_weighted_bound {I : Type*} [Fintype I] (f : I → JointField) (w U : I → ℝ)
    (hf : ∀ i, JointSmooth (f i)) (l : List Var.Axis) (v : ℤ → ℝ) (s : ℝ)
    (h : ∀ i, |Var.jet l (f i) v s| ≤ U i) :
    |Var.jet l (fun v s => ∑ i, w i*f i v s) v s| ≤ ∑ i, |w i| *U i := by
  rw [jointJet_sum Finset.univ l _ (fun i _ => (JointSmooth.const (w i)).mul (hf i))]
  simp_rw [jointJet_mul_const l _ (hf _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem weighted_jointBound {I : Type*} [Fintype I] (C : I → Conn G) (w U : I → ℝ) (q : ℕ)
    (h : ∀ i, ConnJointBound (C i) q (U i)) :
    ConnJointBound (Conn.weighted C w) q (∑ i, |w i| *U i) := by
  intro b v s l hb hv hl
  refine ⟨?_,?_,?_,?_⟩
  · simp_rw [Conn.theta_weighted C w hb]
    exact jointJet_weighted_bound _ w U (fun i => conn_theta_jointSmooth (C i) hb) l v s (fun i => (h i b v s l hb hv hl).1)
  · intro j
    change |Var.jet l (fun v s => ∑ i, w i*(C i).a v b s j) v s| ≤ _
    exact jointJet_weighted_bound _ w U (fun i => conn_a_jointSmooth (C i) hb j) l v s (fun i => (h i b v s l hb hv hl).2.1 j)
  · intro j k
    simp_rw [Conn.curvature_weighted C w hb]
    exact jointJet_weighted_bound _ w U (fun i => conn_M_jointSmooth (C i) hb j k) l v s (fun i => (h i b v s l hb hv hl).2.2.1 j k)
  · intro j
    simp_rw [Conn.beta_weighted C w hb]
    exact jointJet_weighted_bound _ w U (fun i => conn_beta_jointSmooth (C i) hb j) l v s (fun i => (h i b v s l hb hv hl).2.2.2 j)

variable {X : Type*} [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] {C₀ : ℝ}

theorem pairingConnection_jointBound (hX : GrowthBound X C₀) {r : ℝ} (hr : 1 ≤ r)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε' : ∀ j, ε j ≤ 1)
    (o : X) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j)
    {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ} (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8)
    (j : Fin l) (q : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
      ConnJointBound (pairingConnection (G := G) hX hr ε hε o δ hδ hρ htotal j) q M := by
  let Λ := pairingRate C₀ r (ε j)
  have hΛ : 1 ≤ Λ := by
    dsimp [Λ,pairingRate,pairingSharpness]
    apply (le_div_iff₀ (hε j)).mpr
    have hh : 1 ≤ (|C₀|+1) * r := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg C₀]) hr
    nlinarith [hε' j]
  let F := ((pairingField (G := G) hX hr (hε j))).pullback o
  obtain ⟨B,d,hB,hcontrol⟩ := exists_intermediateField_control (q+2)
  let N := ⌊Real.exp (|C₀| *(4*r))⌋₊
  let A := B*((1+Λ)*(1+(N:ℝ)))^(q+2)*(1+Λ)^d
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hF : Var.Control (q+2) A F.Y := by
    exact hcontrol (G := G) (zero_lt_one.trans_le hr) hΛ (hX.ball_finite (by linarith))
      (hX.ball_finite (by linarith)) (hX.ball_finite (by linarith)) o
      (fun x => pairingRate_ncard hX hr x)
  let U := 2*(2:ℝ)^q*((Var.jetCN (q+2)*A)^2*(max 1 (δ j)⁻¹)^(q+2)*
      (∫ z, |sampledTimeWeight (δ (j.val+1)) (timeCentreChain (-1/2) (futureScales δ ρ l (j.val+1))) z|))
  have hU : 0 ≤ U := by
    dsimp only [U]
    have hi := integral_nonneg (μ := volume) (fun z => abs_nonneg (sampledTimeWeight (δ (j.val+1))
      (timeCentreChain (-1/2) (futureScales δ ρ l (j.val+1))) z))
    positivity
  refine ⟨U,hU,?_⟩
  have H := cdfSampledLayer_jointBound F (cosetSpatialPair r) (cosetSpatialPair_smul r) (cosetSpatialPair_abs_le r)
    (hδ (j.val+1)) (futureScales δ ρ l (j.val+1)) (futureScales_pos δ ρ l (j.val+1) hδ hρ)
    (futureScales_window j.isLt hδ htotal) δ hδ j (cdf_window j.isLt.le hδ hρ htotal) hA q hF
  unfold pairingConnection cosetIntermediateConnection
  exact H

theorem terminalConnection_jointBound (hX : GrowthBound X C₀) {r : ℝ} (hr : 1 ≤ r)
    (o : X) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j)
    {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ} (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8)
    (q : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound (cosetTerminalConnection (G := G)
      (zero_lt_one.trans_le hr) (hX.ball_finite (R := 2*r) (by linarith)) o δ hδ hρ htotal) q M := by
  let h₂ : ∀ x : X, (ball x (2*r)).Finite := hX.ball_finite (by linarith)
  let F := (CosetSpatialField.terminalField (G := G) (zero_lt_one.trans_le hr) h₂).pullback o
  obtain ⟨B,hB,hcontrol⟩ := exists_terminalField_control (q+2)
  let N := ⌊Real.exp (|C₀| *(4*r))⌋₊
  let A := B*(1+(N:ℝ))^(q+2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hF : Var.Control (q+2) A F.Y := hcontrol (G := G) (zero_lt_one.trans_le hr) h₂
      (hX.ball_finite (by linarith)) o (fun x => pairingRate_ncard hX hr x)
  let U := 2*(2:ℝ)^q*((Var.jetCN (q+2)*A)^2*(max 1 (δ l)⁻¹)^(q+2)*
      (∫ z, |sampledTimeWeight ρ (timeCentreChain (-1/2) []) z|))
  have hU : 0 ≤ U := by
    dsimp only [U]
    have hi := integral_nonneg (μ := volume) (fun z => abs_nonneg (sampledTimeWeight ρ (timeCentreChain (-1/2) []) z))
    positivity
  refine ⟨U,hU,?_⟩
  have hK (i j : X) : |terminalPair i j| ≤ 1 := by unfold terminalPair; split <;> norm_num
  have hsize : ([] : List ℝ).sum+ρ ≤ 1/4 := by
    have := Finset.sum_nonneg (s := Finset.range (l+1)) fun i _ => (hδ i).le
    simp only [List.sum_nil,zero_add]
    linarith
  have H := cdfSampledLayer_jointBound F terminalPair terminalPair_smul hK hρ [] (by simp) hsize
    δ hδ l (cdf_window le_rfl hδ hρ htotal) hA q hF
  unfold cosetTerminalConnection
  exact H

theorem transportForm_jointBound (hX : GrowthBound X C₀) (o : X)
    {L n ρ εstar : ℝ} (hL : 1 ≤ L) (hn : 0 < n) (l : ℕ) (hl : dyadicTimeScale L n l ≤ 1/32)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hεstar : 0 < εstar) (hεstar' : εstar ≤ 1/1000)
    (τ ν : ℝ) (q : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
      ConnJointBound (transportForm (G := G) hX o hL hn l hl hρ hρ' hεstar τ ν) q M := by
  let δ := dyadicTimeScale L n
  have hδ := dyadicTimeScale_pos (zero_lt_one.trans_le hL) hn
  have htotal := dyadicTimeScale_total (zero_lt_one.trans_le hL) hn l hl hρ'
  let ε := fun j : ℕ => εstar/((j:ℝ)+2)^2
  have hε : ∀ j, 0 < ε j := fun j => div_pos hεstar (by positivity)
  have hε' (j : ℕ) : ε j ≤ 1 := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [show (0:ℝ) ≤ j by positivity]
  have hr : 1 ≤ L^2 := one_le_pow₀ hL
  have h₂ : ∀ z : X, (ball z (2*L^2)).Finite := hX.ball_finite (by linarith)
  let Cj := pairingConnection (G := G) hX hr ε hε o δ hδ hρ htotal
  let Cf := cosetTerminalConnection (G := G) (zero_lt_one.trans_le hr) h₂ o δ hδ hρ htotal
  choose U hU hC using fun j : Fin l => pairingConnection_jointBound (G := G) hX hr ε hε hε' o δ hδ hρ htotal j q
  obtain ⟨V,hV,hCf⟩ := terminalConnection_jointBound (G := G) hX hr o δ hδ hρ htotal q
  let C : Option (Fin l) → Conn G := fun j => j.elim Cf Cj
  let w : Option (Fin l) → ℝ := fun j => τ*(j.elim (n^(1+ν)) (fun _ => n))
  let U' : Option (Fin l) → ℝ := fun j => j.elim V U
  have hU' (j : Option (Fin l)) : 0 ≤ U' j := by cases j with | none => exact hV | some j => exact hU j
  have hC' (j : Option (Fin l)) : ConnJointBound (C j) q (U' j) := by
    cases j with | none => exact hCf | some j => exact hC j
  refine ⟨∑ j, |w j| *U' j,Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hU' j)),?_⟩
  exact weighted_jointBound C w U' q hC'

end Bost.Index
