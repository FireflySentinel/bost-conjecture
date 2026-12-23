module

public import Bost.Index.JointJetBounds
public import Bost.Index.TestJetAlgebra

@[expose] public section

noncomputable section
open Set Function MeasureTheory Filter Metric
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Cn Bost.LocallyCompact

def affineTime (l r : ℤ) (a : ℝ) (v : ℤ → ℝ) := v l+(v r-v l)*a

def affineSlope (l r i : ℤ) (a : ℝ) : ℝ :=
  (if l = i then 1 else 0)+((if r = i then 1 else 0)-(if l = i then 1 else 0))*a

theorem affineSlope_abs_le (l r i : ℤ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : |affineSlope l r i a| ≤ 1 := by
  unfold affineSlope
  by_cases h : l = i <;> by_cases hk : r = i <;> simp [h,hk,abs_of_nonneg ha.1,ha.2] ; rw [abs_le] ; constructor <;> linarith [ha.1,ha.2]

theorem pd_affineTime (l r i : ℤ) (a : ℝ) (v : ℤ → ℝ) :
    Gr.pd i (affineTime l r a) v = affineSlope l r i a := by
  unfold affineTime affineSlope
  rw [pd_add (CD.coord _) (((CD.coord _).sub (CD.coord _)).mul (CD.const _)),
    pd_mul ((CD.coord _).sub (CD.coord _)) (CD.const _),pd_const,mul_zero,add_zero,
    pd_sub (CD.coord _) (CD.coord _),pd_coord,pd_coord]

theorem affineTime_cd (l r : ℤ) (a : ℝ) : CD ∞ (affineTime l r a) :=
  (CD.coord _).add (((CD.coord _).sub (CD.coord _)).mul (CD.const _))

theorem joint_pd_affineTime {f : JointField} (hf : JointSmooth f)
    (l r i : ℤ) (a : ℝ) (v : ℤ → ℝ) :
    Gr.pd i (fun w => f w (affineTime l r a w)) v =
      Var.D (some i) f v (affineTime l r a v)+affineSlope l r i a * Var.D none f v (affineTime l r a v) := by
  let s := affineTime l r a v
  let c := affineSlope l r i a
  let F := fun z : ℝ×ℝ => f (update v i z.1) z.2
  have hF : ContDiff ℝ ∞ F := hf.run _ _ (fun j => (Var.V_smooth (some i) v j).comp contDiff_fst) contDiff_snd
  have htime : HasDerivAt (fun x => affineTime l r a (update v i x)) c (v i) := by
    have h := ((affineTime_cd l r a).of_le (by simp)).hasDerivAt le_rfl i v
    rw [pd_affineTime] at h
    exact h
  have hcurve := (hasDerivAt_id (v i)).prodMk htime
  have hd := ((hF.differentiable (by simp)) (v i,s)).hasFDerivAt
  have hd' : HasFDerivAt F (fderiv ℝ F (v i,s)) (id (v i),affineTime l r a (update v i (v i))) := by
    simpa only [id_eq,update_eq_self,s] using hd
  have hcomp := (hd'.comp_hasDerivAt (v i) hcurve).deriv
  have hfirst : fderiv ℝ F (v i,s) (1,0) = Var.D (some i) f v s := by
    have h := (hd.comp_hasDerivAt (v i) ((hasDerivAt_id (v i)).prodMk (hasDerivAt_const _ s))).deriv
    exact h.symm
  have hsecond : fderiv ℝ F (v i,s) (0,1) = Var.D none f v s := by
    have h := (hd.comp_hasDerivAt s ((hasDerivAt_const _ (v i)).prodMk (hasDerivAt_id s))).deriv
    simpa only [Function.comp_def,F,update_eq_self,Var.D,Var.V,Var.U,Var.base] using h.symm
  have hvec : ((1,c):ℝ×ℝ) = (1,0)+c • (0,1) := by ext <;> simp
  change deriv (fun x => f (update v i x) (affineTime l r a (update v i x))) (v i) = _
  change deriv (fun x => F (x,affineTime l r a (update v i x))) (v i) = _
  rw [show deriv (fun x => F (x,affineTime l r a (update v i x))) (v i) = fderiv ℝ F (v i,s) (1,c) from hcomp,
    hvec,map_add,map_smul,hfirst,hsecond,smul_eq_mul]

theorem jointJet_append (l₁ l₂ : List Var.Axis) (f : JointField) :
    Var.jet (l₁++l₂) f = Var.jet l₁ (Var.jet l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,Var.jet,ih]

theorem joint_clockJet (l : List ℤ) (f : JointField) (s : ℝ) :
    clockJet l (fun v => f v s) = fun v => Var.jet (l.map some) f v s := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [clockJet,List.map_cons,Var.jet,ih]; rfl

theorem joint_affineTime_cd {f : JointField} (hf : JointSmooth f) (l r : ℤ) (a : ℝ) :
    CD ∞ (fun w => f w (affineTime l r a w)) := by
  intro T v
  exact hf.run _ _ (contDiff_updateFinset_apply T v) (affineTime_cd l r a T v)

theorem clockJet_affine_bound (L : List ℤ) {f : JointField} (hf : JointSmooth f) (l r : ℤ)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (v : ℤ → ℝ) {M : ℝ} (_ : 0 ≤ M)
    (hb : ∀ m : List Var.Axis, m.length ≤ L.length → |Var.jet m f v (affineTime l r a v)| ≤ M) :
    |clockJet L (fun w => f w (affineTime l r a w)) v| ≤ (2:ℝ)^L.length*M := by
  induction L using List.reverseRecOn generalizing f with
  | nil => simpa only [clockJet,Var.jet,List.length_nil,pow_zero,one_mul] using hb [] (by simp)
  | append_singleton L i ih =>
    rw [clockJet_append]
    change |clockJet L (Gr.pd i (fun w => f w (affineTime l r a w))) v| ≤ _
    rw [show Gr.pd i (fun w => f w (affineTime l r a w)) = _ from funext (joint_pd_affineTime hf l r i a)]
    let F := fun w => Var.D (some i) f w (affineTime l r a w)
    let G := fun w => Var.D none f w (affineTime l r a w)
    let c := affineSlope l r i a
    change |clockJet L (fun w => F w+c*G w) v| ≤ _
    have hF : CD ∞ F := joint_affineTime_cd (hf.D (some i)) l r a
    have hG : CD ∞ G := joint_affineTime_cd (hf.D none) l r a
    rw [clockJet_add L hF ((CD.const _).mul hG),clockJet_mul_const L c hG]
    have hb' (t : Var.Axis) (m : List Var.Axis) (hm : m.length ≤ L.length) :
        |Var.jet m (Var.D t f) v (affineTime l r a v)| ≤ M := by
      change |Var.jet m (Var.jet [t] f) v (affineTime l r a v)| ≤ M
      rw [← jointJet_append]
      exact hb (m++[t]) (by simpa using hm)
    have h₁ := ih (hf.D (some i)) (hb' (some i))
    have h₂ := ih (hf.D none) (hb' none)
    have h₂' : |c*clockJet L G v| ≤ (2:ℝ)^L.length*M := by
      rw [abs_mul]
      exact (mul_le_mul (affineSlope_abs_le l r i ha) h₂ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂').trans_eq ?_)
    simp only [List.length_append,List.length_singleton,pow_succ]
    ring

theorem jointIntegral_pd {f : JointField} (hf : JointSmooth f) (v : ℤ → ℝ) (i : ℤ) :
    Gr.pd i (fun w => ∫ t in Icc (0:ℝ) 1, f w t) v =
      ∫ t in Icc (0:ℝ) 1, Var.D (some i) f v t := by
  let S := Icc (0:ℝ) 1
  let μ := volume.restrict S
  let g (z : ℝ×ℝ) := f (update v i z.1) z.2
  let d (z : ℝ×ℝ) := Var.D (some i) f (update v i z.1) z.2
  have hg : Continuous g := (hf.run _ _ (fun j => (Var.V_smooth (some i) v j).comp contDiff_fst) contDiff_snd).continuous
  have hd : Continuous d := ((hf.D (some i)).run _ _ (fun j => (Var.V_smooth (some i) v j).comp contDiff_fst) contDiff_snd).continuous
  have hder (z : ℝ) (t : ℝ) : HasDerivAt (fun u => g (u,t)) (d (z,t)) z := by
    have h := (hf.run (update v i) (fun _ : ℝ => t) (Var.V_smooth (some i) v) contDiff_const).differentiable (by simp) z
    refine h.hasDerivAt.congr_deriv ?_
    simp only [d,Var.D,Var.V,Var.U,Var.base,update_self,update_idem]
  have hgi (z : ℝ) : Integrable (fun t => g (z,t)) μ :=
    (hg.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hdi (z : ℝ) : Integrable (fun t => d (z,t)) μ :=
    (hd.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (v i) 1).prod isCompact_Icc).exists_bound_of_continuousOn hd.continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun z t => g (z,t)) (F' := fun z t => d (z,t)) (bound := fun _ => M)
    (closedBall_mem_nhds (v i) (by norm_num : 0 < (1:ℝ)))
    (Eventually.of_forall fun z => (hgi z).aestronglyMeasurable) (hgi (v i)) (hdi (v i)).aestronglyMeasurable
    ?_ (integrable_const M) (Eventually.of_forall fun t z _ => hder z t)).2.deriv
  · simpa only [g,d,update_eq_self,Gr.pd,S,μ] using h
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht z hz
    exact hM (z,t) ⟨hz,ht⟩

theorem jointIntegral_clockJet {f : JointField} (hf : JointSmooth f) (l : List ℤ) (v : ℤ → ℝ) :
    clockJet l (fun w => ∫ t in Icc (0:ℝ) 1, f w t) v =
      ∫ t in Icc (0:ℝ) 1, Var.jet (l.map some) f v t := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,List.map_cons,Var.jet]
    rw [show clockJet l (fun w => ∫ t in Icc (0:ℝ) 1, f w t) = _ from funext ih]
    exact jointIntegral_pd (hf.jet (l.map some)) v i

theorem affineAverage_jointSmooth {f : JointField} (hf : JointSmooth f) (l r : ℤ) :
    JointSmooth (fun v t => f v (affineTime l r t v)) := by
  constructor
  intro E _ _ _ v t hv ht
  exact hf.run v _ hv ((hv l).add (((hv r).sub (hv l)).mul ht))

theorem affineAverage_cd {f : JointField} (hf : JointSmooth f) (l r : ℤ) :
    CD ∞ (fun v => ∫ t in Icc (0:ℝ) 1, f v (affineTime l r t v)) := by
  intro T v
  exact OAI.ScalarConductivity.contDiff_compact_integral (μ := volume)
    ((affineAverage_jointSmooth hf l r).run (fun x : (T → ℝ) × ℝ => updateFinset v T x.1) Prod.snd
      (fun j => (contDiff_updateFinset_apply T v j).comp contDiff_fst) contDiff_snd) isCompact_Icc

theorem affineAverage_clockJet_bound {f : JointField} (hf : JointSmooth f) (l r : ℤ)
    (v : ℤ → ℝ) (L : List ℤ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t (m : List Var.Axis), t ∈ Icc (0:ℝ) 1 → m.length ≤ L.length → |Var.jet m f v (affineTime l r t v)| ≤ M) :
    |clockJet L (fun v => ∫ t in Icc (0:ℝ) 1, f v (affineTime l r t v)) v| ≤ (2:ℝ)^L.length*M := by
  rw [jointIntegral_clockJet (affineAverage_jointSmooth hf l r) L v]
  change ‖∫ t in Icc (0:ℝ) 1, Var.jet (L.map some) (fun v t => f v (affineTime l r t v)) v t‖ ≤ _
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (0:ℝ) 1))
    (C := (2:ℝ)^L.length*M) (f := fun t => Var.jet (L.map some) (fun v t => f v (affineTime l r t v)) v t) ?_
  · simpa [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc] using h
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    have he := congrFun (joint_clockJet L (fun v t => f v (affineTime l r t v)) t) v
    rw [← he]
    exact clockJet_affine_bound L hf l r ht v hM (fun m hm => hb t m ht hm)

end Bost.Index
