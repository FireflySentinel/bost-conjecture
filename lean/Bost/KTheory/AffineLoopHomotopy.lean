module

public import Bost.KTheory.LaurentAffineHomotopy

@[expose] public noncomputable section
open Filter Topology
open scoped Classical unitInterval

namespace Bost.KTheory.Toeplitz


abbrev circleScalar (t : LoopCircle) : ℂ := fourier 1 t

theorem continuous_circleScalar : Continuous circleScalar := (fourier (1:ℤ)).continuous

theorem circleScalar_zero : circleScalar 0=1 := fourier_eval_zero 1

theorem circleScalar_norm (t : LoopCircle) : ‖circleScalar t‖=1 := by
  rw [circleScalar,fourier_apply,Circle.norm_coe]

theorem circleScalar_ne_zero (t : LoopCircle) : circleScalar t≠0 := by
  intro h
  have := circleScalar_norm t
  rw [h,norm_zero] at this
  norm_num at this

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem eval_affineLaurent (U V : A) (t : LoopCircle) :
    evalLaurent (affineLaurent U V) t=U+circleScalar t • V := by
  rw [affineLaurent,evalLaurent_add,evalLaurent_single,evalLaurent_single]
  change mode 0 U t+mode 1 V t=_
  rw [mode_apply,mode_apply,fourier_zero,one_smul]

omit [NormedAlgebra ℂ A] in
theorem radius_affineLaurent (U V : A) : radius (affineLaurent U V) 1 := by
  intro k hk
  change Ell1.single (1 : Multiplicative ℤ) U (Multiplicative.ofAdd k)+
    Ell1.single (Multiplicative.ofAdd (1:ℤ)) V (Multiplicative.ofAdd k)=0
  have h₀ : Multiplicative.ofAdd k≠1 := by
    intro e
    have he : k=0 := e
    rcases hk with hh|hh <;> omega
  have h₁ : Multiplicative.ofAdd k≠Multiplicative.ofAdd (1:ℤ) := by
    intro e
    have he := Multiplicative.ofAdd.injective e
    rcases hk with hh|hh <;> omega
  rw [Ell1.single_apply_of_ne h₀,Ell1.single_apply_of_ne h₁,add_zero]

omit [NormedAlgebra ℂ A] in
theorem continuous_inverse_of_isUnit {Z : Type*} [TopologicalSpace Z] {f : Z → A}
    (hf : Continuous f) (hu : ∀ z, IsUnit (f z)) : Continuous fun z => Ring.inverse (f z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨u,he⟩ := hu z
  have hi : ContinuousAt Ring.inverse (f z) := he ▸ NormedRing.inverse_continuousAt u
  exact ContinuousAt.comp' (f:=f) hi hf.continuousAt

omit [NormedAlgebra ℂ A] in
def unitsFamily {Z : Type*} (f : Z → A) (h : ∀ z, IsUnit (f z)) : Z → Aˣ := fun z => (h z).unit

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem unitsFamily_val {Z : Type*} (f : Z → A) (h : ∀ z, IsUnit (f z)) (z : Z) :
    (unitsFamily f h z).val=f z := (h z).unit_spec

omit [NormedAlgebra ℂ A] in
theorem continuous_unitsFamily {Z : Type*} [TopologicalSpace Z] {f : Z → A}
    (hf : Continuous f) (h : ∀ z, IsUnit (f z)) : Continuous (unitsFamily f h) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun z => (unitsFamily f h z).val
  simpa only [unitsFamily_val] using hf

theorem exists_exact_inverse_of_isUnit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a : X → Laurent A} (ha : Continuous a) (r : ℕ) (hra : ∀ x, radius (a x) r)
    (hu : ∀ x t, IsUnit (evalLaurent (a x) t)) :
    ∃ b : X → Laurent A, Continuous b ∧ (∀ x, a x*b x=1) ∧ (∀ x, b x*a x=1) := by
  let f (w : X×LoopCircle) := evalLaurent (a w.1) w.2
  have hf : Continuous f := continuous_eval.comp ((continuous_evalLaurent.comp (ha.comp continuous_fst)).prodMk continuous_snd)
  have hfu (w) : IsUnit (f w) := hu w.1 w.2
  have hginv := continuous_inverse_of_isUnit hf hfu
  let g (x : X) : C(LoopCircle,A) := ⟨fun t => Ring.inverse (f (x,t)),hginv.comp (continuous_const.prodMk continuous_id)⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g hginv
  have hfg (x : X) : evalLaurent (a x)*g x=1 := by
    apply ContinuousMap.ext
    intro t
    exact Ring.mul_inverse_cancel _ (hfu (x,t))
  have hgf (x : X) : g x*evalLaurent (a x)=1 := by
    apply ContinuousMap.ext
    intro t
    exact Ring.inverse_mul_cancel _ (hfu (x,t))
  exact exists_exact_laurent_inverse ha r hra hg hfg hgf

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem affineLoopHomotopy {U V : X → A} (hU : Continuous U) (hV : Continuous V)
    (hUV : ∀ x, U x+V x=1) (hu : ∀ x t, IsUnit (U x+circleScalar t • V x)) :
    ∃ (p : X → A), Continuous p ∧ (∀ x, p x*p x=p x) ∧
      ∃ H : C(I×(X×LoopCircle),Aˣ),
        (∀ x t, (H (0,x,t)).val=U x+circleScalar t•V x) ∧
        (∀ x t, (H (1,x,t)).val=circleScalar t•p x+(1-p x)) ∧
        (∀ s x, H (s,x,0)=1) ∧
        (∀ x y, U x=U y → V x=V y → p x=p y ∧ ∀ s t, H (s,x,t)=H (s,y,t)) := by
  let a (x : X) := affineLaurent (U x) (V x)
  have ha : Continuous a := continuous_affineLaurent.comp (hU.prodMk hV)
  have hAu (x t) : IsUnit (evalLaurent (a x) t) := by simpa only [a,eval_affineLaurent] using hu x t
  obtain ⟨b,hb,hL,hR⟩ := exists_exact_inverse_of_isUnit ha 1 (fun x=>radius_affineLaurent (U x) (V x)) hAu
  let p (x : X) := affineProjection (V x) (b x)
  have hp : Continuous p := hV.mul ((Ell1.continuous_eval (Multiplicative.ofAdd (-1:ℤ))).comp hb)
  have hip (x) : p x*p x=p x := (affineSplit (hUV x) (hL x) (hR x)).idem
  let k (s : I) : ℂ := ((1-(s:ℝ)):ℝ)
  have hk : Continuous k := Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
  have hkn (s : I) : ‖k s‖≤1 := by
    change ‖((1-(s:ℝ):ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr s.property.2)]
    linarith [s.property.1]
  let F (w : I×(X×LoopCircle)) := evalLaurent (affineDeformation (U w.2.1) (V w.2.1) (p w.2.1) (k w.1)) w.2.2
  have hF : Continuous F := continuous_eval.comp ((continuous_evalLaurent.comp
    (continuous_affineDeformation (hU.comp continuous_snd.fst) (hV.comp continuous_snd.fst)
      (hp.comp continuous_snd.fst) (hk.comp continuous_fst))).prodMk continuous_snd.snd)
  have hFu (w) : IsUnit (F w) := eval_affineDeformation_isUnit (hUV w.2.1) (hL w.2.1) (hR w.2.1) (k w.1) (hkn w.1) w.2.2
  let W := unitsFamily F hFu
  have hW : Continuous W := continuous_unitsFamily hF hFu
  let H : C(I×(X×LoopCircle),Aˣ) := ⟨fun w => (W (w.1,w.2.1,0))⁻¹ * W w,
    (hW.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const))).inv.mul hW⟩
  have hWval (w) : (W w).val=F w := unitsFamily_val F hFu w
  have hW0 (x t) : (W (0,x,t)).val=U x+circleScalar t•V x := by
    rw [hWval]
    change evalLaurent (affineDeformation (U x) (V x) (p x) (k 0)) t=_
    rw [show k 0=1 by simp [k],affineDeformation_one,eval_affineLaurent]
  have hW1 (x t) : (W (1,x,t)).val=U x*(1-p x)+circleScalar t•(V x*p x) := by
    rw [hWval]
    change evalLaurent (affineDeformation (U x) (V x) (p x) (k 1)) t=_
    rw [show k 1=0 by simp [k],affineDeformation_zero,eval_affineLaurent]
  refine ⟨p,hp,hip,H,?_,?_,?_,?_⟩
  · intro x t
    have he : W (0,x,0)=1 := by apply Units.ext; rw [hW0,circleScalar_zero,one_smul,hUV]; rfl
    change ((W (0,x,0))⁻¹ * W (0,x,t)).val=_
    rw [he,inv_one,one_mul,hW0]
  · intro x t
    let q := 1-p x
    have hpq : p x*q=0 := by dsimp [q]; rw [mul_sub,mul_one,hip,sub_self]
    have hqp : q*p x=0 := by dsimp [q]; rw [sub_mul,one_mul,hip,sub_self]
    have hqq : q*q=q := by
      change (1-p x)*q=q
      rw [sub_mul,one_mul,hpq,sub_zero]
    have hmul : (W (1,x,0)).val*(circleScalar t•p x+q)=(W (1,x,t)).val := by
      rw [hW1,hW1,circleScalar_zero,one_smul]
      change (U x*q+V x*p x)*(circleScalar t•p x+q)=U x*q+circleScalar t•(V x*p x)
      simp only [mul_add,add_mul,mul_assoc,mul_smul_comm,hqp,hqq,hpq,hip,mul_zero,zero_add,add_zero]
      ac_rfl
    change (W (1,x,0))⁻¹.val*(W (1,x,t)).val=_
    rw [← hmul,← mul_assoc,Units.inv_mul,one_mul]
  · intro s x
    exact inv_mul_cancel (W (s,x,0))
  · intro x y h₁ h₂
    have haeq : a x=a y := by dsimp [a]; rw [h₁,h₂]
    have hbeq : b x=b y := by
      calc
        b x=b x*(a y*b y) := by rw [hL,mul_one]
        _=(b x*a x)*b y := by rw [haeq,mul_assoc]
        _=b y := by rw [hR,one_mul]
    have hpeq : p x=p y := by dsimp [p,affineProjection]; rw [h₂,hbeq]
    refine ⟨hpeq,?_⟩
    intro s t
    have hWeq (t₀ : LoopCircle) : W (s,x,t₀)=W (s,y,t₀) := by
      apply Units.ext
      rw [hWval,hWval]
      change evalLaurent (affineDeformation (U x) (V x) (p x) (k s)) t₀ = _
      rw [h₁,h₂,hpeq]
    change (W (s,x,0))⁻¹*W (s,x,t)=(W (s,y,0))⁻¹*W (s,y,t)
    rw [hWeq 0,hWeq t]

end Bost.KTheory.Toeplitz
