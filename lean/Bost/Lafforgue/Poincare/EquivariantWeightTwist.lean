module

public import Bost.Lafforgue.Poincare.EquivariantWeightJ

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightRatio_mul_neg (α : ℝ) (g : Q) (x : V) :
    C.weightRatio (-α) g x * C.weightRatio α g x = 1 := by
  rw [weightRatio,weightRatio,← Complex.ofReal_mul,← Real.exp_add,
    show -α * C.weightDelta g x + α * C.weightDelta g x = 0 by ring,Real.exp_zero,Complex.ofReal_one]

omit [MeasurableSpace V] [BorelSpace V] in
theorem actRaw_thetaRaw (α : ℝ) (g : Q) (f : V → Lam V) :
    C.actRaw g (thetaRaw α f) = thetaRaw α (fun x => C.weightRatio (-α) g x • C.actRaw g f x) := by
  funext x
  rw [C.pt_actRaw_eq]
  simp only [thetaRaw, pt_trL_smul, weightRatio, weightDelta, C.rhoCenter_eq, C.pt_actRaw_eq, smul_smul]
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring_nf

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaRaw_actRaw_inv (α : ℝ) (g : Q) (f : V → Lam V) :
    thetaRaw (-α) (C.actRaw g⁻¹ f) = C.actRaw g⁻¹ (fun x => C.weightRatio α g x • thetaRaw (-α) f x) := by
  funext x
  simp only [thetaRaw, C.pt_actRaw_eq, inv_inv, weightRatio, weightDelta, C.rhoCenter_eq, smul_smul, pt_trL_smul]
  rw [← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  congr 1
  ring_nf
  rw [inv_mul_cancel, one_smul]

noncomputable def JAraw (α : ℝ) (x : ℂ × (V → Lam V)) : ℂ × (V → Lam V) :=
  ((C.Jraw (x.1,thetaRaw (-α) x.2)).1, thetaRaw α (C.Jraw (x.1,thetaRaw (-α) x.2)).2)

theorem JAraw_conj_difference (α : ℝ) (g : Q) (f : V → Lam V) :
    let v := thetaRaw (-α) f
    let u := fun x => C.weightRatio α g x • v x
    C.actRaw g (C.JAraw α (0,C.actRaw g⁻¹ f)).2 - (C.JAraw α (0,f)).2 =
      thetaRaw α (fun x => C.weightRatio (-α) g x •
        (C.actRaw g (C.Jraw (0,C.actRaw g⁻¹ u)).2 x - (C.Jraw (0,u)).2 x) +
        C.weightRatio (-α) g x • ((C.Jraw (0,u)).2 x - C.weightRatio α g x • (C.Jraw (0,v)).2 x)) := by
  dsimp only [JAraw]
  rw [C.thetaRaw_actRaw_inv, C.actRaw_thetaRaw]
  funext x
  simp only [Pi.sub_apply,thetaRaw,smul_add,smul_sub,smul_smul]
  have h : ((Real.exp (-(α*rhoP x)) : ℝ) : ℂ) * (C.weightRatio (-α) g x * C.weightRatio α g x) =
      ((Real.exp (-(α*rhoP x)) : ℝ) : ℂ) := by rw [C.weightRatio_mul_neg, mul_one]
  simp only [ h]
  abel

theorem thetaRaw_memLp_norm {s α : ℝ} {p : ℝ≥0∞} {f : V → Lam V} (hf : MemLp (fun x => wt s x • f x) p C.vol) :
    eLpNorm (fun x => wt (s-α) x • thetaRaw α f x) p C.vol ≤
      ENNReal.ofReal (Real.exp |α|) * eLpNorm (fun x => wt s x • f x) p C.vol := by
  have hm := (C.th_aesm_thetaRaw α (C.p336_aesm_of_memLp_wt hf))
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((sch_continuous_wt (s-α)).aestronglyMeasurable.smul hm)
    (.of_forall (th_norm_wt_thetaRaw s α f)) p

theorem weightRatio_memLp_norm {s α A ρ : ℝ} {p : ℝ≥0∞} (g : Q) (hα : |α| ≤ A) (hg : ‖g • (0 : V)‖ ≤ ρ)
    {f : V → Lam V} (hf : MemLp (fun z => wt s z • f z) p C.vol) :
    eLpNorm (fun z => wt s z • (C.weightRatio α g z • f z)) p C.vol ≤
      ENNReal.ofReal (Real.exp (A*(ρ+1))) * eLpNorm (fun z => wt s z • f z) p C.vol := by
  have hm := (C.weightRatio_memLp g hα hg hf).aestronglyMeasurable
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (.of_forall fun z => ?_) p
  rw [smul_comm,norm_smul]
  exact mul_le_mul_of_nonneg_right (C.weightRatio_bound A ρ α g z hα hg) (norm_nonneg _)

theorem JAraw_conj_far (K : Set (ℝ × ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.regionA z.1 z.2.1 z.2.2) (ρ ε : ℝ) (hε : 0 < ε) : ∃ N : ℝ,
      ∀ z ∈ K, ∀ g : Q, ‖g • (0 : V)‖ ≤ ρ → ∀ f : V → Lam V,
        Measurable f → MemLp (fun x => wt z.1 x • f x) z.2.2 C.vol →
        (∀ x, ‖x‖ ≤ N → f x = 0) →
        eLpNorm (fun x => wt z.1 x • (C.actRaw g (C.JAraw z.2.1 (0,C.actRaw g⁻¹ f)).2 x -
          (C.JAraw z.2.1 (0,f)).2 x)) z.2.2 C.vol ≤ ENNReal.ofReal ε * eLpNorm (fun x => wt z.1 x • f x) z.2.2 C.vol := by
  let φ : ℝ × ℝ × ℝ≥0∞ → ℝ × ℝ≥0∞ := fun z => (z.1+z.2.1,z.2.2)
  let K' := φ '' K
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  have hK' := hK.image hφ
  have hKr' (z : ℝ × ℝ≥0∞) (hz : z ∈ K') : C.region z.1 z.2 := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact (hKr w hw).2.2
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn continuous_snd.fst.continuousOn
  let E : ℝ≥0∞ := ENNReal.ofReal (Real.exp |A|)
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (|A| * (|ρ|+1)))
  let M := E*B*(B+1)*E
  have hM : M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩)) ENNReal.ofReal_ne_top
  let δ := ε/(1+M.toReal)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N₁,hN₁⟩ := C.Jraw_conj_far K' hK' hKr' ρ δ hδ
  obtain ⟨N₂,hN₂⟩ := C.Jraw_weightRatio_commutator_far K' hK' hKr' |A| ρ δ hδ
  refine ⟨max N₁ N₂,fun z hz g hg f hfm hf hfN => ?_⟩
  let t := z.1
  let α := z.2.1
  let p := z.2.2
  let s := t+α
  have hp1 : 1 < p := (hKr z hz).2.2.1
  have hα : |α| ≤ |A| := (by simpa only [Real.norm_eq_abs] using hA z hz : |α| ≤ A).trans (le_abs_self A)
  have hα' : |-α| ≤ |A| := by rw [abs_neg]; exact hα
  have hg' : ‖g • (0 : V)‖ ≤ |ρ| := hg.trans (le_abs_self ρ)
  have hz' : (s,p) ∈ K' := ⟨z,hz,rfl⟩
  let v := thetaRaw (-α) f
  let u := fun x => C.weightRatio α g x • v x
  let F := eLpNorm (fun x => wt t x • f x) p C.vol
  let Vn := eLpNorm (fun x => wt s x • v x) p C.vol
  let Un := eLpNorm (fun x => wt s x • u x) p C.vol
  have hvn : Vn ≤ E*F := by
    have h := C.thetaRaw_memLp_norm (α := -α) hf
    rw [sub_neg_eq_add,abs_neg] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hα)) _)
  have hv : MemLp (fun x => wt s x • v x) p C.vol := hvn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  have hu := C.weightRatio_memLp g hα hg' hv
  have hun : Un ≤ B*Vn := C.weightRatio_memLp_norm g hα hg' hv
  have hvm : Measurable v := (th_continuous_thetaScalar (-α)).measurable.smul hfm
  have hum : Measurable u := (C.continuous_weightRatio α g).measurable.smul hvm
  have hv0 (x : V) (hx : ‖x‖ ≤ max N₁ N₂) : v x = 0 := by simp only [v,thetaRaw,hfN x hx, smul_zero]
  have hu0 (x : V) (hx : ‖x‖ ≤ max N₁ N₂) : u x = 0 := by simp only [u,hv0 x hx,smul_zero]
  let R₁ := fun x => C.actRaw g (C.Jraw (0,C.actRaw g⁻¹ u)).2 x - (C.Jraw (0,u)).2 x
  let R₂ := fun x => (C.Jraw (0,u)).2 x - C.weightRatio α g x • (C.Jraw (0,v)).2 x
  have hR₁ : eLpNorm (fun x => wt s x • R₁ x) p C.vol ≤ ENNReal.ofReal δ * Un :=
    hN₁ g hg (s,p) hz' u hu (fun x hx => hu0 x (hx.trans (le_max_left _ _)))
  have hR₂ : eLpNorm (fun x => wt s x • R₂ x) p C.vol ≤ ENNReal.ofReal δ * Vn :=
    hN₂ (s,p) hz' α g hα hg v hvm hv (fun x hx => hv0 x (hx.trans (le_max_right _ _)))
  have hR₁m : MemLp (fun x => wt s x • R₁ x) p C.vol := hR₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)
  have hR₂m : MemLp (fun x => wt s x • R₂ x) p C.vol := hR₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv)
  let Y := fun x => C.weightRatio (-α) g x • R₁ x + C.weightRatio (-α) g x • R₂ x
  have hY : MemLp (fun x => wt s x • Y x) p C.vol := by
    have h₁ := C.weightRatio_memLp g hα' hg' hR₁m
    have h₂ := C.weightRatio_memLp g hα' hg' hR₂m
    have he : (fun x => wt s x • Y x) = (fun x => wt s x • (C.weightRatio (-α) g x • R₁ x)) +
        (fun x => wt s x • (C.weightRatio (-α) g x • R₂ x)) := by funext x; simp only [Y,Pi.add_apply,smul_add]
    rw [he]
    exact h₁.add h₂
  have hYn : eLpNorm (fun x => wt s x • Y x) p C.vol ≤ B * (ENNReal.ofReal δ*Un + ENNReal.ofReal δ*Vn) := by
    have he : (fun x => wt s x • Y x) = (fun x => wt s x • (C.weightRatio (-α) g x • R₁ x)) +
        (fun x => wt s x • (C.weightRatio (-α) g x • R₂ x)) := by funext x; simp only [Y,Pi.add_apply,smul_add]
    rw [he]
    calc _ ≤ eLpNorm (fun x => wt s x • (C.weightRatio (-α) g x • R₁ x)) p C.vol +
        eLpNorm (fun x => wt s x • (C.weightRatio (-α) g x • R₂ x)) p C.vol := eLpNorm_add_le hp1.le
      _ ≤ B*eLpNorm (fun x => wt s x • R₁ x) p C.vol + B*eLpNorm (fun x => wt s x • R₂ x) p C.vol :=
        add_le_add (C.weightRatio_memLp_norm g hα' hg' hR₁m) (C.weightRatio_memLp_norm g hα' hg' hR₂m)
      _ ≤ B*(ENNReal.ofReal δ*Un)+B*(ENNReal.ofReal δ*Vn) := by gcongr
      _ = _ := by ring
  have htheta := C.thetaRaw_memLp_norm (α := α) hY
  have hs' : s-α = t := by dsimp [s]; ring
  rw [hs'] at htheta
  have hθ : eLpNorm (fun x => wt t x • thetaRaw α Y x) p C.vol ≤ E * (B*(ENNReal.ofReal δ*Un+ENNReal.ofReal δ*Vn)) :=
    htheta.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hα)) hYn)
  have he : (fun x => wt t x • (C.actRaw g (C.JAraw α (0,C.actRaw g⁻¹ f)).2 x - (C.JAraw α (0,f)).2 x)) =
      (fun x => wt t x • thetaRaw α Y x) := by
    funext x
    exact congrArg (fun a : Lam V => wt t x • a) (congrFun (C.JAraw_conj_difference α g f) x)
  change eLpNorm (fun x => wt t x • (C.actRaw g (C.JAraw α (0,C.actRaw g⁻¹ f)).2 x - (C.JAraw α (0,f)).2 x)) p C.vol ≤ ENNReal.ofReal ε*F
  rw [he]
  calc _ ≤ E * (B*(ENNReal.ofReal δ*Un+ENNReal.ofReal δ*Vn)) := hθ
    _ ≤ E*(B*(ENNReal.ofReal δ*(B*Vn)+ENNReal.ofReal δ*Vn)) := by gcongr
    _ = E*B*(B+1)*ENNReal.ofReal δ*Vn := by ring
    _ ≤ E*B*(B+1)*ENNReal.ofReal δ*(E*F) := mul_le_mul_right hvn _
    _ = M * ENNReal.ofReal δ * F := by dsimp [M]; ring
    _ ≤ _ := mul_le_mul_left (ENNReal_scale_small_aux M hM ε hε.le) _

theorem thetaRaw_congr_ae (α : ℝ) {f g : V → Lam V} (hfg : f =ᵐ[C.vol] g) :
    thetaRaw α f =ᵐ[C.vol] thetaRaw α g := hfg.mono fun x hx => by simp only [thetaRaw,hx]

theorem thetaAmb_ambOf_raw (α : ℝ) {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    C.thetaAmb α (C.ambOf f) = C.ambOf (thetaRaw α f) := by
  unfold thetaAmb
  exact C.pt_ambOf_congr (C.th_aesm_thetaRaw α (C.ambOf f).aestronglyMeasurable)
    (C.thetaRaw_congr_ae α (C.pt_coe_ambOf hf))

theorem JAraw_congr_ae (α : ℝ) (c : ℂ) {f g : V → Lam V} (hfg : f =ᵐ[C.vol] g) :
    (C.JAraw α (c,f)).1 = (C.JAraw α (c,g)).1 ∧ (C.JAraw α (c,f)).2 =ᵐ[C.vol] (C.JAraw α (c,g)).2 := by
  have h := C.Jraw_congr_ae c (C.thetaRaw_congr_ae (-α) hfg)
  exact ⟨h.1, C.thetaRaw_congr_ae α h.2⟩

theorem JAraw_memLp {t α : ℝ} {p : ℝ≥0∞} (hz : C.regionA t α p) (c : ℂ) {f : V → Lam V}
    (hf : MemLp (fun x => wt t x • f x) p C.vol) : MemLp (fun x => wt t x • (C.JAraw α (c,f)).2 x) p C.vol := by
  have hu := C.thetaRaw_memLp_norm (α := -α) hf
  rw [sub_neg_eq_add] at hu
  have huv : MemLp (fun x => wt (t+α) x • thetaRaw (-α) f x) p C.vol := hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  have hJ := C.p336_memLp_Jraw hz.2.2 c huv
  have hθ := C.thetaRaw_memLp_norm (α := α) hJ
  rw [add_sub_cancel_right] at hθ
  exact hθ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ)

theorem JAAmb_ambOf_raw {t α : ℝ} {p : ℝ≥0∞} (hz : C.regionA t α p) (c : ℂ) {f : V → Lam V}
    (hf : MemLp (fun x => wt t x • f x) p C.vol) :
    C.JAAmb α (c,C.ambOf f) = ( (C.JAraw α (c,f)).1, C.ambOf (C.JAraw α (c,f)).2) := by
  let v := thetaRaw (-α) f
  have hfv := C.th_aesm_thetaRaw (-α) (C.p336_aesm_of_memLp_wt hf)
  have hvn := C.thetaRaw_memLp_norm (α := -α) hf
  rw [sub_neg_eq_add] at hvn
  have hv : MemLp (fun x => wt (t+α) x • v x) p C.vol := hvn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  have hJv := C.p336_aesm_Jraw hz.2.2 c hv
  have hvcoe := C.pt_coe_ambOf hfv
  have hJ := C.Jraw_congr_ae c hvcoe
  have hJamb : C.JAmb (c,C.ambOf v) = ((C.Jraw (c,v)).1, C.ambOf (C.Jraw (c,v)).2) := by
    unfold JAmb
    refine Prod.ext ?_ ?_
    · exact hJ.1
    · exact C.pt_ambOf_congr (hJv.congr hJ.2.symm) hJ.2
  unfold JAAmb
  rw [C.thetaAmb_ambOf_raw (-α) (C.p336_aesm_of_memLp_wt hf)]
  change ((C.JAmb (c,C.ambOf v)).1,C.thetaAmb α (C.JAmb (c,C.ambOf v)).2) = _
  rw [hJamb,C.thetaAmb_ambOf_raw α hJv]
  rfl

end Chart

end Bost.Lafforgue
