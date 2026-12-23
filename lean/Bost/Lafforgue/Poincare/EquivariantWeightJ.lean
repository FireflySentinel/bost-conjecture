module

public import Bost.Lafforgue.Poincare.EquivariantWeightRadial

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem weightRatio_memLp {s α A ρ : ℝ} {p : ℝ≥0∞} (g : Q) (hα : |α| ≤ A) (hg : ‖g • (0 : V)‖ ≤ ρ)
    {f : V → Lam V} (hf : MemLp (fun z => wt s z • f z) p C.vol) :
    MemLp (fun z => wt s z • (C.weightRatio α g z • f z)) p C.vol := by
  have hm : AEStronglyMeasurable (fun z => C.weightRatio α g z • f z) C.vol :=
    (C.continuous_weightRatio α g).aestronglyMeasurable.smul (C.p336_aesm_of_memLp_wt hf)
  refine hf.of_le_mul (c := Real.exp (A*(ρ+1))) ((sch_continuous_wt s).aestronglyMeasurable.smul hm) (.of_forall fun z => ?_)
  rw [smul_comm, norm_smul]
  exact mul_le_mul_of_nonneg_right (C.weightRatio_bound A ρ α g z hα hg) (norm_nonneg _)

theorem ENNReal_scale_small_aux (M : ℝ≥0∞) (hM : M ≠ ∞) (ε : ℝ) (hε : 0 ≤ ε) :
    M * ENNReal.ofReal (ε/(1+M.toReal)) ≤ ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

theorem Jraw_weightRatio_commutator_far (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.region z.1 z.2) (A ρ ε : ℝ) (hε : 0 < ε) : ∃ N : ℝ,
    ∀ z ∈ K, ∀ (α : ℝ) (g : Q), |α| ≤ A → ‖g • (0 : V)‖ ≤ ρ → ∀ f : V → Lam V,
      Measurable f → MemLp (fun y => wt z.1 y • f y) z.2 C.vol → (∀ x, ‖x‖ ≤ N → f x = 0) →
      eLpNorm (fun y => wt z.1 y • ((C.Jraw (0,fun x => C.weightRatio α g x • f x)).2 y -
        C.weightRatio α g y • (C.Jraw (0,f)).2 y)) z.2 C.vol ≤
        ENNReal.ofReal ε * eLpNorm (fun y => wt z.1 y • f y) z.2 C.vol := by
  obtain ⟨S,hS⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨N₁,hN₁⟩ := C.Kraw_weightRatio_commutator_far S A ρ (ε/3) (by positivity)
  obtain ⟨M,hM,hIb⟩ := C.Iraw_bound K hK hKr
  let δ₁ := (ε/3)/(1+M.toReal)
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  obtain ⟨N₂,hN₂⟩ := C.Eraw_weightRatio_commutator_far S A ρ δ₁ hδ₁
  obtain ⟨cE,rE,hcE,hrE,hEb⟩ := C.Eraw_bound
  let ME := ENNReal.ofReal (cE*Real.exp (S*rE))
  let δ₂ := (ε/3)/(1+ME.toReal)
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; positivity
  obtain ⟨N₃,hN₃⟩ := C.Iraw_weightRatio_commutator_far K hK hKr A ρ δ₂ hδ₂
  obtain ⟨r,hr⟩ := C.Eraw_propagation
  let N := |N₁|+|N₂|+|N₃|+|r|+1
  refine ⟨N,fun z hz α g hα hg f hfm hf hfN => ?_⟩
  have hpr := hKr z hz
  have hp1 := hpr.1.le
  have hpt := hpr.2.1
  have hs : |z.1| ≤ S := by simpa only [Real.norm_eq_abs] using hS z hz
  let m := C.weightRatio α g
  let mf := fun x => m x • f x
  let E := C.Eraw f
  let Em := C.Eraw mf
  let Y := fun x => Em x - m x • E x
  let F := eLpNorm (fun y => wt z.1 y • f y) z.2 C.vol
  have hm : Continuous m := C.continuous_weightRatio α g
  have hmf := C.weightRatio_memLp g hα hg hf
  have hE : Continuous E := C.continuous_Eraw (C.locallyIntegrable_of_memLp_wt hp1 hpt hf)
  have hEm : Continuous Em := C.continuous_Eraw (C.locallyIntegrable_of_memLp_wt hp1 hpt hmf)
  have hY : Continuous Y := hEm.sub (hm.smul hE)
  have hE0 (x : V) (hx : ‖x‖ ≤ |N₃|+1) : E x = 0 := by
    apply hr f x
    intro y hy
    apply hfN y
    have h := C.dist_triangle 0 x y
    rw [C.dist_zero_left,C.dist_zero_left] at h
    dsimp [N]
    linarith [abs_nonneg N₁,abs_nonneg N₂,le_abs_self r]
  have hEm0 (x : V) (hx : ‖x‖ ≤ 1) : Em x = 0 := by
    apply hr mf x
    intro y hy
    have h := C.dist_triangle 0 x y
    rw [C.dist_zero_left,C.dist_zero_left] at h
    have h' : ‖y‖ ≤ N := by dsimp [N]; linarith [abs_nonneg N₁,abs_nonneg N₂,abs_nonneg N₃,le_abs_self r]
    change m y • f y = 0
    rw [hfN y h',smul_zero]
  have hY0 (x : V) (hx : ‖x‖ ≤ 1) : ‖Y x‖ₑ ≤ 0 := by
    change ‖Em x - m x • E x‖ₑ ≤ 0
    rw [hEm0 x hx, hE0 x (by linarith [abs_nonneg N₃]), smul_zero,sub_zero]
    exact (show ‖(0 : Lam V)‖ₑ = 0 from enorm_zero).le
  have hKc := hN₁ z.1 α z.2 g hs hα hg hpr f hfm hf (fun x hx => hfN x (by dsimp [N]; linarith [le_abs_self N₁,abs_nonneg N₂,abs_nonneg N₃,abs_nonneg r]))
  have hYc : eLpNorm (fun x => wt z.1 x • Y x) z.2 C.vol ≤ ENNReal.ofReal δ₁ * F :=
    hN₂ z.1 α z.2 g hs hα hg hpr f hfm hf (fun x hx => hfN x (by dsimp [N]; linarith [abs_nonneg N₁,le_abs_self N₂,abs_nonneg N₃,abs_nonneg r]))
  have hEbound : eLpNorm (fun x => wt z.1 x • E x) z.2 C.vol ≤ ME*F := by
    refine (hEb z.1 z.2 f hp1 hpt hfm.aestronglyMeasurable).2.trans ?_
    apply mul_le_mul_left _ _
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs hrE)) hcE
  have hIY : eLpNorm (fun x => wt z.1 x • C.Iraw Y x) z.2 C.vol ≤ ENNReal.ofReal (ε/3) * F := by
    calc _ ≤ M * (0 + eLpNorm (fun x => wt z.1 x • Y x) z.2 C.vol) := hIb z hz Y 0 hY hY0
      _ ≤ M * (ENNReal.ofReal δ₁ * F) := by rw [zero_add]; exact mul_le_mul_right hYc _
      _ = (M*ENNReal.ofReal δ₁)*F := by ring
      _ ≤ _ := mul_le_mul_left (ENNReal_scale_small_aux M hM (ε/3) (by positivity)) _
  have hIE : eLpNorm (fun x => wt z.1 x • (C.Iraw (fun y => m y • E y) x - m x • C.Iraw E x)) z.2 C.vol ≤ ENNReal.ofReal (ε/3) * F := by
    refine (hN₃ z hz α g hα hg E hE (fun x hx => hE0 x (by linarith [le_abs_self N₃]))).trans ?_
    calc _ ≤ ENNReal.ofReal δ₂ * (ME*F) := mul_le_mul_right hEbound _
      _ = (ME*ENNReal.ofReal δ₂)*F := by ring
      _ ≤ _ := mul_le_mul_left (ENNReal_scale_small_aux ME ENNReal.ofReal_ne_top (ε/3) (by positivity)) _
  have hEq : C.Iraw Em = C.Iraw Y + C.Iraw (fun y => m y • E y) := by
    have hmE : Continuous (fun y : V => m y • E y) := hm.smul hE
    rw [← C.Iraw_add hY hmE]
    congr 1
    funext x
    change Em x = Em x - m x • E x + m x • E x
    abel
  let Kc := fun y => wt z.1 y • (C.Kraw mf y - m y • C.Kraw f y)
  let Ic := fun y => wt z.1 y • C.Iraw Y y
  let Ec := fun y => wt z.1 y • (C.Iraw (fun x => m x • E x) y - m y • C.Iraw E y)
  have he : (fun y => wt z.1 y • ((C.Jraw (0,mf)).2 y - m y • (C.Jraw (0,f)).2 y)) = Kc + Ic + Ec := by
    rw [C.Jraw_eq,C.Jraw_eq]
    change (fun y => wt z.1 y • ((C.Kraw mf y + C.Iraw Em y) - m y • (C.Kraw f y + C.Iraw E y))) = _
    rw [hEq]
    funext y
    simp only [Kc,Ic,Ec,Pi.add_apply,smul_add,smul_sub]
    abel
  change eLpNorm (fun y => wt z.1 y • ((C.Jraw (0,mf)).2 y - m y • (C.Jraw (0,f)).2 y)) z.2 C.vol ≤ ENNReal.ofReal ε * F
  rw [he]
  calc _ ≤ eLpNorm Kc z.2 C.vol + eLpNorm Ic z.2 C.vol + eLpNorm Ec z.2 C.vol :=
        (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_add_le hp1) le_rfl)
    _ ≤ ENNReal.ofReal (ε/3)*F + ENNReal.ofReal (ε/3)*F + ENNReal.ofReal (ε/3)*F := add_le_add (add_le_add hKc hIY) hIE
    _ = _ := by rw [← add_mul,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring

end Chart

end Bost.Lafforgue
