module

public import Bost.Amenable.HigsonKasparovAction

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped InnerProductSpace Pointwise

namespace Bost.Amenable.HigsonKasparov

variable {Y H : Type*} [TopologicalSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem continuous_bounded_eval (p : Y → WeakVectors H) (x : Y → H) (r : Y → ℝ)
    (hp : Continuous p) (hx : Continuous x) (hr : Continuous r)
    (hbound : ∀ y, ‖WeakDual.toStrongDual (p y)‖ ≤ r y) :
    Continuous fun y => p y (x y) := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  have hf : Tendsto (fun y => p y (x y - x y₀)) (𝓝 y₀) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => r y * ‖x y - x y₀‖) (Eventually.of_forall fun y => ?_) ?_
    · change ‖WeakDual.toStrongDual (p y) (x y - x y₀)‖ ≤ r y * ‖x y - x y₀‖
      exact ((WeakDual.toStrongDual (p y)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbound y) (norm_nonneg _))
    · have h := (hr.tendsto y₀).mul ((hx.tendsto y₀).sub_const (x y₀)).norm
      simpa only [sub_self,norm_zero,mul_zero] using h
  have hf₀ : Tendsto (fun y => p y (x y₀)) (𝓝 y₀) (𝓝 (p y₀ (x y₀))) :=
    ((WeakDual.eval_continuous (x y₀)).comp hp).tendsto y₀
  change Tendsto (fun y => p y (x y)) (𝓝 y₀) (𝓝 (p y₀ (x y₀)))
  simpa only [map_sub,sub_add_cancel,zero_add] using hf.add hf₀

variable [CompleteSpace H] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : AffineData H G)

omit [CompleteSpace H] in
theorem continuous_inverse_apply (hlinear : ∀ x, Continuous fun g => A.linear g x) (x : H) :
    Continuous fun g => (A.linear g).symm x := by
  have he (g : G) : A.linear g⁻¹ = (A.linear g).symm := by rw [map_inv]; rfl
  simpa only [Function.comp_def,he] using (hlinear x).comp continuous_inv

theorem continuous_centerAction (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) :
    Continuous fun z : G × Center H => centerAction H A z.1 z.2 := by
  have hh : Continuous fun z : G × Center H => height H z.2 :=
    (continuous_height H).comp continuous_snd
  have hfirst : Continuous fun z : G × Center H => z.2.val.1.1 :=
    continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hsecond : Continuous fun z : G × Center H => z.2.val.1.2 :=
    continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hstart : Continuous fun z : G × Center H => rotate H A z.1 z.2.val.1.1 := by
    apply WeakDual.continuous_of_continuous_eval
    intro x
    simp only [rotate_apply]
    exact continuous_bounded_eval _ _ _ hfirst
      ((continuous_inverse_apply A hlinear x).comp continuous_fst) hh.sqrt
      (fun z => first_norm_le_height H z.2)
  have hend : Continuous fun z : G × Center H => move H A z.1 z.2.val.1.2 := by
    apply WeakDual.continuous_of_continuous_eval
    intro x
    simp only [move_apply]
    exact (continuous_bounded_eval _ _ _ hsecond
      ((continuous_inverse_apply A hlinear x).comp continuous_fst) hh.sqrt
      (fun z => second_norm_le_height H z.2)).add
        (((innerSL ℝ).flip x).continuous.comp (hcocycle.comp continuous_fst))
  have harg : Continuous fun g => (A.linear g).symm (A.cocycle g) := by
    apply continuous_iff_continuousAt.mpr
    intro g₀
    have h₁ : ContinuousAt (fun g => (A.linear g).symm (A.cocycle g₀)) g₀ :=
      (continuous_inverse_apply A hlinear _).continuousAt
    have h₂ : Tendsto (fun g => (A.linear g).symm (A.cocycle g - A.cocycle g₀)) (𝓝 g₀) (𝓝 0) := by
      apply squeeze_zero_norm (a := fun g => ‖A.cocycle g - A.cocycle g₀‖)
      · intro g
        rw [LinearIsometryEquiv.norm_map]
      · simpa only [sub_self,norm_zero] using ((hcocycle.tendsto g₀).sub_const (A.cocycle g₀)).norm
    change Tendsto (fun g => (A.linear g).symm (A.cocycle g)) (𝓝 g₀)
      (𝓝 ((A.linear g₀).symm (A.cocycle g₀)))
    have h := h₂.add h₁
    simpa only [map_sub,sub_add_cancel,zero_add] using h
  have hnew : Continuous fun z : G × Center H => height H (centerAction H A z.1 z.2) := by
    simp only [centerAction_height]
    exact (hh.add (continuous_const.mul (continuous_bounded_eval _ _ _ hsecond
      (harg.comp continuous_fst) hh.sqrt (fun z => second_norm_le_height H z.2)))).add
      ((hcocycle.comp continuous_fst).norm.pow 2)
  exact (hstart.prodMk hend |>.prodMk hnew).subtype_mk _

omit [CompleteSpace H] [IsTopologicalGroup G] in
theorem isCompact_cocycle_sublevel (hcocycle : Continuous A.cocycle)
    (hproper : Tendsto (fun g => ‖A.cocycle g‖) (cocompact G) atTop) (r : ℝ) :
    IsCompact {g : G | ‖A.cocycle g‖ ≤ r} := by
  have he : ∀ᶠ g in cocompact G, r < ‖A.cocycle g‖ :=
    hproper.eventually (eventually_gt_atTop r)
  obtain ⟨K,hK,hKe⟩ := hasBasis_cocompact.eventually_iff.mp he
  apply hK.of_isClosed_subset (isClosed_Iic.preimage hcocycle.norm)
  intro g hg
  by_contra hn
  exact (not_lt_of_ge hg) (hKe hn)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cocycle_bound_of_centerAction (g : G) (z : Center H) :
    ‖A.cocycle g‖ ≤ Real.sqrt (height H (centerAction H A g z)) + Real.sqrt (height H z) := by
  have h : ‖A.cocycle g‖ ≤ ‖A.linear g (strongVector H z.val.1.2) + A.cocycle g‖ +
      ‖A.linear g (strongVector H z.val.1.2)‖ := by
    simpa only [add_sub_cancel_left] using
      norm_sub_le (A.linear g (strongVector H z.val.1.2) + A.cocycle g)
        (A.linear g (strongVector H z.val.1.2))
  rw [LinearIsometryEquiv.norm_map,norm_strongVector] at h
  have hleft := second_norm_le_height H (centerAction H A g z)
  change ‖WeakDual.toStrongDual (move H A g z.val.1.2)‖ ≤ _ at hleft
  rw [← norm_strongVector,move,strongVector_weakVector] at hleft
  exact h.trans (add_le_add hleft (second_norm_le_height H z))

theorem proper_centerAction [T2Space G]
    (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle)
    (hproper : Tendsto (fun g => ‖A.cocycle g‖) (cocompact G) atTop) :
    IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2,z.2)) := by
  have hcont := (continuous_centerAction A hlinear hcocycle).prodMk continuous_snd
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont,fun {K} hK => ?_⟩
  obtain ⟨r,hr⟩ := hK.bddAbove_image ((continuous_height H).comp (continuous_fst (X:=Center H) (Y:=Center H))).continuousOn
  obtain ⟨s,hs⟩ := hK.bddAbove_image ((continuous_height H).comp (continuous_snd (X:=Center H) (Y:=Center H))).continuousOn
  let M := {g : G | ‖A.cocycle g‖ ≤ Real.sqrt r + Real.sqrt s}
  let N := Prod.snd '' K
  have hM : IsCompact M := isCompact_cocycle_sublevel A hcocycle hproper _
  have hN : IsCompact N := hK.image continuous_snd
  apply (hM.prod hN).of_isClosed_subset (hK.isClosed.preimage hcont)
  intro ⟨g,z⟩ hz
  change (centerAction H A g z,z) ∈ K at hz
  exact ⟨(cocycle_bound_of_centerAction A g z).trans (add_le_add
    (Real.sqrt_le_sqrt (hr ⟨_,hz,rfl⟩)) (Real.sqrt_le_sqrt (hs ⟨_,hz,rfl⟩))),
    ⟨_,hz,rfl⟩⟩

end Bost.Amenable.HigsonKasparov
