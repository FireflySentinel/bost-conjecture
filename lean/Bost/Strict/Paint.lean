module

public import Bost.Strict.Equiv

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

open scoped Matrix.Norms.Operator

def Model.bright (p : Model 𝕜 G ι) :=
  clip (2*(∑ i, p.weight i)/p.δ - 3/2)

theorem Model.cont_bright : Continuous (bright (𝕜 := 𝕜) (G := G) (ι := ι)) :=
  continuous_clip.comp ((((continuous_const.mul (continuous_finsetSum _ fun i _ => cont_weight i)).div
    (F 𝕜 G ι).δ.continuous fun p => p.δ_pos.ne')).sub continuous_const)

theorem Model.bright_used (p : Model 𝕜 G ι) {i : Slots ι} (h : Used (p.adjust 1) i) :
    p.bright = 1 := by
  have he : 2 ≤ 2*(∑ i, p.weight i)/p.δ := by
    apply (le_div_iff₀ p.δ_pos).mpr
    exact mul_le_mul_of_nonneg_left ((p.adjust_weight h).trans (Finset.single_le_sum
      (f := p.weight) (fun i _ => by unfold weight; positivity) (Finset.mem_univ i))) (by norm_num)
  exact Subtype.ext (ramp_of_ge (by linarith))

theorem Model.bright_base {p : Model 𝕜 G ι} (h : p.val = base ι _) : p.bright = 0 := by
  have e : ∀ i, p.weight i = 0 := fun i => Model.weight_zero (by rw [h]; exact used_base _)
  apply Subtype.ext
  apply ramp_of_le
  simp [e]
  norm_num

def alter (s : I) (y : Y 𝕜 G ι) : Y 𝕜 G ι :=
  ⟨(y.val.1,(toModel y).adjust s),(toModel y).adjust_idem s,(toModel y).adjust_ctrl y.property.2 s⟩

theorem alter_single (s : I) {y : Y 𝕜 G ι} (h : Single y) : Single (alter s y) :=
  (tune s ⟨y,h⟩).property

theorem alter_cont : Continuous fun z : I × Y 𝕜 G ι => alter z.1 z.2 :=
  ((continuous_subtype_val.comp continuous_snd).fst.prodMk (Model.cont_adjust.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).snd.subtype_mk _)))).subtype_mk _

def ink (ps : List (Patch G)) (s : I) (t : ℕ → ℝ) (x : EFin G) :=
  EFin.mix s x (realign ps t x)

theorem ink_smul (ps : List (Patch G)) (s : I) (t : ℕ → ℝ) (x : EFin G) (g : G) :
    ink ps s t (g • x) = g • ink ps s t x := by
  rw [ink,ink,realign_smul,EFin.smul_mix]

def paint (ps : List (Patch G)) (s : I) (t : ℕ → ℝ) (y : Y 𝕜 G ι) :=
  push (ink ps (s*(toModel y).bright) t) (fun g x => ink_smul ps _ t x g) (alter 1 y)

theorem paint_single (ps : List (Patch G)) (s : I) (t : ℕ → ℝ) {y : Y 𝕜 G ι} (h : Single y) :
    Single (paint ps s t y) := by
  intro i j hi hj
  obtain ⟨g,hg⟩ := alter_single 1 h i j hi hj
  exact ⟨g,(congrArg (ink ps (s*(toModel y).bright) t) hg).trans (ink_smul _ _ _ _ _)⟩

theorem paint_origin (ps : List (Patch G)) (s : I) (t : ℕ → ℝ) :
    paint ps s t (origin 𝕜 G (EFin G) ι) = origin _ _ _ _ := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (adjust_base rfl 1))
  change EFin.mix (s*(toModel (origin 𝕜 G (EFin G) ι)).bright) _ _ = _
  rw [Model.bright_base rfl,mul_zero,EFin.mix_zero]
  rfl

theorem paint_zero (ps : List (Patch G)) (t : ℕ → ℝ) (y : Y 𝕜 G ι) :
    paint ps 0 t y = alter 1 y := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
  change EFin.mix (0*(toModel y).bright) _ _ = _
  rw [zero_mul,EFin.mix_zero]

theorem paint_one (ps : List (Patch G)) (t : ℕ → ℝ) (y : Y 𝕜 G ι)
    {K : Set (EFin G)} (ha : Aligns ps K)
    (h : ∀ i, live y i → y.val.1 i ∈ K ∧ active ps t (y.val.1 i)) :
    Single (paint ps 1 t y) := by
  intro i j hi hj
  have hi' := h i ((toModel y).adjust_used 1 hi)
  have hj' := h j ((toModel y).adjust_used 1 hj)
  change ∃ g : G, ink ps (1*(toModel y).bright) t (y.val.1 i) =
    g • ink ps (1*(toModel y).bright) t (y.val.1 j)
  simp only [ink,one_mul,(toModel y).bright_used hi,EFin.mix_one]
  exact ha _ hi'.1 _ hj'.1 _ hi'.2 hj'.2

theorem paint_cont {Z : Type*} [TopologicalSpace Z] (ps : List (Patch G))
    {s : Z → I} {t : Z → ℕ → ℝ} {y : Z → Y 𝕜 G ι}
    (hs : Continuous s) (ht : Continuous t) (hy : Continuous y) :
    Continuous fun z => paint ps (s z) (t z) (y z) := by
  have hc : Continuous fun z => toModel (y z) := hy.subtype_val.snd.subtype_mk _
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_pi fun i => ?_)
    (alter_cont.comp (continuous_const.prodMk hy)).subtype_val.snd
  have hl := (continuous_apply i).comp hy.subtype_val.fst
  exact EFin.continuous_mix (hs.mul (Model.cont_bright.comp hc)) hl
    ((continuous_realign ps).comp (ht.prodMk hl))

end Bost.Strict
