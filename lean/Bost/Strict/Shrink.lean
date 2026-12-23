module

public import Bost.Strict.Select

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

namespace Model
def weight (p : Model 𝕜 G ι) (i : Slots ι) :=
  ∑ j, (‖(p.val-base ι (Ell1 G 𝕜)) i j‖ + ‖(p.val-base ι (Ell1 G 𝕜)) j i‖)

theorem cont_weight (i : Slots ι) : Continuous fun p : Model 𝕜 G ι => p.weight i := by
  unfold weight
  fun_prop

theorem weight_zero {p : Model 𝕜 G ι} {i : Slots ι} (h : ¬Used p.val i) :
    p.weight i = 0 := by
  have he := not_used_iff.mp h
  simp [weight, fun j => (he j).1,fun j => (he j).2]

theorem size_le (p : Model 𝕜 G ι) (i j : Slots ι) (g : G) :
    p.size (i,g,j) ≤ p.weight i ∧ p.size (j,g,i) ≤ p.weight i := by
  have h : ‖(p.val-base ι (Ell1 G 𝕜)) i j‖ + ‖(p.val-base ι (Ell1 G 𝕜)) j i‖ ≤ p.weight i :=
    Finset.single_le_sum (f := fun k => ‖(p.val-base ι (Ell1 G 𝕜)) i k‖ + ‖(p.val-base ι (Ell1 G 𝕜)) k i‖)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  exact ⟨(Ell1.norm_apply_le _ _).trans (le_trans (le_add_of_nonneg_right (norm_nonneg _)) h),
    (Ell1.norm_apply_le _ _).trans (le_trans (le_add_of_nonneg_left (norm_nonneg _)) h)⟩

def F (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  (selection (𝕜 := 𝕜) (G := G) (ι := ι)).some

def b (p : Model 𝕜 G ι) := (F 𝕜 G ι).b p
def δ (p : Model 𝕜 G ι) := (F 𝕜 G ι).δ p
theorem δ_pos (p : Model 𝕜 G ι) : 0 < p.δ := (F 𝕜 G ι).pos p

theorem bound (p : Model 𝕜 G ι) (i j : Slots ι) (g : G) (h : p.b i j g ≠ 0) :
    p.δ ≤ p.size (i,g,j) := (F 𝕜 G ι).bound p (i,g,j) h

omit [TopologicalSpace X] in
theorem b_ctrl (p : Model 𝕜 G ι) {l : Slots ι → X} (h : Ctrl l p.val) : Ctrl l p.b := by
  intro i j g he
  apply (h.sub (ctrl_base l)) i j g
  exact norm_pos_iff.mp (p.δ_pos.trans_le (p.bound i j g he))

theorem b_silent (p : Model 𝕜 G ι) {i : Slots ι} (h : p.weight i < p.δ) : Silent i p.b := by
  intro j
  exact ⟨Ell1.ext fun g => by_contra fun e => h.not_ge ((p.bound i j g e).trans (p.size_le i j g).1),
    Ell1.ext fun g => by_contra fun e => h.not_ge ((p.bound j i g e).trans (p.size_le i j g).2)⟩

def adjust (p : Model 𝕜 G ι) (s : I) :=
  idemFix (DL.Smoothing.segment s p.val (p.b + base ι (Ell1 G 𝕜)))

theorem adjust_idem (p : Model 𝕜 G ι) (s : I) : p.adjust s * p.adjust s = p.adjust s :=
  idemFix_mul_self (DL.Smoothing.almost s p.property.1 ((F 𝕜 G ι).close p))

theorem adjust_zero (p : Model 𝕜 G ι) : p.adjust 0 = p.val := by
  simp [adjust,DL.Smoothing.segment,idemFix_of_idem p.property.1]

omit [TopologicalSpace X] in
theorem adjust_ctrl (p : Model 𝕜 G ι) {l : Slots ι → X} (h : Ctrl l p.val) (s : I) :
    Ctrl l (p.adjust s) :=
  (h.add ((((p.b_ctrl h).add (ctrl_base _)).sub h).smul (s : ℝ))).idemFix

theorem cont_adjust : Continuous fun z : I × Model 𝕜 G ι => z.2.adjust z.1 := by
  have h := continuous_subtype_val.comp (continuous_snd (X := I) (Y := Model 𝕜 G ι))
  exact continuous_idemFix_matrix (h.add ((continuous_subtype_val.comp continuous_fst).smul
    ((((F 𝕜 G ι).b.continuous.comp continuous_snd).add continuous_const).sub h)))
    (fun z => DL.Smoothing.almost z.1 z.2.property.1 ((F 𝕜 G ι).close _))

theorem adjust_weight (p : Model 𝕜 G ι) {i : Slots ι} (h : Used (p.adjust 1) i) :
    p.δ ≤ p.weight i := by
  by_contra! he
  apply (not_used_iff.mpr _ ) h
  apply Silent.fix
  simp [DL.Smoothing.segment]
  exact p.b_silent he

theorem adjust_used (p : Model 𝕜 G ι) (s : I) {i : Slots ι} (h : Used (p.adjust s) i) :
    Used p.val i := by
  by_contra hn
  have hs := not_used_iff.mp hn
  have hb := p.b_silent (i := i) ((weight_zero hn).trans_lt p.δ_pos)
  apply (not_used_iff.mpr _) h
  apply Silent.fix
  unfold DL.Smoothing.segment
  have e : p.b + base ι (Ell1 G 𝕜) - p.val = p.b - (p.val - base ι _) := by abel
  rw [e,add_sub_right_comm]
  refine hs.add ?_
  intro j
  have hk := hb.sub hs
  simp only [Matrix.smul_apply,(hk j).1,(hk j).2,smul_zero,and_self]

end Model
end Bost.Strict
