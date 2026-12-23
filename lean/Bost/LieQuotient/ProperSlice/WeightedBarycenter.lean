module

public import Bost.LieQuotient.ProperSlice.BarycenterGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped NNReal

namespace Bost.LieQuotient

variable {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure T} {w : T → ℝ} (hw : Integrable w μ)

include hw in
theorem integrable_weighted_of_bound {F : T → E} (hF : AEStronglyMeasurable F μ) (M : ℝ)
    (hM : ∀ t, w t≠0 → ‖F t‖≤M) : Integrable (fun t => w t • F t) μ := by
  refine (hw.norm.mul_const M).mono' (hw.aestronglyMeasurable.smul hF) (ae_of_all _ fun t => ?_)
  by_cases ht : w t=0
  · simp [ht]
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)

include hw in
theorem norm_integral_weighted_le {F : T → E} (hw0 : ∀ t, 0≤w t)
    (hw1 : ∫ t, w t ∂μ = 1) (hF : AEStronglyMeasurable F μ) (M : ℝ)
    (hM : ∀ t, w t≠0 → ‖F t‖≤M) : ‖∫ t, w t • F t ∂μ‖≤M := by
  have hi := integrable_weighted_of_bound hw hF M hM
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpoint : (fun t => ‖w t • F t‖) ≤ fun t => w t * M := by
    intro t
    change ‖w t • F t‖ ≤ w t * M
    rw [norm_smul,Real.norm_of_nonneg (hw0 t)]
    by_cases ht : w t=0
    · simp [ht]
    · exact mul_le_mul_of_nonneg_left (hM t ht) (hw0 t)
  have h := integral_mono hi.norm (hw.mul_const M) hpoint
  rwa [integral_mul_const,hw1,one_mul] at h

end Bost.LieQuotient

namespace Bost.LieQuotient.Gleason.Chart.BarycenterChart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {d : ℕ}
    {Φ : Chart G d} {K : Subgroup G} {hK : IsClosed (K : Set G)}
    {P : InvariantProjection Φ K hK} (B : BarycenterChart P)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => Φ.exponential
local notation "p" => P.p
local notation "q" => (QuotientGroup.mk : G → G ⧸ K)
local notation "qe" => (q ∘ e)

variable {T : Type*} [MeasurableSpace T] (μ : Measure T) (w : T → ℝ) (f : T → G ⧸ K)

def integralRel (a : E) : E := ∫ t, w t • B.rel a (f t) ∂μ

def update (a : E) : E := a+B.integralRel μ w f a

variable (hw : Integrable w μ) (hw0 : ∀ t, 0≤w t) (hw1 : ∫ t, w t ∂μ=1)
    (hsm : ∀ a : EuclideanSpace ℝ (Fin d), AEStronglyMeasurable (fun t => B.rel a (f t)) μ)

include hw hsm in
theorem integralRel_integrable (a : E) : Integrable (fun t => w t • B.rel a (f t)) μ := by
  let F : T → E := fun t => B.rel a (f t)
  have hbound (t : T) (_ : w t ≠ 0) : ‖F t‖ ≤ B.C.radius := by
    change ‖B.C.coordinate (e (-a) • f t)‖ ≤ B.C.radius
    exact B.C.coordinate_norm (e (-a) • f t)
  exact integrable_weighted_of_bound (F := F) hw (hsm a) B.C.radius hbound

include hw hw1 hsm in
theorem update_eq (a : E) : B.update μ w f a = ∫ t, w t • (a+B.rel a (f t)) ∂μ := by
  let g : T → E := fun t => w t • a
  let j : T → E := fun t => w t • B.rel a (f t)
  have hg : Integrable g μ := hw.smul_const a
  have hj : Integrable j μ := B.integralRel_integrable μ w f hw hsm a
  have hsplit : ∀ t, g t + j t = w t • (a+B.rel a (f t)) := fun t => (smul_add (w t) a _).symm
  calc
    B.update μ w f a = a + (∫ t, j t ∂μ) := rfl
    _ = (∫ t, g t ∂μ) + (∫ t, j t ∂μ) := by
      have hm : (∫ t, g t ∂μ)=a := by
        change (∫ t, w t • a ∂μ)=a
        rw [integral_smul_const,hw1,one_smul]
      rw [hm]
    _ = ∫ t, g t + j t ∂μ := (integral_add hg hj).symm
    _ = _ := integral_congr_ae (ae_of_all _ hsplit)

include hw hw1 hsm in
theorem update_fixed (a : E) (ha : p a=a) : p (B.update μ w f a)=B.update μ w f a := by
  rw [B.update_eq μ w f hw hw1 hsm a]
  have hi : Integrable (fun t => w t • (a+B.rel a (f t))) μ :=
    ((hw.smul_const a).add (B.integralRel_integrable μ w f hw hsm a)).congr
      (ae_of_all _ (fun t => (smul_add (w t) a (B.rel a (f t))).symm))
  rw [← P.p.integral_comp_comm hi]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change p (w t • (a+B.rel a (f t))) = w t • (a+B.rel a (f t))
    rw [_root_.map_smul,_root_.map_add,ha,B.rel_fixed]

variable {ε : ℝ} (hε : ε≤B.r/2)
    (hsupp : ∀ t, w t≠0 → ∃ b∈transversal P ε, f t=QuotientGroup.mk (Φ.exponential b))

include hw hw0 hw1 hsm hε hsupp in
theorem update_lip {a a' : E} (ha : a∈transversal P B.r) (ha' : a'∈transversal P B.r) :
    ‖B.update μ w f a'-B.update μ w f a‖≤(1/2:ℝ)*‖a'-a‖ := by
  let g (v : E) (t : T) : E := v + B.rel v (f t)
  let J : T → E := fun t => g a' t - g a t
  have hmeas (v : E) : AEStronglyMeasurable (g v) μ :=
    aestronglyMeasurable_const.add (hsm v)
  have hi (v : E) : Integrable (fun t => w t • g v t) μ := by
    have hnorm (t : T) (_ : w t≠0) : ‖g v t‖ ≤ ‖v‖ + B.C.radius := by
      change ‖v+B.rel v (f t)‖ ≤ ‖v‖ + B.C.radius
      have hrel : ‖B.rel v (f t)‖ ≤ B.C.radius :=
        B.C.coordinate_norm (e (-v) • f t)
      exact (norm_add_le _ _).trans (add_le_add (le_refl _) hrel)
    exact integrable_weighted_of_bound (F:=g v) hw (hmeas v) (‖v‖ + B.C.radius) hnorm
  have hJ : AEStronglyMeasurable J μ := (hmeas a').sub (hmeas a)
  let M := (1/2:ℝ)*‖a'-a‖
  have hbound : ∀ t, w t≠0 → ‖J t‖≤M := by
    intro t ht
    obtain ⟨b,hb,heq⟩ := hsupp t ht
    have hbr : b ∈ transversal P B.r := ⟨hb.1,hb.2.trans (by linarith [B.r_pos])⟩
    have he : J t = (a'+B.rel a' (qe b))-(a+B.rel a (qe b)) :=
      congrArg (fun x : G ⧸ K => (a'+B.rel a' x)-(a+B.rel a x)) heq
    exact (congrArg norm he).trans_le (B.rel_error ha ha' hbr)
  have hint : ‖∫ t, w t • J t ∂μ‖ ≤ M := norm_integral_weighted_le (F:=J) hw hw0 hw1 hJ M hbound
  have hsub : B.update μ w f a' - B.update μ w f a = ∫ t, w t • J t ∂μ := by
    calc
      _ = (∫ t, w t • g a' t ∂μ) - (∫ t, w t • g a t ∂μ) :=
        congrArg₂ Sub.sub (B.update_eq μ w f hw hw1 hsm a') (B.update_eq μ w f hw hw1 hsm a)
      _ = ∫ t, w t • g a' t - w t • g a t ∂μ := (integral_sub (hi a') (hi a)).symm
      _ = _ := integral_congr_ae (ae_of_all _ (fun t => (smul_sub (w t) (g a' t) (g a t)).symm))
  rw [hsub]
  exact hint

include hw hw0 hw1 hsm hε hsupp in
theorem norm_update_zero : ‖B.update μ w f 0‖≤ε := by
  let J : T → E := fun t => B.rel 0 (f t)
  have hbound : ∀ t, w t≠0 → ‖J t‖≤ε := by
    intro t ht
    obtain ⟨b,hb,heq⟩ := hsupp t ht
    have hbr : b ∈ transversal P B.r := ⟨hb.1,hb.2.trans (by linarith [B.r_pos])⟩
    have he : J t = b := (congrArg (B.rel 0) heq).trans (B.rel_zero b hbr)
    exact (congrArg norm he).trans_le hb.2
  have h : ‖∫ t, w t • J t ∂μ‖≤ε := norm_integral_weighted_le (F:=J) hw hw0 hw1 (hsm 0) ε hbound
  change ‖(0:E)+(∫ t, w t • J t ∂μ)‖≤ε
  rw [zero_add]
  exact h

include hw hw0 hw1 hsm hε hsupp in
theorem exists_equilibrium :
    ∃ a∈transversal P B.r, ‖a‖≤2*ε ∧ B.integralRel μ w f a=0 := by
  have h0 : (0:E)∈transversal P B.r := ⟨map_zero _,by simp [B.r_pos.le]⟩
  have hz := B.norm_update_zero μ w f hw hw0 hw1 hsm hε hsupp
  have hmap : MapsTo (B.update μ w f) (transversal P B.r) (transversal P B.r) := by
    intro a ha
    refine ⟨B.update_fixed μ w f hw hw1 hsm a ha.1,?_⟩
    have hl := B.update_lip μ w f hw hw0 hw1 hsm hε hsupp h0 ha
    rw [sub_zero] at hl
    have htr := norm_sub_le (B.update μ w f a-B.update μ w f 0) (-B.update μ w f 0)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htr
    change ‖B.update μ w f a‖ ≤ B.r
    linarith [ha.2]
  have hlip (v : E) (hv : v∈transversal P B.r) (u : E) (hu : u∈transversal P B.r) :
      ‖B.update μ w f v-B.update μ w f u‖≤((1/2:ℝ≥0):ℝ)*‖v-u‖ := by
    simpa using B.update_lip μ w f hw hw0 hw1 hsm hε hsupp hu hv
  obtain ⟨a,ha,he⟩ := exists_fixedPoint_closedSet (B.update μ w f) (transversal P B.r)
    ((isClosed_eq P.p.continuous continuous_id).inter (isClosed_le continuous_norm continuous_const))
    ⟨0,h0⟩ (1/2) (by norm_num) hmap hlip
  have hl := B.update_lip μ w f hw hw0 hw1 hsm hε hsupp h0 ha
  rw [he,sub_zero] at hl
  have htr := norm_sub_le (a-B.update μ w f 0) (-B.update μ w f 0)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htr
  refine ⟨a,ha,by linarith,?_⟩
  exact add_left_cancel (show a+B.integralRel μ w f a=a+0 by rw [add_zero]; exact he)

include hw hw0 hw1 hsm hε hsupp in
theorem equilibrium_unique {a a' : E} (ha : a∈transversal P B.r) (ha' : a'∈transversal P B.r)
    (h : B.integralRel μ w f a=0) (h' : B.integralRel μ w f a'=0) : a'=a := by
  have hl := B.update_lip μ w f hw hw0 hw1 hsm hε hsupp ha ha'
  unfold update at hl
  rw [h,h',add_zero,add_zero] at hl
  have hzero : ‖a'-a‖=0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end Bost.LieQuotient.Gleason.Chart.BarycenterChart
