module

public import Bost.Almost.GraphInterpolationAction

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : 0 ≤ P) (hI : Function.Injective P)

include hP hI in
theorem graphWeightRatio_mul_compact_continuous (K : E →L[ℂ] E) (hK : IsCompactOperator K) :
    Continuous fun t => graphWeightRatio P t*K := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let B := graphWeightRatio P
  have hn (u : I) : ‖B u-B t‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (graphWeightRatio_norm P hP u) (graphWeightRatio_norm P hP t)).trans_eq (by norm_num))
  have hStrong (x : E) : Tendsto (fun u => (B u-B t) x) (𝓝 t) (𝓝 0) := by
    have h := ((graphWeightRatio_stronglyContinuous P hP hI x).tendsto t).sub_const (B t x)
    simpa only [B,sub_self,_root_.sub_apply] using h
  have he := compact_strong_left K hK (fun u => B u-B t) (.of_forall hn) hStrong
  change Tendsto (fun u => (B u-B t)*K) (𝓝 t) (𝓝 0) at he
  have h' := he.add_const (B t*K)
  change Tendsto (fun u => B u*K) (𝓝 t) (𝓝 (B t*K))
  simpa only [sub_mul,sub_add_cancel,zero_add] using h'

variable {Q : Type*} [TopologicalSpace Q] (K : Q → E →L[ℂ] E)
  (hK : ∀ g, IsCompactOperator (K g)) (hKC : Continuous K)

include hP hI hK hKC in
theorem graphWeightRatio_mul_compact_family_continuous :
    Continuous fun z : I × Q => graphWeightRatio P z.1*K z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let B := graphWeightRatio P
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ := (hKC.comp continuous_snd).continuousAt (x := z)
  have h₂ := ((graphWeightRatio_mul_compact_continuous P hP hI (K z.2) (hK z.2)).comp continuous_fst).continuousAt (x := z)
  filter_upwards [(Metric.tendsto_nhds.mp h₁) (ε/2) (half_pos hε),
    (Metric.tendsto_nhds.mp h₂) (ε/2) (half_pos hε)] with w hw₁ hw₂
  rw [dist_eq_norm] at hw₁ hw₂ ⊢
  change ‖K w.2-K z.2‖ < ε/2 at hw₁
  change ‖B w.1*K z.2-B z.1*K z.2‖ < ε/2 at hw₂
  change ‖B w.1*K w.2-B z.1*K z.2‖ < ε
  have he : B w.1*K w.2-B z.1*K z.2=B w.1*(K w.2-K z.2)+(B w.1*K z.2-B z.1*K z.2) := by noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  have hb : ‖B w.1*(K w.2-K z.2)‖ ≤ ‖K w.2-K z.2‖ := (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (graphWeightRatio_norm P hP w.1))
  linarith

end Bost.Lafforgue.Dirac
