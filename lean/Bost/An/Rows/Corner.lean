import Bost.An.Rows.Projection

/-! # Preservation of the convolution corner under the two operators -/
noncomputable section
open scoped ContDiff
open Function Filter Topology
namespace Bost.An.Ops
open Gr Rows
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {F : State H A} {C : Conn H} {p : H → A}

def Corner (p : H → A) (F : State H A) :=
  ∀ x c v I, HasSum (fun g => p (c⁻¹*g) * F x g v I) (F x c v I)

namespace Corner
variable (h : Corner p F) (hf : SmoothState F) (hp : Projector p)
include hf hp
include h in
theorem partialSum (x : History H) (c : H) (v : ℤ → ℝ) (I : Finset ℤ) (i : ℤ) :
    HasSum (fun g => p (c⁻¹*g) * pd i (fun z => F x g z I) v)
      (pd i (fun z => F x c z I) v) := by
  let f := fun g t => p (c⁻¹*g) * F x g (update v i t) I
  let d := fun g t => p (c⁻¹*g) * pd i (fun z => F x g z I) (update v i t)
  obtain ⟨K,hK⟩ := ((hf.fixed x I).pd i).local_bound v i
  obtain ⟨a,b,hv,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hK
  have hd (g : H) (t : ℝ) (_ht : t ∈ Set.Ioo a b) : HasDerivAt (f g) (d g t) t :=
    (((hf.fixed x I).cd g).hasDerivAt_update (by simp) i v t).const_mul _
  have hm (g : H) (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      ‖d g t‖ ≤ ‖p (c⁻¹*g)‖ * K :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hs ht g) (norm_nonneg _))
  have he := hasDerivAt_tsum_of_isPreconnected ((hp.translate c).mul_right K)
    isOpen_Ioo isPreconnected_Ioo hd hm hv (h x c (update v i (v i)) I).summable hv
  have he' : HasDerivAt (fun t => F x c (update v i t) I) (∑' g, d g (v i)) (v i) :=
    he.congr_of_eventuallyEq (Eventually.of_forall fun t => (h x c (update v i t) I).tsum_eq.symm)
  have hsu : Summable (fun g => d g (v i)) :=
    .of_norm_bounded ((hp.translate c).mul_right K) fun g => hm g _ hv
  unfold pd
  rw [he'.deriv]
  simpa only [d,update_eq_self,pd] using hsu.hasSum

include h in
theorem diff (C : Conn H) : Corner p (F.diff C) := by
  intro x c v I
  simp only [State.diff,cov,Gr.add_apply,d_apply,Gr.mul_apply,Conn.liftForm,
    mapHom_apply,← Algebra.smul_def,mul_add,Finset.mul_sum]
  refine HasSum.add (hasSum_sum ?_) (hasSum_sum ?_)
  · intro i _
    refine ((h.partialSum hf hp x c v (I.erase i) i).const_smul _).congr_fun fun g => ?_
    rw [mul_smul_comm]
  · intro J _
    refine (((h x c v (I \ J)).const_smul _).const_smul _).congr_fun fun g => ?_
    rw [mul_smul_comm,mul_smul_comm]

theorem advance (hC : C.FinitePatterns) (L : ℝ) : Corner p (F.advance C p L) := by
  intro x c v I
  obtain ⟨D,hD⟩ := (hf.fixed_segment hC x L I).bound v
  by_cases e : 1 ∈ I
  · simp [State.advance,e]
  simp only [State.advance,mk_apply,ite_eq_right e]
  exact hp.project hD c

end Corner
end Bost.An.Ops
