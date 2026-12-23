module

public import Bost.Analytic.ClosedStarIdealQuotient
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange
public import Bost.Analytic.C0CoefficientTensor
public import Bost.Amenable.HigsonKasparovContinuousField

@[expose] public noncomputable section

open Set Filter Topology OAI.WeakPureInfiniteness
open scoped BoundedContinuousFunction ZeroAtInfty TensorProduct

namespace Bost.Amenable.HigsonKasparov

open Deformation ContinuousField

theorem isClosed_nullSections {A C : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra C] :
    IsClosed (nullSections A C : Set (Sections A C)) := by
  have h₁ : IsClosed {z : Sections A C | z.1=0} := isClosed_eq continuous_fst continuous_const
  have h₃ : IsClosed {z : Sections A C | z.2 endTime=0} :=
    isClosed_eq ((continuous_eval_const (F:=Time →ᵇ C) endTime).comp continuous_snd)
      continuous_const
  have h₂ : IsClosed {z : Sections A C | Tendsto (fun t => z.2 t) zeroFilter (𝓝 0)} := by
    refine isClosed_of_closure_subset fun z hz => ?_
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hz (ε/2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hw (ε/2) (half_pos hε)] with t ht
    have h₄ : dist (z.2 t) (w.2 t)<ε/2 :=
      (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt
        ((le_max_right (dist z.1 w.1) (dist z.2 w.2)).trans_lt hd)
    exact (dist_triangle _ (w.2 t) _).trans_lt (by linarith)
  exact h₁.inter (h₂.inter h₃)

theorem isClosed_setOfPred_range_add_ideal {F S : Type*} [NonUnitalCStarAlgebra F]
    [NonUnitalCStarAlgebra S] (σ : F →⋆ₙₐ[ℂ] S) (N : NonUnitalStarSubalgebra ℂ S)
    (hN : IsClosed (N : Set S)) (hl : ∀ a,∀ n ∈ N,a*n ∈ N) (hr : ∀ a,∀ n ∈ N,n*a ∈ N) :
    IsClosed {z : S | ∃ y,σ y-z ∈ N} := by
  let _ : PartialOrder (Unitization ℂ S) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ S) := CStarAlgebra.spectralOrderedRing _
  let ι := Unitization.inrNonUnitalStarAlgHom ℂ S
  let C : Set (Unitization ℂ S) := ι '' N
  have hC : IsClosed C := (Unitization.isometry_inr (𝕜:=ℂ) (A:=S)).isClosedEmbedding.isClosedMap _ hN
  let I : TwoSidedIdeal (Unitization ℂ S) := TwoSidedIdeal.mk' C
    ⟨0,zero_mem N,map_zero ι⟩
    (by
      rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,add_mem ha hb,map_add ι a b⟩)
    (by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨-a,neg_mem ha,map_neg ι a⟩)
    (by
      rintro u _ ⟨n,hn,rfl⟩
      refine ⟨u.fst • n+u.snd*n,add_mem (SMulMemClass.smul_mem _ hn) (hl _ _ hn),?_⟩
      refine Unitization.ext ?_ ?_
      · change (0:ℂ)=u.fst*0
        rw [mul_zero]
      · change u.fst • n+u.snd*n=u.fst • n+(0:ℂ) • u.snd+u.snd*n
        rw [zero_smul,add_zero])
    (by
      rintro _ u ⟨n,hn,rfl⟩
      refine ⟨u.fst • n+n*u.snd,add_mem (SMulMemClass.smul_mem _ hn) (hr _ _ hn),?_⟩
      refine Unitization.ext ?_ ?_
      · change (0:ℂ)=0*u.fst
        rw [zero_mul]
      · change u.fst • n+n*u.snd=(0:ℂ) • u.snd+u.fst • n+n*u.snd
        rw [zero_smul,zero_add])
  have hI (u : Unitization ℂ S) : u ∈ I ↔ u ∈ C := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ u
  have hIC : (I : Set (Unitization ℂ S))=C := Set.ext hI
  obtain ⟨J,hJ⟩ : ∃ J : OAI.Pureness.ClosedStarIdeal (Unitization ℂ S),J.ideal=I :=
    ⟨{ ideal := I
       star_mem := fun {u} hu => by
         obtain ⟨n,hn,rfl⟩ := (hI u).mp hu
         exact (hI _).mpr ⟨star n,star_mem hn,map_star ι n⟩
       isClosed := hIC ▸ hC },rfl⟩
  let q : S →⋆ₙₐ[ℂ] J.Quotient :=
    J.quotientStarHom.toNonUnitalStarAlgHom.comp ι
  have hq (a b : S) : q a=q b ↔ a-b ∈ N := by
    rw [← sub_eq_zero,← map_sub]
    change J.quotientStarHom (ι (a-b))=0 ↔ a-b ∈ N
    rw [OAI.Pureness.ClosedStarIdeal.quotientStarHom_eq_zero]
    rw [hJ,hI]
    exact ⟨fun ⟨n,hn,he⟩ => Unitization.inr_injective (R:=ℂ) he ▸ hn,fun h => ⟨_,h,rfl⟩⟩
  have hc : Continuous q :=
    AddMonoidHomClass.continuous_of_bound q 1 fun a =>
      (NonUnitalStarAlgHom.norm_apply_le q a).trans_eq (one_mul _).symm
  have h : {z : S | ∃ y,σ y-z ∈ N}=q ⁻¹' range (q.comp σ) := by
    ext z
    exact exists_congr fun y => (hq (σ y) z).symm
  rw [h]
  exact (nonUnitalStarHom_isClosed_range (q.comp σ)).preimage hc

theorem map_mem_of_elementary {X V S : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace S] [Add S]
    (Φ : C₀(X,V) → S) (hΦ : Continuous Φ) (hΦadd : ∀ a b,Φ (a+b)=Φ a+Φ b) (C : Set S)
    (hC : IsClosed C) (hCadd : ∀ a ∈ C,∀ b ∈ C,a+b ∈ C)
    (h : ∀ (g : C₀(X,ℂ)) (v : V),Φ (Bost.Analytic.scalarCoefficientSection g v) ∈ C)
    (z : C₀(X,V)) : Φ z ∈ C := by
  have hsub (w : C₀(X,ℂ) ⊗[ℂ] V) : Φ (Bost.Analytic.c0CoefficientTensor w) ∈ C := by
    induction w using TensorProduct.inductionOn with
    | tmul g v =>
      rw [Bost.Analytic.c0CoefficientTensor_tmul]
      exact h g v
    | add u v hu hv =>
      rw [map_add,hΦadd]
      exact hCadd _ hu _ hv
  exact closure_minimal (s:=range (Bost.Analytic.c0CoefficientTensor (𝕜:=ℂ) (X:=X) (V:=V)))
    (t:=Φ ⁻¹' C) (by rintro _ ⟨w,rfl⟩; exact hsub w) (hC.preimage hΦ)
    (Bost.Analytic.denseRange_c0CoefficientTensor (𝕜:=ℂ) z)

end Bost.Amenable.HigsonKasparov
