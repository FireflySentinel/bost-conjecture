module

public import Bost.Almost.GraphPartial

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def deRhamAugmentationCoefficient : C.wLp s p →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (C.wLp s p)).comp
    ((C.Jop s p).comp (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)))

def deRhamHomotopyRight : C.wLp s p →L[ℂ] C.wLp s p :=
  (ContinuousLinearMap.snd ℂ ℂ (C.wLp s p)).comp
    ((C.Jop s p).comp (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)))

variable (hz : C.region s p)

include hz in
theorem deRhamCoefficient_graph {x y : C.wLp s p} (h : (x,y) ∈ C.Edom s p) :
    C.deRhamAugmentationCoefficient y = 0 := by
  have h₁ : ((0,x),(0,y)) ∈ C.Ehat s p := (C.mem_Ehat_iff hz _).mpr
    ⟨rfl, by simpa only [zero_smul,sub_zero] using h⟩
  have h₂ := (C.mem_Ehat_iff hz _).mp (C.Jop_mem_Ehat hz _ h₁)
  have he : 0 - C.deRhamAugmentationCoefficient y = 0 := h₂.1
  exact neg_eq_zero.mp ((zero_sub _).symm.trans he)

theorem deRhamCoefficient_one : C.deRhamAugmentationCoefficient (C.oneW hz) = 1 := by
  have h₁ : ((1,0),(0,C.oneW hz)) ∈ C.Ehat s p := (C.mem_Ehat_iff hz _).mpr
    ⟨rfl, by rw [one_smul,sub_self]; exact (C.Edom s p).zero_mem⟩
  have h₂ := (C.mem_Ehat_iff hz _).mp (C.Jop_mem_Ehat hz _ h₁)
  have he : 1 - C.deRhamAugmentationCoefficient (C.oneW hz) = 0 := h₂.1
  exact (sub_eq_zero.mp he).symm

theorem deRhamHomotopyRight_graph_of_closed {x : C.wLp s p} (h : (x,0) ∈ C.Edom s p) :
    (C.deRhamHomotopyRight x,x-C.deRhamAugmentationCoefficient x • C.oneW hz) ∈ C.Edom s p := by
  have h₁ : ((0,x),(0,0)) ∈ C.Ehat s p := (C.mem_Ehat_iff hz _).mpr
    ⟨rfl, by simpa only [zero_smul,sub_zero] using h⟩
  have h₂ := (C.mem_Ehat_iff hz _).mp (C.Jop_mem_Ehat hz _ h₁)
  have he : (C.deRhamHomotopyRight x,x-(C.Jop s p (0,0)).2-
      C.deRhamAugmentationCoefficient x • C.oneW hz) ∈ C.Edom s p := h₂.2
  have h₀ : C.Jop s p ((0,0) : ℂ × C.wLp s p) = 0 := map_zero (C.Jop s p)
  rw [h₀,Prod.snd_zero,sub_zero] at he
  exact he

theorem mem_deRhamRange_iff (x : C.wLp s p) :
    x ∈ (C.deRhamPartial hz).toFun.range ↔
      (x,0) ∈ C.Edom s p ∧ C.deRhamAugmentationCoefficient x = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    have h := (graphPartial_mem (C.Edom s p) (C.Edom_vertical_zero hz)).mp ((C.deRhamPartial hz).mem_graph v)
    exact ⟨C.mem_Edom_d h,C.deRhamCoefficient_graph hz h⟩
  · rintro ⟨h,hx⟩
    have hk := C.deRhamHomotopyRight_graph_of_closed hz h
    rw [hx,zero_smul,sub_zero] at hk
    have hg : (C.deRhamHomotopyRight x,x) ∈ (C.deRhamPartial hz).graph :=
      (graphPartial_mem (C.Edom s p) (C.Edom_vertical_zero hz)).mpr hk
    obtain ⟨y,_,hy⟩ := ((C.deRhamPartial hz).mem_graph_iff).mp hg
    exact ⟨y,hy⟩

theorem deRhamRange_closed : IsClosed ((C.deRhamPartial hz).toFun.range : Set (C.wLp s p)) := by
  have h₁ : IsClosed {x : C.wLp s p | (x,0) ∈ C.Edom s p} :=
    (C.testGraph s p).isClosed_topologicalClosure.preimage (continuous_id.prodMk continuous_const)
  have h₂ : IsClosed {x : C.wLp s p | C.deRhamAugmentationCoefficient x = 0} :=
    isClosed_eq C.deRhamAugmentationCoefficient.continuous continuous_const
  convert h₁.inter h₂ using 1
  ext x
  exact C.mem_deRhamRange_iff hz x

end Bost.Lafforgue.Chart
