module

public import Bost.KK.BottConnectionIBP
public import Bost.KK.BottOscillatorCore

@[expose] public noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace Bost.KK.BottConnection

open BottOscillator Amenable
variable (𝕜 : Type) [RCLike 𝕜]

set_option backward.isDefEq.respectTransparency false

theorem potential_inner (x : Eu 8) (v w : SpinSpace 𝕜) :
    ⟪potential 𝕜 x v,w⟫_𝕜=⟪v,potential 𝕜 x w⟫_𝕜 := by
  simp only [potential,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),RCLike.real_smul_eq_coe_smul (K:=𝕜),
    inner_smul_left,inner_smul_right,RCLike.conj_ofReal,Xop_selfAdjoint]

theorem inner_integrable_spin {v w : Eu 8→SpinSpace 𝕜}
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    Integrable (fun x=>⟪v x,w x⟫_𝕜) := by
  simpa only [spinPair_apply] using spinPair_integrable 𝕜 hv hw

theorem core_derivative_integral (S : Finset CoreIndex) (c : CoreIndex→𝕜)
    {v dv : Eu 8→SpinSpace 𝕜} (i : Fin 8)
    (hv : MemLp v 2 volume) (hdv : MemLp dv 2 volume)
    (hV : ∀ x,HasLineDerivAt ℝ v (dv x) x (EuclideanSpace.single i 1)) :
    (∫ x,⟪Yop 𝕜 i (coreDerivative 𝕜 S c i x),v x⟫_𝕜) =
      ∫ x,⟪coreSection 𝕜 S c x,Yop 𝕜 i (dv x)⟫_𝕜 := by
  have hY (x : Eu 8) : HasLineDerivAt ℝ (fun x=>Yop 𝕜 i (v x)) (Yop 𝕜 i (dv x)) x (EuclideanSpace.single i 1) := by
    have h := hV x
    unfold HasLineDerivAt at h ⊢
    exact ((Yop 𝕜 i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have h := spin_ibp 𝕜 i (coreSection_memLp 𝕜 S c) (coreDerivative_memLp 𝕜 S c i)
    (memLp_Yop 𝕜 hv i) (memLp_Yop 𝕜 hdv i) (coreSection_hasLineDerivAt 𝕜 S c i) hY
  calc
    _=∫ x,-⟪coreDerivative 𝕜 S c i x,Yop 𝕜 i (v x)⟫_𝕜 :=
      integral_congr_ae (ae_of_all _ fun x=>Yop_inner 𝕜 i _ _)
    _=-(∫ x,⟪coreDerivative 𝕜 S c i x,Yop 𝕜 i (v x)⟫_𝕜) := integral_neg _
    _=_ := by rw [h,neg_neg]

theorem core_weak_integral (S : Finset CoreIndex) (c : CoreIndex→𝕜)
    (v : Eu 8→SpinSpace 𝕜) (dv : Fin 8→Eu 8→SpinSpace 𝕜)
    (hv : MemLp v 2 volume) (hdv : ∀ i,MemLp (dv i) 2 volume)
    (hV : ∀ i x,HasLineDerivAt ℝ v (dv i x) x (EuclideanSpace.single i 1))
    (hpv : MemLp (fun x=>potential 𝕜 x (v x)) 2 volume) :
    (∫ x,⟪pointB 𝕜 S c x,v x⟫_𝕜) =
      ∫ x,⟪coreSection 𝕜 S c x,potential 𝕜 x (v x)+∑ i : Fin 8,Yop 𝕜 i (dv i x)⟫_𝕜 := by
  have hl : Integrable (fun x=>⟪potential 𝕜 x (coreSection 𝕜 S c x),v x⟫_𝕜) :=
    inner_integrable_spin 𝕜 (pointPotential_memLp 𝕜 S c) hv
  have hld (i : Fin 8) : Integrable (fun x=>⟪Yop 𝕜 i (coreDerivative 𝕜 S c i x),v x⟫_𝕜) :=
    inner_integrable_spin 𝕜 (memLp_Yop 𝕜 (coreDerivative_memLp 𝕜 S c i) i) hv
  have hr : Integrable (fun x=>⟪coreSection 𝕜 S c x,potential 𝕜 x (v x)⟫_𝕜) :=
    inner_integrable_spin 𝕜 (coreSection_memLp 𝕜 S c) hpv
  have hrd (i : Fin 8) : Integrable (fun x=>⟪coreSection 𝕜 S c x,Yop 𝕜 i (dv i x)⟫_𝕜) :=
    inner_integrable_spin 𝕜 (coreSection_memLp 𝕜 S c) (memLp_Yop 𝕜 (hdv i) i)
  calc
    _=(∫ x,⟪potential 𝕜 x (coreSection 𝕜 S c x),v x⟫_𝕜)+
        ∑ i : Fin 8,∫ x,⟪Yop 𝕜 i (coreDerivative 𝕜 S c i x),v x⟫_𝕜 := by
      simp only [pointB,inner_add_left,sum_inner]
      rw [integral_add hl (integrable_finsetSum _ fun i _=>hld i),integral_finsetSum _ (fun i _=>hld i)]
    _=(∫ x,⟪coreSection 𝕜 S c x,potential 𝕜 x (v x)⟫_𝕜)+
        ∑ i : Fin 8,∫ x,⟪coreSection 𝕜 S c x,Yop 𝕜 i (dv i x)⟫_𝕜 := by
      congr 1
      · exact integral_congr_ae (ae_of_all _ fun x=>potential_inner 𝕜 x _ _)
      · apply Finset.sum_congr rfl
        intro i _
        exact core_derivative_integral 𝕜 S c i hv (hdv i) (hV i)
    _=_ := by
      simp only [inner_add_right,inner_sum]
      rw [integral_add hr (integrable_finsetSum _ fun i _=>hrd i),integral_finsetSum _ (fun i _=>hrd i)]

end Bost.KK.BottConnection
