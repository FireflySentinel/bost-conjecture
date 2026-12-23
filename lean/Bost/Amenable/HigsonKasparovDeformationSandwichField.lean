module

public import Bost.Amenable.HigsonKasparovDeformationNorm

@[expose] public noncomputable section

open Filter Set Topology MeasureTheory ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev SymbolPath (E : Type*) [NormedAddCommGroup E] := Time →ᵇ C₀(E,ℂ)

def positionField (f : SymbolPath E) : Time →ᵇ Operators E :=
  BoundedContinuousFunction.mkOfBound ⟨fun t => mulOp (f t).toBCF,
    (mulOpCLM.continuous.comp ZeroAtInftyContinuousMap.isometry_toBCF.continuous).comp f.continuous⟩
    (2*‖f‖) fun t s => by
      rw [dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        ((mulOp_norm _).trans (f.norm_coe_le_norm t))
        ((mulOp_norm _).trans (f.norm_coe_le_norm s)))

theorem frequencyOp_path_sub_bound {X : Type*} {l : Filter X} (g : X → C₀(E,ℂ))
    (g₀ : C₀(E,ℂ)) (a : X → ℝ) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun x => frequencyOp (g x) (a x)-frequencyOp g₀ (a x)) l (𝓝 0) := by
  apply squeeze_zero_norm (a:=fun x => ‖g x-g₀‖)
  · intro x
    rw [frequencyOp_sub]
    exact norm_frequencyOp _ _
  · simpa only [sub_self,norm_zero] using (hg.sub (tendsto_const_nhds (x:=g₀))).norm

theorem continuous_frequencyOp_path (g : SymbolPath E) :
    Continuous (fun t : Time => frequencyOp (g t) t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := frequencyOp_path_sub_bound (fun x : Time => g x) (g t) Subtype.val
    (g.continuous.continuousAt (x:=t))
  have h₂ : ContinuousAt (fun x : Time => frequencyOp (g t) x) t :=
    (multiplierCLM.continuous.continuousAt.comp (continuousAt_scaleFunction (g t) t (time_ne_zero t))).comp
      continuous_subtype_val.continuousAt
  change Tendsto (fun s : Time => frequencyOp (g s) s) (𝓝 t) (𝓝 (frequencyOp (g t) t))
  simpa only [sub_add_cancel,zero_add] using h.add h₂

def frequencyField (g : SymbolPath E) : Time →ᵇ Operators E :=
  BoundedContinuousFunction.mkOfBound ⟨fun t => frequencyOp (g t) t,continuous_frequencyOp_path g⟩
    (2*‖g‖) fun t s => by
      rw [dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_frequencyOp _ _).trans (g.norm_coe_le_norm t))
        ((norm_frequencyOp _ _).trans (g.norm_coe_le_norm s)))

theorem tendsto_mul_field_of_tendsto_zero {x : Time → Operators E}
    (hx : Tendsto x zeroFilter (𝓝 0)) (b : Time →ᵇ Operators E) :
    Tendsto (fun t => x t*b t) zeroFilter (𝓝 0) := by
  apply squeeze_zero_norm (a:=fun t => ‖x t‖*‖b‖)
  · intro t
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (b.norm_coe_le_norm t) (norm_nonneg _))
  · simpa only [norm_zero,zero_mul] using hx.norm.mul_const ‖b‖

theorem tendsto_field_mul_of_tendsto_zero {x : Time → Operators E}
    (hx : Tendsto x zeroFilter (𝓝 0)) (b : Time →ᵇ Operators E) :
    Tendsto (fun t => b t*x t) zeroFilter (𝓝 0) := by
  apply squeeze_zero_norm (a:=fun t => ‖b‖*‖x t‖)
  · intro t
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (b.norm_coe_le_norm t) (norm_nonneg _))
  · simpa only [norm_zero,mul_zero] using hx.norm.const_mul ‖b‖

def sandwichSection (f g h : SymbolPath E) (f₀ g₀ h₀ : C₀(E,ℂ)) : Section E :=
  (c0Product (f₀*h₀) g₀,positionField f*frequencyField g*positionField h)

theorem sandwichSection_mem (f g h : SymbolPath E) (f₀ g₀ h₀ : C₀(E,ℂ))
    (hf : Tendsto (fun t => f t) zeroFilter (𝓝 f₀))
    (hg : Tendsto (fun t => g t) zeroFilter (𝓝 g₀))
    (hh : Tendsto (fun t => h t) zeroFilter (𝓝 h₀)) :
    sandwichSection f g h f₀ g₀ h₀ ∈ deformationAlgebra := by
  let A := positionField f
  let B := frequencyField g
  let C := positionField h
  let A₀ : Time →ᵇ Operators E := BoundedContinuousFunction.const _ (mulOp f₀.toBCF)
  let B₀ := frequencyField (BoundedContinuousFunction.const _ g₀)
  let C₀' : Time →ᵇ Operators E := BoundedContinuousFunction.const _ (mulOp h₀.toBCF)
  have hpos {k : SymbolPath E} {k₀ : C₀(E,ℂ)} (hk : Tendsto (fun t => k t) zeroFilter (𝓝 k₀)) :
      Tendsto (fun t => positionField k t-mulOp k₀.toBCF) zeroFilter (𝓝 0) := by
    have hl : Tendsto (fun t : Time => mulOp (k t).toBCF) zeroFilter (𝓝 (mulOp k₀.toBCF)) :=
      (mulOpCLM.continuous.comp ZeroAtInftyContinuousMap.isometry_toBCF.continuous).continuousAt.tendsto.comp hk
    change Tendsto (fun t : Time => mulOp (k t).toBCF-mulOp k₀.toBCF) zeroFilter (𝓝 0)
    simpa only [sub_self] using hl.sub (tendsto_const_nhds (x:=mulOp k₀.toBCF))
  have ha : Tendsto (fun t => A t-A₀ t) zeroFilter (𝓝 0) := hpos hf
  have hb : Tendsto (fun t => B t-B₀ t) zeroFilter (𝓝 0) := frequencyOp_path_sub_bound _ g₀ Subtype.val hg
  have hc : Tendsto (fun t => C t-C₀' t) zeroFilter (𝓝 0) := hpos hh
  have h₁ := tendsto_mul_field_of_tendsto_zero (tendsto_mul_field_of_tendsto_zero ha B) C
  have h₂ := tendsto_mul_field_of_tendsto_zero (tendsto_field_mul_of_tendsto_zero hb A₀) C
  have h₃ := tendsto_field_mul_of_tendsto_zero hc (A₀*B₀)
  have hs : Tendsto (fun t => A t*B t*C t-A₀ t*B₀ t*C₀' t) zeroFilter (𝓝 0) := by
    have he (t : Time) : A t*B t*C t-A₀ t*B₀ t*C₀' t =
        (A t-A₀ t)*B t*C t+A₀ t*(B t-B₀ t)*C t+(A₀*B₀) t*(C t-C₀' t) := by
      change _ = (A t-A₀ t)*B t*C t+A₀ t*(B t-B₀ t)*C t+A₀ t*B₀ t*(C t-C₀' t)
      simp only [sub_mul,mul_sub,mul_assoc]
      abel
    simp only [he]
    simpa only [zero_add] using (h₁.add h₂).add h₃
  have hcomm : Tendsto (fun t : Time => frequencyCommutator h₀ g₀ t) zeroFilter (𝓝 0) :=
    (frequencyCommutator_tendsto h₀ g₀).comp time_tendsto_zero
  have hq : Tendsto (fun t : Time => A₀ t*B₀ t*C₀' t-quantizeElementary (f₀*h₀) g₀ t) zeroFilter (𝓝 0) := by
    have he (t : Time) : A₀ t*B₀ t*C₀' t-quantizeElementary (f₀*h₀) g₀ t =
        mulOp f₀.toBCF*frequencyCommutator h₀ g₀ t := by
      change mulOp f₀.toBCF*frequencyOp g₀ t*mulOp h₀.toBCF-
        mulOp (f₀*h₀).toBCF*frequencyOp g₀ t = _
      have he : (f₀*h₀).toBCF=f₀.toBCF*h₀.toBCF := BoundedContinuousFunction.ext fun _ => rfl
      rw [he,mulOp_mul,frequencyCommutator,mul_sub]
      noncomm_ring
    simp only [he]
    simpa only [mul_zero] using (tendsto_const_nhds (x:=mulOp f₀.toBCF)).mul hcomm
  let Y := sandwichSection f g h f₀ g₀ h₀
  let X := elementarySection (f₀*h₀) g₀
  have hd : Y-X ∈ vanishingSections := by
    refine ⟨?_,?_⟩
    · change c0Product (f₀*h₀) g₀-c0Product (f₀*h₀) g₀=0
      rw [sub_self]
    · change Tendsto (fun t : Time => A t*B t*C t-quantizeElementary (f₀*h₀) g₀ t) zeroFilter (𝓝 0)
      convert hs.add hq using 1
      · funext t
        abel
      · rw [zero_add]
  have hcompact (t : Time) : IsCompactOperator ((Y-X).2 t) := by
    change IsCompactOperator ((quantizeElementary (f t) (g t) t)*mulOp (h t).toBCF-
      quantizeElementary (f₀*h₀) g₀ t : Operators E)
    exact ((quantizeElementary_compact (f t) (g t) t (time_ne_zero t)).comp_clm _).sub
      (quantizeElementary_compact _ _ t (time_ne_zero t))
  have hx : X ∈ deformationAlgebra := elementary_in_deformation (f₀*h₀) g₀
  have hsum := (deformationAlgebra (E:=E)).add_mem (vanishing_in_deformation _ hd hcompact) hx
  have he : Y-X+X=Y := Prod.ext (ZeroAtInftyContinuousMap.ext fun _ => sub_add_cancel _ _)
    (BoundedContinuousFunction.ext fun _ => sub_add_cancel _ _)
  change Y ∈ deformationAlgebra
  exact (congrArg (· ∈ deformationAlgebra) he).mp hsum

end Bost.Amenable.HigsonKasparov.Deformation
