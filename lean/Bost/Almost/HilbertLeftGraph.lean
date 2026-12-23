module

public import Bost.Almost.HilbertFormConjugation
public import Bost.Almost.GraphShiftAdjoint
public import Bost.Almost.ConjGraphEquiv

@[expose] public section

noncomputable section
open Set MeasureTheory LinearPMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hd : Dense (d.domain : Set E))

include hd in
theorem adjointGraph_iff_inner (x y : E) : (x,y) ∈ d†.graph ↔ ∀ a b, (a,b) ∈ d.graph → ⟪y,a⟫_ℂ=⟪x,b⟫_ℂ := by
  rw [adjoint_graph_eq_graph_adjoint hd,Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    have hh := congrArg (starRingEnd ℂ) (sub_eq_zero.mp (h a b hab))
    rw [inner_conj_symm,inner_conj_symm] at hh
    exact hh.symm
  · intro h a b hab
    have hh := congrArg (starRingEnd ℂ) (h a b hab)
    rw [inner_conj_symm,inner_conj_symm] at hh
    exact sub_eq_zero.mpr hh.symm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (B : Y →L[ℂ] X →L[ℂ] ℂ) (D : Submodule ℂ (X × X))
  (f : X ≃L[ℂ] E) (e : Y ≃L[ℂ] Conj E)
  (hB : ∀ x y, B y x=⟪Conj.ofConj (e y),f x⟫_ℂ)
  (hD : ∀ x y, (f x,f y) ∈ d.graph ↔ (x,y) ∈ D)

include hd hB hD in
theorem dualGraph_iff_inner (x y : Y) : (Conj.ofConj (e x),Conj.ofConj (e y)) ∈ d†.graph ↔ (x,y) ∈ pairingDualGraph B D := by
  rw [adjointGraph_iff_inner hd]
  constructor
  · intro h z hz
    exact (hB z.1 y).trans ((h _ _ ((hD _ _).mpr hz)).trans (hB z.2 x).symm)
  · intro h a b hab
    let z := (f.symm a,f.symm b)
    have hf₁ : f z.1=a := f.apply_symm_apply a
    have hf₂ : f z.2=b := f.apply_symm_apply b
    have hz : z ∈ D := (hD z.1 z.2).mp ((congrArg₂ Prod.mk hf₁ hf₂).symm ▸ hab)
    have he := (hB z.1 y).symm.trans ((h z hz).trans (hB z.2 x))
    rwa [hf₁,hf₂] at he

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance leftGraphExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance leftGraphHilbert : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance leftGraphComplete : CompleteSpace L2 := Lp.instCompleteSpace
local notation "D" => C.unweightedExteriorDerivative hs
local notation "A" => C.unweightedExteriorAdjoint hs
local notation "DL" => C.EdomDual (s:=0) (p:=2) (q:=2)
local notation "e" => C.leftAmbientHilbertEquiv
local notation "f" => C.zeroWeightedEquiv

theorem leftGraphToUnweighted_mem (x y : C.wLp (-0) 2) :
    (Conj.ofConj (e x),Conj.ofConj (e y)) ∈ (A).graph ↔ (x,y) ∈ DL := by
  exact @Dirac.dualGraph_iff_inner L2 (inferInstanceAs (NormedAddCommGroup L2)) (leftGraphHilbert C) (leftGraphComplete C)
    D (C.unweightedExteriorDerivative_dense hs) (C.wLp 0 2) (C.wLp (-0) 2) _ _ _ _
    (C.formBilinear (s:=0) (p:=2) (q:=2)) (C.Edom 0 2) (f).toContinuousLinearEquiv e
    (C.leftAmbientHilbertEquiv_pair) (C.rightGraphToUnweighted_mem hs) x y

def leftGraphToUnweightedAdjoint : DL ≃L[ℂ] Conj (A).graph :=
  @conjugateGraphEquiv (C.wLp (-0) 2) L2 _ _ (inferInstanceAs (NormedAddCommGroup L2)) (inferInstanceAs (NormedSpace ℂ L2)) DL (A).graph e (C.leftGraphToUnweighted_mem hs)

@[simp] theorem leftGraphToUnweightedAdjoint_apply (x : DL) :
    (Conj.ofConj (C.leftGraphToUnweightedAdjoint hs x)).val=(Conj.ofConj (e x.val.1),Conj.ofConj (e x.val.2)) := rfl

end Bost.Lafforgue.Chart
