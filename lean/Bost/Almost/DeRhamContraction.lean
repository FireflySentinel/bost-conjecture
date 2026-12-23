module

public import Bost.Almost.GraphCohomology
public import Bost.Almost.GraphOperators
public import Bost.Almost.ThetaGraphTransport

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : C.region s p)

theorem deRhamHomotopyRight_graph (x : C.wLp s p × C.wLp s p) (hx : x ∈ C.Edom s p) :
    (C.deRhamHomotopyRight x.1,x.1-C.deRhamHomotopyRight x.2 -
      C.deRhamAugmentationCoefficient x.1 • C.oneW hs) ∈ C.Edom s p := by
  have h : ((0,x.1),(0,x.2)) ∈ C.Ehat s p := (C.mem_Ehat_iff hs _).mpr
    ⟨rfl,by simpa only [zero_smul,sub_zero] using hx⟩
  exact ((C.mem_Ehat_iff hs _).mp (C.Jop_mem_Ehat hs _ h)).2

def deRhamRightContraction : C.Edom s p →L[ℂ] C.Edom s p := by
  let X := C.wLp s p
  let u := ContinuousLinearMap.fst ℂ X X
  let v := ContinuousLinearMap.snd ℂ X X
  let j := C.deRhamHomotopyRight (s := s) (p := p)
  let ℓ := C.deRhamAugmentationCoefficient (s := s) (p := p)
  let S := (ContinuousLinearMap.toSpanSingleton ℂ (C.oneW hs)).comp ℓ
  exact (((j.comp u).prod (u-j.comp v-S.comp u)).comp (C.Edom s p).subtypeL).codRestrict _
    (fun x => C.deRhamHomotopyRight_graph hs x.val x.property)

def deRhamRightCohomologyProjection : C.Edom s p →L[ℂ] C.Edom s p :=
  let ℓ := C.deRhamAugmentationCoefficient (s := s) (p := p)
  (ContinuousLinearMap.toSpanSingleton ℂ ⟨(C.oneW hs,0),C.one_mem_Edom hs⟩).comp
    ((ℓ.comp (ContinuousLinearMap.fst ℂ _ _)).comp (C.Edom s p).subtypeL)

theorem deRhamRightContraction_val (x : C.Edom s p) :
    (C.deRhamRightContraction hs x).val =
      (C.deRhamHomotopyRight x.val.1,x.val.1-C.deRhamHomotopyRight x.val.2 -
        C.deRhamAugmentationCoefficient x.val.1 • C.oneW hs) := rfl

theorem deRhamRightCohomologyProjection_val (x : C.Edom s p) :
    (C.deRhamRightCohomologyProjection hs x).val =
      (C.deRhamAugmentationCoefficient x.val.1 • C.oneW hs,0) := by
  change C.deRhamAugmentationCoefficient x.val.1 • (C.oneW hs,(0 : C.wLp s p)) = _
  rw [Prod.smul_mk,smul_zero]

private theorem contractionIdentity {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : Submodule ℂ (X × X)} (j : X →L[ℂ] X) (ℓ : X →L[ℂ] ℂ) (p₀ : X)
    (D₁ J P : D →L[ℂ] D) (hd : ∀ x : D, (D₁ x).val = (x.val.2,0))
    (hj : ∀ x : D, (J x).val = (j x.val.1,x.val.1 - j x.val.2 - ℓ x.val.1 • p₀))
    (hp : ∀ x : D, (P x).val = (ℓ x.val.1 • p₀,0)) (hℓ : ∀ x : D, ℓ x.val.2 = 0) :
    D₁ * J + J * D₁ = 1 - P := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  simp only [mul_apply_eq_comp, _root_.add_apply, Submodule.coe_add,
    _root_.sub_apply, Submodule.coe_sub, _root_.one_apply_eq_self, hd, hj, hp, j.map_zero, hℓ,
    zero_smul, sub_zero]
  apply Prod.ext
  · change x.val.1 - j x.val.2 - ℓ x.val.1 • p₀ + j x.val.2 = x.val.1 - ℓ x.val.1 • p₀
    abel
  · change 0 + x.val.2 = x.val.2 - 0
    rw [zero_add, sub_zero]

theorem deRhamRightContraction_identity :
    let D := graphDifferential (C.Edom s p) (fun _ hx => C.mem_Edom_d hx)
    D*C.deRhamRightContraction hs + C.deRhamRightContraction hs*D =
      1-C.deRhamRightCohomologyProjection hs := by
  dsimp only
  exact contractionIdentity (D := C.Edom s p) C.deRhamHomotopyRight
    C.deRhamAugmentationCoefficient (C.oneW hs) _ _ _ (graphDifferential_val _ _)
    (C.deRhamRightContraction_val hs) (C.deRhamRightCohomologyProjection_val hs)
    (fun x => C.deRhamCoefficient_graph hs x.property)

def thetaRightContraction {t a : ℝ} (h : s=t+a) :
    C.Edom t p →L[ℂ] C.Edom t p :=
  let e := C.thetaDerivGraphEquiv (p := p) a h
  e.symm.toContinuousLinearMap.comp ((C.deRhamRightContraction hs).comp e.toContinuousLinearMap)

end Bost.Lafforgue.Chart
