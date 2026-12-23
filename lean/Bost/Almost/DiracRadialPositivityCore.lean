module

public import Bost.Almost.DiracAnticommutatorPositive
public import Bost.Almost.DiracPhasePositive
public import Bost.Almost.UntwistedDirac

@[expose] public noncomputable section

open Set LinearPMap ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    {P Z : E →L[ℂ] E} (hP : IsSelfAdjoint P)
    (hDom : ∀ x ∈ T.domain, P x ∈ T.domain)
    (hZ : ∀ x ∈ T.domain, tot T (P x)+P (tot T x)=Z x)

include hT hDom hZ hP in
theorem anticommutator_bounded_selfAdjoint : IsSelfAdjoint Z := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪Z u,v⟫_ℂ=⟪u,Z v⟫_ℂ
  have hDense : DenseRange ((↑) : T.domain → E) := denseRange_subtype_val.mpr hT.dense_domain
  refine hDense.induction_on₂ (p:=fun u v => ⟪Z u,v⟫_ℂ=⟪u,Z v⟫_ℂ) ?_ (fun x y => ?_) u v
  · exact isClosed_eq ((Z.continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner (Z.continuous.comp continuous_snd))
  · rw [← hZ x x.property,← hZ y y.property,inner_add_left,inner_add_right,
      sa_inner hT (hDom x x.property) y.property,sa_inner' hP,
      sa_inner' hP,sa_inner hT x.property (hDom y y.property),add_comm]

variable {T₀ T₁ : E →ₗ.[ℂ] E}
  (h₀ : IsSelfAdjoint T₀) (h₁ : IsSelfAdjoint T₁) (P Z : E →L[ℂ] E)
  (t : ℝ) (hDomain : ∀ x, x ∈ T₀.domain ↔ x ∈ T₁.domain)
  (hPert : ∀ x ∈ T₀.domain, tot T₁ x=tot T₀ x+(t:ℂ) • P x)
  (hPDom : ∀ x ∈ T₀.domain, P x ∈ T₀.domain)
  (hAZ : ∀ x ∈ T₀.domain, tot T₀ (P x)+P (tot T₀ x)=Z x)

omit [CompleteSpace E] in
include hDomain hPert hPDom hAZ in
theorem twisted_anticommutator :
    ∀ x ∈ T₁.domain,
      P x ∈ T₁.domain ∧ tot T₁ (P x)+P (tot T₁ x)=(Z+((2*t:ℝ):ℂ) • (P*P)) x := by
  intro x hx
  have hx₀ := (hDomain x).mpr hx
  have hxP := hPDom x hx₀
  refine ⟨(hDomain (P x)).mp hxP,?_⟩
  rw [hPert x hx₀,hPert _ hxP,P.map_add,P.map_smul,_root_.add_apply,_root_.smul_apply,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change tot T₀ (P x)+(t:ℂ) • P (P x)+(P (tot T₀ x)+(t:ℂ) • P (P x)) =
    Z x+(2*(t:ℂ)) • P (P x)
  rw [two_mul,add_smul,← hAZ x hx₀]
  abel

include hDomain hPert hPDom hAZ in
theorem twisted_phase_anticommutator_positive
    [FiniteDimensional ℂ (pker T₁)] (hgap : ‖res h₁-kernelProjection h₁‖ < 1)
    (hSA : IsSelfAdjoint P) (K : E →L[ℂ] E) (hK : IsCompactOperator (K*res h₁))
    (hPositive : (Z+((2*t:ℝ):ℂ) • (P*P)+K).IsPositive) :
    ∃ L : E →L[ℂ] E, IsCompactOperator L ∧ (phase h₁*P+P*phase h₁+L).IsPositive :=
  phase_anticommutator_positive_mod_compact h₁ hgap P hSA
    (btr_anticommutator_positive_mod_compact h₁
      (fun x hx => (twisted_anticommutator P Z t hDomain hPert hPDom hAZ x hx).1)
      (fun x hx => (twisted_anticommutator P Z t hDomain hPert hPDom hAZ x hx).2) K hK hPositive)

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "L2" => Lp (Lam V) 2 C.vol
local instance radialPositivityCoreExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance radialPositivityCoreInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance radialPositivityCoreComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem twistedDirac_to_unweighted (x : L2) (hx : x ∈ (C.twistedDirac hs).domain) :
    x ∈ (C.unweightedDirac hs).domain := by
  let A : L2 →L[ℂ] L2 := C.unweightedDiracPerturbation (s:=s)
  have h (x y : L2) : (x,y) ∈ (C.unweightedExteriorDerivative hs).graph ↔
      (x,y-(-A) x) ∈ (C.twistedExteriorDerivative hs).graph := by
    have hh := C.twistedExteriorDerivative_graph_iff hs x (y-(-A) x)
    change _ ↔ (x,y-(-A) x) ∈ (C.twistedExteriorDerivative hs).graph
    rw [hh,_root_.neg_apply,sub_neg_eq_add,add_sub_cancel_right]
  have hh := @Dirac.dirac_bounded_perturbation L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.twistedExteriorDerivative hs) (C.unweightedExteriorDerivative hs) (-A)
    (C.twistedExteriorDerivative_dense hs) (C.unweightedExteriorDerivative_dense hs) h x hx
  exact hh.1

theorem twistedDirac_domain_iff_unweighted (x : L2) :
    x ∈ (C.unweightedDirac hs).domain ↔ x ∈ (C.twistedDirac hs).domain :=
  ⟨fun hx => (C.unweightedDirac_to_twisted hs x hx).1,fun hx => C.twistedDirac_to_unweighted hs x hx⟩

end Bost.Lafforgue.Chart
