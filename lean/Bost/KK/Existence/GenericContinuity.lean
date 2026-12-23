module

public import Bost.KK.Existence.GenericPartition

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G A B C C' I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  {γ' : IsometricAction ℂ G C'}
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous]
  (d : KasparovCycle α β) (E₀ : EquivariantHilbertModule γ) (EC₀ : EquivariantHilbertModule γ')


local notation "M" => d.E.hilbert
local notation "T" => E₀.hilbert
local notation "E" => E₀
local notation "D" => HilbertModule.adjointable (T)
local notation "EC" => EC₀
local notation "DC" => HilbertModule.adjointable (EquivariantHilbertModule.hilbert (EC))
local notation "J" => HilbertModule.compactClosedStarIdeal (EquivariantHilbertModule.hilbert (EC))
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
variable (amp₀ : d.E.hilbert.adjointable →⋆ₐ[𝕜] E₀.hilbert.adjointable)
local notation "amp" => amp₀
local notation "P" => (amp) d.operator
local notation "π" => fun a => (amp) (repAdj d a)
variable (H : ComplexificationData E₀ EC₀)
variable (Γ₀ : E₀.hilbert.adjointable)
local notation "Γ" => Γ₀
local notation "Cplx" => H.toComplex
local notation "Re" => H.toReal
local notation "τ" => EquivariantHilbertModule.conjugationStarAlgHom (EC)
local notation "ΓC" => (Cplx) (Γ)
local notation "PC" => (Cplx) (P)
local notation "πC" => fun a => (Cplx) ((π) a)
local notation "ampC" => fun S => (Cplx) ((amp) S)

attribute [local instance] cfDataReal cfDataRing cfDataStarSymbol cfDataTopology cfDataAlgebra cfDataDStar
  cfDataComplexReal cfDataComplexRing cfDataComplexNonUnitalRing cfDataComplexStarRing cfDataComplexStarSymbol
  cfDataComplexTopology cfDataComplexAlgebra cfDataComplexModule cfDataComplexSMulComm cfDataComplexTower
  cfDataComplexTopologicalRing cfDataComplexContinuousStar cfDataOrder cfDataStarOrder
local instance genericContinuity_quotientCStar : CStarAlgebra (J).Quotient := OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (J)


open Bost.Analytic

variable (Q : I → E₀.hilbert.adjointable)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [PartialOrder C'] [StarOrderedRing C'] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] in
theorem continuous_genericProduct_of_partition (i₀ : I) (hΓEq : ∀ g, (E).translate g (Γ)=(Γ))
    (hPC : Continuous fun g : G => (E).translate g (P))
    (hQO : ∀ i, Continuous fun g : G => (E).translate g (Q i))
    (m n : D) (hmC : Continuous fun g : G => (E).translate g m) (hnC : Continuous fun g : G => (E).translate g n)
    (v : genericComplexProductPartition d E₀ EC₀ amp₀ H Γ₀ (Q i₀))
    (hvm : v.m=gradingEvenPart ((Cplx) (Γ)) ((Cplx) m))
    (hvn : v.n=gradingEvenPart ((Cplx) (Γ)) ((Cplx) n))
    (F : D) (hF : (Cplx) F=v.operator) :
    Continuous fun g : G => (E).translate g F := by
  have hΓC (g : G) : (τ) g ((Cplx) (Γ))=(Cplx) (Γ) := by
    change (EC).translate g ((Cplx) (Γ))=_
    rw [← H.complex_translate,hΓEq]
  have hOrbit (x : D) (hx : Continuous fun g : G => (E).translate g x) :
      Continuous fun g : G => (τ) g ((Cplx) x) :=
    (H.continuous_complex.comp hx).congr (fun g => H.complex_translate g x)
  have hEven (x : D) (hx : Continuous fun g : G => (E).translate g x) :
      Continuous fun g : G => (τ) g (gradingEvenPart ((Cplx) (Γ)) ((Cplx) x)) := by
    have h := hOrbit x hx
    have hg : Continuous fun g : G => (Cplx) (Γ)*(τ) g ((Cplx) x)*(Cplx) (Γ) := (continuous_const.mul h).mul continuous_const
    exact ((h.add hg).const_smul (1/2 : ℝ)).congr fun g => by
      change gradingEvenPart ((Cplx) (Γ)) ((τ) g ((Cplx) x))=(τ) g (gradingEvenPart ((Cplx) (Γ)) ((Cplx) x))
      rw [map_gradingEvenPart,hΓC]
  have hVm : Continuous fun g : G => (τ) g v.m := hvm.symm ▸ hEven m hmC
  have hVn : Continuous fun g : G => (τ) g v.n := hvn.symm ▸ hEven n hnC
  have hFC := v.continuous_operator_orbit (τ) hVm hVn (hOrbit (P) hPC) (hOrbit (Q i₀) (hQO i₀))
  have hFO : Continuous fun g : G => (E).translate g F := by
    have h := (H.continuous_real).comp hFC
    refine h.congr (fun g => ?_)
    change (Re) ((EC).translate g v.operator)=(E).translate g F
    rw [← hF,H.real_translate,H.real_complex]
  exact hFO

end Bost.Analytic.KasparovCycle
