module

public import Bost.KK.Existence.RealOperators
public import Bost.LocallyCompact.KasparovEquivariantSeparableSelection

@[expose] public noncomputable section

namespace Bost.KK.Existence.ComplexModule

open Analytic Statement MeasureTheory MeasureTheory.Measure TopologicalSpace ComplexCycle

variable {G B B' R₀ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B] [StarModule ℝ B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [Fact (IsCStar ℝ B)]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [CStarAlgebra R₀] [PartialOrder R₀] [StarOrderedRing R₀]
  {β : IsometricAction ℝ G B} [β.PreservesStar] (E : EquivariantHilbertModule β) [E.StronglyContinuous]
  [SeparableSpace E.hilbert.V] (R : RealForm B B') (μ : Measure G) [IsHaarMeasure μ]
  (ξ : IsometricAction ℂ G R₀) [ξ.PreservesStar] [ξ.StronglyContinuous]

local notation "HM" => E.hilbert
local notation "D" => E.hilbert.adjointable
local notation "EC" => equivariant R E
local notation "DC" => HilbertModule.adjointable (module R E.hilbert)
local notation "K" => E.hilbert.compactOperators
local notation "J" => HilbertModule.compactIdeal (module R E.hilbert)
local notation "C" => complexifyAdj R E.hilbert
local notation "Re" => reAdjointable R E.hilbert

local instance realPartitionOrder : PartialOrder DC := CStarAlgebra.spectralOrder _
local instance realPartitionStarOrder : StarOrderedRing DC := CStarAlgebra.spectralOrderedRing _


include μ in
theorem exists_realTechnicalPartitionOn (φ : R₀ →⋆ₐ[ℂ] DC)
    (hφ : ∀ g x, φ (ξ g x)=(EC).translate g (φ x)) (I : OAI.Pureness.ClosedStarIdeal R₀)
    (hI : ∀ g x, x ∈ I.ideal → ξ g x ∈ I.ideal) (F T : Set R₀) (S : Set DC)
    (hF : IsSeparable F) (hT : IsSeparable T) (hS : IsSeparable S)
    (hFn : F.Nonempty) (hTn : T.Nonempty) (hSn : S.Nonempty)
    (hA : ∀ x ∈ F, x ∈ I.ideal) (hB : ∀ x ∈ I.ideal, ∀ z ∈ S, φ x*z ∈ J)
    (hBC : ∀ z ∈ S, z ∈ (EC).normContinuousEndomorphisms) :
    ∃ m n : D, RealCStar.IsPos m ∧ RealCStar.IsPos n ∧ m+n=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g n) ∧
      (∀ g, (E.translate g m-m).val ∈ K ∧ (E.translate g n-n).val ∈ K) ∧
      (∀ a : D, (∃ x ∈ F, φ x=C a) → (n*a).val ∈ K) ∧
      (∀ b : D, C b ∈ S → (m*b).val ∈ K) ∧
      (∀ d : D, (∃ x ∈ T, φ x=C d) → (m*d-d*m).val ∈ K) := by
  letI : (EC).StronglyContinuous := ⟨ComplexCycle.continuous_orbit R E⟩
  letI : SeparableSpace (module R HM).V :=
    (pairEmbed_surjective R HM).denseRange.separableSpace (pairEmbed R HM).continuous
  letI : SeparableSpace (EC).hilbert.V := inferInstanceAs (SeparableSpace (module R HM).V)
  obtain ⟨mC,nC,hm,hn,hSum,hmC,hnC,hEq,hA',hB',hC'⟩ :=
    (EC).exists_haarTechnicalPartitionOn μ ξ φ hφ I hI F T S hF hT hS hFn hTn hSn hA hB hBC
  let L := reAdjointableL R HM
  let m := Re mC
  let n := Re nC
  have hm' : RealCStar.IsPos m := reAdjointable_pos R HM mC hm
  have hn' : RealCStar.IsPos n := reAdjointable_pos R HM nC hn
  have hsum : m+n=1 := (map_add L mC nC).symm.trans ((congrArg L hSum).trans (reAdjointable_one R HM))
  have hmCont : Continuous fun g : G => E.translate g m :=
    (L.continuous.comp hmC).congr fun g => reAdjointable_translate R E g mC
  have hnCont : Continuous fun g : G => E.translate g n :=
    (L.continuous.comp hnC).congr fun g => reAdjointable_translate R E g nC
  refine ⟨m,n,hm',hn',hsum,hmCont,hnCont,?_,?_,?_,?_⟩
  · intro g
    have h (a : DC) (ha : (EC).translate g a-a ∈ J) : (E.translate g (Re a)-Re a).val ∈ K := by
      have hc := reAdjointable_mem_compact R HM (((EC).hilbert.mem_compactIdeal _).mp ha)
      have he : Re ((EC).translate g a-a)=E.translate g (Re a)-Re a := by
        change L ((EC).translate g a-a)=_
        rw [map_sub]
        exact congrArg (·-Re a) (reAdjointable_translate R E g a)
      rwa [he] at hc
    exact ⟨h mC (hEq g).1,h nC (hEq g).2⟩
  · rintro a ⟨x,hx,hx'⟩
    have h := hA' x hx
    rw [hx'] at h
    have hc := reAdjointable_mem_compact R HM (((EC).hilbert.mem_compactIdeal _).mp h)
    rwa [reAdjointable_mul_right] at hc
  · intro b hb
    have h := hB' (C b) hb
    have hc := reAdjointable_mem_compact R HM (((EC).hilbert.mem_compactIdeal _).mp h)
    rwa [reAdjointable_mul_right] at hc
  · rintro d ⟨x,hx,hx'⟩
    have h := hC' x hx
    rw [hx'] at h
    have hc := reAdjointable_mem_compact R HM (((EC).hilbert.mem_compactIdeal _).mp h)
    have he : Re (mC*C d-C d*mC)=m*d-d*m := by
      change L (mC*C d-C d*mC)=_
      rw [map_sub]
      exact congrArg₂ (·-·) (reAdjointable_mul_right R HM mC d) (reAdjointable_mul_left R HM d mC)
    rwa [he] at hc

end Bost.KK.Existence.ComplexModule
