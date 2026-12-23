module

public import Bost.KK.Associativity.TwoNormalizers
public import Bost.KK.Associativity.CreationIdeal
public import Bost.LocallyCompact.KasparovEquivariantSeparableSelection

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β) [E.StronglyContinuous]

local notation "M" => E.hilbert
local notation "D" => HilbertModule.adjointable (M)
local notation "N" => EquivariantHilbertModule.NormContinuousEndomorphismAlgebra E
local notation "J" => HilbertModule.compactClosedStarIdeal (M)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "η" => E.normContinuousEndomorphismAction
local notation "ι" => E.normContinuousEndomorphismsInclusion

local instance selectDOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance selectDStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _

private theorem mem_normalizer_comap {P Q : Type*} [CStarAlgebra P] [CStarAlgebra Q]
    (K : ClosedRightIdeal Q) (f : P →⋆ₐ[ℂ] Q) (x : P) (h : f x ∈ K.normalizer) :
    x ∈ (K.comap f).normalizer := by
  refine ⟨?_, ?_⟩
  · intro y hy
    change f (x * y) ∈ K.submodule
    rw [map_mul]
    exact h.1 _ hy
  · intro y hy
    change f (star x * y) ∈ K.submodule
    rw [map_mul, map_star]
    exact h.2 _ hy

private theorem select_on_normalizers (μ : Measure G) [IsHaarMeasure μ]
    [SeparableSpace E.hilbert.V] {P : Type*} [CStarAlgebra P]
    (α : IsometricAction ℂ G P) [α.PreservesStar] [α.StronglyContinuous]
    (j : P →⋆ₐ[ℂ] D) (hj : ∀ g x, j (α g x) = E.translate g (j x))
    (K L : ClosedRightIdeal P)
    (hK : ∀ g x, x ∈ K.submodule → α g x ∈ K.submodule)
    (hL : ∀ g x, x ∈ L.submodule → α g x ∈ L.submodule)
    (F V S : Set D) (hF : IsSeparable F) (hV : IsSeparable V) (hS : IsSeparable S)
    (hFn : F.Nonempty) (hVn : V.Nonempty) (hSn : S.Nonempty)
    (u : F → P) (v : V → P) (hu : Continuous u) (hv : Continuous v)
    (hju : ∀ x, j (u x) = x.val) (hjv : ∀ x, j (v x) = x.val)
    (huK : ∀ x, u x ∈ K.submodule ∧ star (u x) ∈ K.submodule)
    (huL : ∀ x, u x ∈ L.normalizer)
    (hvKL : ∀ x, v x ∈ K.normalizer ∧ v x ∈ L.normalizer)
    (hSx : ∀ x : P, star x ∈ K.submodule → ∀ z ∈ S, j x*z ∈ (M).compactIdeal)
    (hSC : ∀ x ∈ S, x ∈ E.normContinuousEndomorphisms) :
    ∃ m n : D, 0 ≤ m ∧ 0 ≤ n ∧ m+n=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g n) ∧
      (∀ g, E.translate g m-m ∈ (M).compactIdeal ∧ E.translate g n-n ∈ (M).compactIdeal) ∧
      (∀ x ∈ F, m*x ∈ (M).compactIdeal) ∧ (∀ x ∈ S, n*x ∈ (M).compactIdeal) ∧
      (∀ x ∈ V, n*x-x*n ∈ (M).compactIdeal) := by
  let W := commonNormalizer K L
  let ξ := commonNormalizerAction K L α hK hL
  let f := j.comp W.subtype
  let I := commonNormalizerIdeal K L
  let : PartialOrder W := CStarAlgebra.spectralOrder _
  let : StarOrderedRing W := CStarAlgebra.spectralOrderedRing _
  let liftF (x : F) : W :=
    ⟨u x, ⟨K.normalizes_of_mem (huK x).1,K.normalizes_of_mem (huK x).2⟩,huL x⟩
  let liftV (x : V) : W := ⟨v x,hvKL x⟩
  let F' := Set.range liftF
  let V' := Set.range liftV
  have hF' : IsSeparable F' := by
    let : SeparableSpace F := hF.separableSpace
    exact isSeparable_range (hu.subtype_mk _)
  have hV' : IsSeparable V' := by
    let : SeparableSpace V := hV.separableSpace
    exact isSeparable_range (hv.subtype_mk _)
  have hF'' : F'.Nonempty := ⟨_,Set.mem_range_self (⟨hFn.choose,hFn.choose_spec⟩ : F)⟩
  have hV'' : V'.Nonempty := ⟨_,Set.mem_range_self (⟨hVn.choose,hVn.choose_spec⟩ : V)⟩
  have hI (g : G) (x : W) (hx : x ∈ I.ideal) : ξ g x ∈ I.ideal :=
    commonNormalizerIdeal_invariant K L α hK hL g x hx
  have hFx (x : W) (hx : x ∈ F') : x ∈ I.ideal := by
    obtain ⟨x,rfl⟩ := hx
    exact (mem_commonNormalizerIdeal K L _).mpr (huK x)
  have hAnn (x : W) (hx : x ∈ I.ideal) (z : D) (hz : z ∈ S) : f x*z ∈ (M).compactIdeal :=
    hSx x.val ((mem_commonNormalizerIdeal K L x).mp hx).2 z hz
  obtain ⟨n,m,hn,hm,hSum,hnC,hmC,hEq,hA,hB,hCom⟩ :=
    E.exists_haarTechnicalPartitionOn μ ξ f (fun g x => hj g x.val) I hI F' V' S hF' hV' hS hF'' hV'' hSn
      hFx hAnn hSC
  refine ⟨m,n,hm,hn,(add_comm _ _).trans hSum,hmC,hnC,fun g => (hEq g).symm,?_,hB,?_⟩
  · intro x hx
    have h := hA (liftF ⟨x,hx⟩) (Set.mem_range_self (⟨x,hx⟩ : F))
    change m * j (u ⟨x, hx⟩) ∈ (M).compactIdeal at h
    rw [hju] at h
    exact h
  · intro x hx
    have h := hCom (liftV ⟨x,hx⟩) (Set.mem_range_self (⟨x,hx⟩ : V))
    change n * j (v ⟨x, hx⟩) - j (v ⟨x, hx⟩) * n ∈ (M).compactIdeal at h
    rw [hjv] at h
    exact h

theorem exists_twoIdealWeights (μ : Measure G) [IsHaarMeasure μ] [hSep : SeparableSpace E.hilbert.V] (K L : ClosedRightIdeal (J).Quotient)
    (hK : ∀ g (x : N), (q) ((ι) x) ∈ K.submodule → (q) ((ι) ((η) g x)) ∈ K.submodule)
    (hL : ∀ g (x : N), (q) ((ι) x) ∈ L.submodule → (q) ((ι) ((η) g x)) ∈ L.submodule)
    (F V S : Set D) (hF : IsSeparable F) (hV : IsSeparable V) (hS : IsSeparable S)
    (hFn : F.Nonempty) (hVn : V.Nonempty) (hSn : S.Nonempty)
    (hFC : ∀ x ∈ F, x ∈ E.normContinuousEndomorphisms)
    (hVC : ∀ x ∈ V, x ∈ E.normContinuousEndomorphisms)
    (hSC : ∀ x ∈ S, x ∈ E.normContinuousEndomorphisms)
    (hFJ : ∀ x ∈ F, (q) x ∈ K.submodule ∧ star ((q) x) ∈ K.submodule)
    (hFNorm : ∀ x ∈ F, (q) x ∈ L.normalizer)
    (hVNorm : ∀ x ∈ V, (q) x ∈ K.normalizer ∧ (q) x ∈ L.normalizer)
    (hSAnn : ∀ x ∈ S, ∀ y ∈ K.submodule, star ((q) x)*y=0) :
    ∃ m n : D, 0 ≤ m ∧ 0 ≤ n ∧ m+n=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g n) ∧
      (∀ g, E.translate g m-m ∈ (M).compactIdeal ∧ E.translate g n-n ∈ (M).compactIdeal) ∧
      (∀ x ∈ F, m*x ∈ (M).compactIdeal) ∧ (∀ x ∈ S, n*x ∈ (M).compactIdeal) ∧
      (∀ x ∈ V, n*x-x*n ∈ (M).compactIdeal) := by
  let : SeparableSpace E.hilbert.V := hSep
  let K' := K.comap ((q).comp (ι))
  let L' := L.comap ((q).comp (ι))
  have hK' (g : G) (x : N) (hx : x ∈ K'.submodule) : (η) g x ∈ K'.submodule := hK g x hx
  have hL' (g : G) (x : N) (hx : x ∈ L'.submodule) : (η) g x ∈ L'.submodule := hL g x hx
  let u (x : F) : N := E.mkNormContinuousEndomorphism x.val (hFC _ x.property)
  let v (x : V) : N := E.mkNormContinuousEndomorphism x.val (hVC _ x.property)
  have hu : Continuous u := continuous_subtype_val.subtype_mk (fun x : F => hFC x.val x.property)
  have hv : Continuous v := continuous_subtype_val.subtype_mk (fun x : V => hVC x.val x.property)
  refine select_on_normalizers E μ (η) (ι) (fun _ _ => rfl) K' L' hK' hL'
    F V S hF hV hS hFn hVn hSn u v hu hv (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ hSC
  · intro x
    refine ⟨(hFJ _ x.property).1, ?_⟩
    change (q) (star x.val) ∈ K.submodule
    rw [map_star]
    exact (hFJ _ x.property).2
  · intro x
    exact mem_normalizer_comap L ((q).comp (ι)) (u x) (hFNorm _ x.property)
  · intro x
    exact ⟨mem_normalizer_comap K ((q).comp (ι)) (v x) (hVNorm _ x.property).1,
      mem_normalizer_comap L ((q).comp (ι)) (v x) (hVNorm _ x.property).2⟩
  · intro x hx z hz
    have hx' : star ((q) ((ι) x)) ∈ K.submodule := by
      change (q) (star ((ι) x)) ∈ K.submodule at hx
      simpa only [map_star] using hx
    apply (J).quotientStarHom_eq_zero.mp
    simpa only [map_mul,map_star,star_mul,star_star,star_zero] using congrArg star (hSAnn z hz _ hx')

end Bost.KK.Associativity
