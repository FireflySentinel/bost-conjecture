module

public import Bost.Analytic.NonUnitalKDirectedLimit
public import Bost.Analytic.NonUnitalKFinitePi
public import Bost.Analytic.AdditiveCoordinateSum

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup

open scoped Classical DirectSum

namespace Bost.Analytic.NonUnitalKExhaustion


private theorem twoZero {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (hf : Function.Injective f) (hg : Function.Injective g)
    (x : U) (h : g (f x) = 0) : x = 0 :=
  hf ((hg (h.trans (map_zero g).symm)).trans (map_zero f).symm)

private theorem zeroOfFinitePi {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] (j : ℤ) {J : Type*} [Fintype J] (V : J → Type*)
    [∀ i, NonUnitalNormedRing (V i)] [∀ i, NormedSpace 𝕜 (V i)] [∀ i, CompleteSpace (V i)]
    [∀ i, IsScalarTower 𝕜 (V i) (V i)] [∀ i, SMulCommClass 𝕜 (V i) (V i)]
    {C : Type*} [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
    (g : C →ₙₐ[𝕜] (∀ i, V i)) (hg : Topology.IsEmbedding g) (hs : Function.Surjective g)
    (y : NonUnitalK 𝕜 (I := C) j)
    (hy : ∀ i, nonUnitalKPiCoordinates (𝕜 := 𝕜) j V
      (nonUnitalKComparisonMap g hg.continuous j y) i = 0) : y = 0 := by
  have he := nonUnitalKComparisonMap_bijective g hg hs hg.continuous j
  have hq := nonUnitalKPiCoordinates_bijective (𝕜 := 𝕜) j V
  exact twoZero _ _ he.injective hq.injective y (funext hy)

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] {ι : Type*}
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {E : Finset ι → Type*} [∀ x, NonUnitalNormedRing (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [∀ x, IsScalarTower 𝕜 (E x) (E x)] [∀ x, SMulCommClass 𝕜 (E x) (E x)]
    {B : ι → Type*} [∀ x, NonUnitalNormedRing (B x)] [∀ x, NormedSpace 𝕜 (B x)]
    [∀ x, IsScalarTower 𝕜 (B x) (B x)] [∀ x, SMulCommClass 𝕜 (B x) (B x)]
    (D : NonUnitalKExhaustion 𝕜 (Finset ι) A E)
    (p : ∀ i, A →ₙₐ[𝕜] B i) (hp : ∀ i, Continuous (p i))

variable [CompleteSpace A] [∀ s, CompleteSpace (E s)]

include D in
theorem coordinateSupport (hz : ∀ s i, i ∉ s → ∀ x : E s, p i (D.embed s x) = 0)
    (j : ℤ) (x : NonUnitalK 𝕜 (I := A) j) :
    ∃ s : Finset ι, ∀ i ∉ s, nonUnitalKComparisonMap (p i) (hp i) j x = 0 := by
  obtain ⟨s,y,rfl⟩ := D.exists_toAmbient_eq j x
  refine ⟨s, fun i hi => ?_⟩
  let f := D.embed s
  let g := p i
  have hf := (D.isEmbedding s).continuous
  have hg := hp i
  have h : g.comp f = 0 := NonUnitalAlgHom.ext (hz s i hi)
  exact DFunLike.congr_fun ((nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    ((nonUnitalKComparisonMap_congr j h (hg.comp hf) continuous_const).trans (nonUnitalKComparisonMap_zero j))) y

variable (P : ∀ s : Finset ι, E s →ₙₐ[𝕜] (∀ i : ↥s, B i.val))
    (hP : ∀ s, Topology.IsEmbedding (P s)) (hs : ∀ s, Function.Surjective (P s))
    (he : ∀ (s : Finset ι) (i : ↥s) (x : E s), P s x i = p i.val (D.embed s x))

omit [CompleteSpace A] [∀ s, CompleteSpace (E s)] in
include he in
theorem stageCoordinate (j : ℤ) (s : Finset ι) (i : ↥s)
    (y : NonUnitalK 𝕜 (I := E s) j) :
    nonUnitalKPiCoordinates (𝕜 := 𝕜) j (fun k : ↥s => B k.val)
        (nonUnitalKComparisonMap (P s) (hP s).continuous j y) i =
      nonUnitalKComparisonMap (p i.val) (hp i.val) j (D.toAmbient j s y) := by
  let f := D.embed s
  let g := p i.val
  let p := P s
  let q := nonUnitalPiEval (𝕜 := 𝕜) (fun k : ↥s => B k.val) i
  have hf := (D.isEmbedding s).continuous
  have hg := hp i.val
  have hp := (hP s).continuous
  have hq : Continuous q := continuous_apply i
  have he : q.comp p = g.comp f := NonUnitalAlgHom.ext (he s i)
  have hh := DFunLike.congr_fun ((nonUnitalKComparisonMap_comp j p q hp hq (hq.comp hp)).symm.trans
    ((nonUnitalKComparisonMap_congr j he (hq.comp hp) (hg.comp hf)).trans
      (nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)))) y
  exact hh

variable [NeZero (BottData.c 𝕜)] [∀ i, CompleteSpace (B i)]

include hs he hP in
theorem zeroOfCoordinates (j : ℤ) (x : NonUnitalK 𝕜 (I := A) j)
    (hx : ∀ i, nonUnitalKComparisonMap (p i) (hp i) j x = 0) : x = 0 := by
  obtain ⟨s,y,rfl⟩ := D.exists_toAmbient_eq j x
  have hy : y = 0 := by
    refine zeroOfFinitePi j (fun i : ↥s => B i.val) (P s) (hP s) (hs s) y ?_
    intro i
    have ha := D.stageCoordinate p hp P hP he j s i y
    have hb := ha.trans (hx i.val)
    exact hb
  rw [hy, map_zero]

end Bost.Analytic.NonUnitalKExhaustion
