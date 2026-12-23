module

public import Bost.Analytic.NonUnitalKCoordinateSum

@[expose] public noncomputable section

open scoped Classical DirectSum

namespace Bost.Analytic.NonUnitalKExhaustion


private theorem comparison_apply_id
    {𝕜 : Type} {A B : Type*} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (j : ℤ) (f : A →ₙₐ[𝕜] B) (g : B →ₙₐ[𝕜] A)
    (hf : Continuous f) (hg : Continuous g) (h : g.comp f = NonUnitalAlgHom.id 𝕜 _) :
    ∀ x, nonUnitalKComparisonMap g hg j (nonUnitalKComparisonMap f hf j x) = x :=
  DFunLike.congr_fun ((nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    ((nonUnitalKComparisonMap_congr j h (hg.comp hf) continuous_id).trans
      (nonUnitalKComparisonMap_id j continuous_id)))

private theorem comparison_apply_zero
    {𝕜 : Type} {A B C : Type*} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
    (j : ℤ) (f : A →ₙₐ[𝕜] B) (g : B →ₙₐ[𝕜] C)
    (hf : Continuous f) (hg : Continuous g) (h : g.comp f = 0) :
    ∀ x, nonUnitalKComparisonMap g hg j (nonUnitalKComparisonMap f hf j x) = 0 :=
  DFunLike.congr_fun ((nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    ((nonUnitalKComparisonMap_congr j h (hg.comp hf) continuous_const).trans
      (nonUnitalKComparisonMap_zero j)))

private theorem directSum_bijective_of_coordinates {ι A : Type*} {B : ι → Type*}
    [AddCommGroup A] [∀ i, AddCommGroup (B i)]
    (a : ∀ i, A →+ B i) (b : ∀ i, B i →+ A)
    (h : ∀ x, ∃ s : Finset ι, ∀ i ∉ s, a i x = 0)
    (hac : ∀ i x, a i (b i x) = x)
    (hab : ∀ {i k}, k ≠ i → ∀ x, a k (b i x) = 0)
    (hz : ∀ x, (∀ i, a i x = 0) → x = 0) :
    Function.Bijective (DirectSum.toAddMonoid b) := by
  let c := finitelySupportedCoordinates a h
  let d := DirectSum.toAddMonoid b
  have hleft : Function.LeftInverse c d := fun x =>
    DFunLike.congr_fun (finitelySupportedCoordinates_comp_toAddMonoid a h b hac hab) x
  have hinj : Function.Injective c := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    exact hz x (fun i => (finitelySupportedCoordinates_apply a h x i).symm.trans
      (congrArg (fun y : ⨁ k, B k => y i) hx))
  exact ⟨hleft.injective, fun x => ⟨c x, hinj (hleft (c x))⟩⟩

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {ι : Type*} {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    {E : Finset ι → Type*} [∀ s, NonUnitalNormedRing (E s)] [∀ s, NormedSpace 𝕜 (E s)]
    [∀ s, IsScalarTower 𝕜 (E s) (E s)] [∀ s, SMulCommClass 𝕜 (E s) (E s)] [∀ s, CompleteSpace (E s)]
    {B : ι → Type*} [∀ i, NonUnitalNormedRing (B i)] [∀ i, NormedSpace 𝕜 (B i)]
    [∀ i, IsScalarTower 𝕜 (B i) (B i)] [∀ i, SMulCommClass 𝕜 (B i) (B i)] [∀ i, CompleteSpace (B i)]

theorem directSum_inclusion_bijective (D : NonUnitalKExhaustion 𝕜 (Finset ι) A E)
    (p : ∀ i, A →ₙₐ[𝕜] B i) (hp : ∀ i, Continuous (p i))
    (q : ∀ i, B i →ₙₐ[𝕜] A) (hq : ∀ i, Continuous (q i))
    (hdiag : ∀ i x, p i (q i x) = x)
    (hoff : ∀ {i k}, k ≠ i → ∀ x, p k (q i x) = 0)
    (hz : ∀ s i, i ∉ s → ∀ x : E s, p i (D.embed s x) = 0)
    (P : ∀ s : Finset ι, E s →ₙₐ[𝕜] (∀ i : ↥s, B i.val))
    (hP : ∀ s, Topology.IsEmbedding (P s)) (hs : ∀ s, Function.Surjective (P s))
    (he : ∀ (s : Finset ι) (i : ↥s) (x : E s), P s x i = p i.val (D.embed s x))
    (j : ℤ) :
    Function.Bijective (DirectSum.toAddMonoid (fun i => nonUnitalKComparisonMap (q i) (hq i) j)) := by
  let a (i : ι) := nonUnitalKComparisonMap (p i) (hp i) j
  let b (i : ι) := nonUnitalKComparisonMap (q i) (hq i) j
  have hac : ∀ i x, a i (b i x) = x := fun i => comparison_apply_id j (q i) (p i) (hq i) (hp i) (NonUnitalAlgHom.ext (hdiag i))
  have hab : ∀ {i k}, k ≠ i → ∀ x, a k (b i x) = 0 :=
    fun {i k} hk => comparison_apply_zero j (q i) (p k) (hq i) (hp k) (NonUnitalAlgHom.ext (hoff hk))
  have result := directSum_bijective_of_coordinates a b
    (D.coordinateSupport p hp hz j) hac hab (D.zeroOfCoordinates p hp P hP hs he j)
  exact result

end Bost.Analytic.NonUnitalKExhaustion
