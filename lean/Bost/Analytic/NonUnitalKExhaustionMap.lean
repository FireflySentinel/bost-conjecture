module

public import Bost.Analytic.NonUnitalKDirectedLimit

@[expose] public noncomputable section

namespace Bost.Analytic.NonUnitalKExhaustion

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {X : Type*} [SemilatticeSup X] [OrderBot X]
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {E : X → Type*} [∀ x, NonUnitalNormedRing (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [∀ x, IsScalarTower 𝕜 (E x) (E x)] [∀ x, SMulCommClass 𝕜 (E x) (E x)]
    [CompleteSpace A] [∀ i, CompleteSpace (E i)] (D : NonUnitalKExhaustion 𝕜 X A E)

theorem bijective_of_stages {U : Type*} {T : X → Type*} (n : ℤ)
    (t : ∀ i k : X, i ≤ k → T i → T k) (a : ∀ i, T i → U)
    (m : ∀ i, T i → NonUnitalK 𝕜 (I := E i) n) (f : U → NonUnitalK 𝕜 (I := A) n)
    (hc : ∀ u, ∃ i x, a i x = u)
    (ht : ∀ i k h x, a k (t i k h x) = a i x)
    (hn : ∀ i k h x, m k (t i k h x) = D.transitionK n i k h (m i x))
    (hf : ∀ i x, f (a i x) = D.toAmbient n i (m i x))
    (hb : ∀ i, Function.Bijective (m i)) : Function.Bijective f := by
  constructor
  · intro u v
    obtain ⟨i,x,rfl⟩ := hc u
    obtain ⟨k,y,rfl⟩ := hc v
    let l := i ⊔ k
    let x' := t i l le_sup_left x
    let y' := t k l le_sup_right y
    rw [← ht i l le_sup_left x,← ht k l le_sup_right y,hf,hf]
    intro he
    have h0 : D.toAmbient n l (m l x' - m l y') = 0 := by
      rw [map_sub,sub_eq_zero]
      exact he
    obtain ⟨r,h,hr⟩ := D.exists_transitionK_eq_zero n l _ h0
    have he' : t l r h x' = t l r h y' := by
      apply (hb r).1
      rw [hn l r h x',hn l r h y']
      exact sub_eq_zero.mp (by rwa [map_sub] at hr)
    exact (ht l r h x').symm.trans ((congrArg (a r) he').trans (ht l r h y'))
  · intro z
    obtain ⟨i,y,hy⟩ := D.exists_toAmbient_eq n z
    obtain ⟨x,rfl⟩ := (hb i).2 y
    exact ⟨a i x,(hf i x).trans hy⟩

end Bost.Analytic.NonUnitalKExhaustion
