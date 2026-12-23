module

public import Bost.KK.Proper.TensorCone
public import Bost.KK.Proper.TensorCoproduct
public import Bost.KK.External
public import Bost.KK.InductionTensorIso
public import Bost.KK.InductionTensorFlip
public import Bost.MeyerNest.StableLocalizing
public import Bost.Criterion.Haar.CompactInducedObjects
public import Bost.MeyerNest.DiracTriangle

@[expose] public noncomputable section

open CategoryTheory Limits Pretriangulated Set

namespace Bost.MeyerNest

open KK Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option hygiene false in
local notation "K₀" => Obj.{max u v} ℂ G
set_option hygiene false in
local notation "S" => (KK.suspension : K₀ ⥤ K₀)
local notation "C" => Stable.Stab S

attribute [local instance] instPretriangulatedStabObjSuspension

set_option hygiene false in
local notation "Q" => (localizingClosure (compactInducedComplex.{u,v} (G := G)) : ObjectProperty C)

private theorem hQ : IsLocalizing (Q : ObjectProperty C) := isLocalizing_localizingClosure _

private def tensorLocus (N : K₀) : ObjectProperty K₀ := fun X => Q (Stable.mk S (X.tensor N) 0)

private theorem tensorLocus_iso (N : K₀) {X Y : K₀} (e : X ≅ Y) (h : tensorLocus N X) :
    tensorLocus N Y := hQ.prop_of_iso ((Stable.incl S 0).mapIso ((tensorRight N).mapIso e)) h

private theorem tensorLocus_susp (N X : K₀) : tensorLocus N X.susp ↔ tensorLocus N X := by
  let e : Stable.mk S (X.susp.tensor N) 0 ≅ Stable.mk S (X.tensor N) 1 :=
    (Stable.incl S 0).mapIso (Proper.tensorSuspIso (EquivHom.id X) N) ≪≫
      (Stable.suspIso S (X.tensor N) 1 0 rfl).symm
  constructor
  · intro h
    have h' := hQ.prop_shift (hQ.prop_of_iso e h) 1
    change Q (Stable.mk S (X.tensor N) (1-1)) at h'
    rw [sub_self] at h'
    exact h'
  · intro h
    have h' := hQ.prop_shift h (-1)
    change Q (Stable.mk S (X.tensor N) (0-(-1))) at h'
    rw [zero_sub,neg_neg] at h'
    exact hQ.prop_of_iso e.symm h'

private theorem tensorLocus_sum (N : K₀) (I : Type) [Countable I]
    (X : I → K₀) (h : ∀ i, tensorLocus N (X i)) : tensorLocus N (∐ X) := by
  let T (i : I) := (X i).tensor N
  let eX : Coproduct.obj X ≅ ∐ X :=
    (Coproduct.isColimit X).coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor X))
  let eT : Coproduct.obj T ≅ ∐ T :=
    (Coproduct.isColimit T).coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor T))
  let e : (∐ X).tensor N ≅ ∐ T :=
    (tensorRight N).mapIso eX.symm ≪≫ Proper.tensorSumIso X N ≪≫ eT
  have hs := hQ.sigma (fun i => Stable.mk S (T i) 0) h
  exact hQ.prop_of_iso ((PreservesCoproduct.iso (Stable.incl S 0) T).symm ≪≫
    (Stable.incl S 0).mapIso e.symm) hs

private theorem tensorLocus_cone (N : K₀) (d : Stable.CTri S)
    (hd : d ∈ (KKCone.coneClass (𝕜 := ℂ) (G := G)).mem)
    (hB : tensorLocus N ((S).obj d.B)) (hC : tensorLocus N d.C) : tensorLocus N d.A := by
  obtain ⟨t,⟨A,B,f,rfl⟩,⟨e⟩⟩ := hd
  have hb : tensorLocus N B.susp := tensorLocus_iso N ((S).mapIso e.β) hB
  have hc : tensorLocus N (KKCone.obj f) := tensorLocus_iso N e.γ hC
  let F := Obj.tensorRightHom N f
  let d' := KKCone.tri F
  let T := Stable.basicTri S d' 0
  have hd' : d' ∈ (KKCone.coneClass (𝕜 := ℂ) (G := G)).mem :=
    ⟨d',⟨A.tensor N,B.tensor N,F,rfl⟩,⟨Stable.CTri.Iso.refl d'⟩⟩
  have hT : T ∈ distTriang C := (KKCone.coneClass (𝕜 := ℂ) (G := G)).mem_distTriang d' hd' 0
  have h₁ : Q T.obj₁ := hQ.prop_of_iso ((Stable.incl S 0).mapIso (Proper.tensorSuspIso f N)) hb
  have h₂ : Q T.obj₂ := hQ.prop_of_iso ((Stable.incl S 0).mapIso (Proper.tensorConeIso f N)) hc
  exact tensorLocus_iso N e.α.symm (hQ.ext₃ T hT h₁ h₂)

private theorem tensorLocus_localizing (N : K₀) : IsLocalizing (Stable.liftProperty S (tensorLocus N)) := by
  let : (tensorLocus N).IsClosedUnderIsomorphisms := ⟨fun e h => tensorLocus_iso N e h⟩
  apply Stable.isLocalizing_liftProperty S (tensorLocus N) (tensorLocus_susp N)
    (KKCone.coneClass (𝕜 := ℂ) (G := G))
  · exact hQ.prop_zero (Stable.isZero_mk S (tensorObj_isZero_left N _ (isZero_zero K₀)) 0)
  · exact tensorLocus_sum N
  · exact tensorLocus_cone N

theorem compactInducedLocalizing_tensor (N P : K₀) (hP : Q (Stable.mk S P 0)) :
    Q (Stable.mk S (P.tensor N) 0) := by
  let : (tensorLocus N).IsClosedUnderIsomorphisms := ⟨fun e h => tensorLocus_iso N e h⟩
  apply (Stable.liftProperty_mk S (tensorLocus N) (tensorLocus_susp N) P 0).mp
  apply localizingClosure_le (tensorLocus_localizing N) _ _ hP
  rintro T ⟨K,hK,B,⟨e⟩⟩
  let : IsClosed (K : Set G) := hK.isClosed
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let e' : (B.ind K).tensor N ≅ ((N.res K).tensor B).ind K :=
    tensorFlipIso (B.ind K) N ≪≫ External.inducedTensorIso K N B hK
  refine ⟨B.ind K,0,⟨e⟩,?_⟩
  have h : Q (Stable.mk S (((N.res K).tensor B).ind K) 0) :=
    le_localizingClosure compactInducedComplex.{u,v} _ ⟨K,hK,(N.res K).tensor B,⟨Iso.refl _⟩⟩
  exact hQ.prop_of_iso ((Stable.incl S 0).mapIso e'.symm) h

end Bost.MeyerNest
