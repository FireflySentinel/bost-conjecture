module

public import Bost.Criterion.Simplicial.Skeleton
public import Bost.Criterion.Haar.Top
public import Bost.Analytic.CompactCosetProjection
public import Bost.KK.Orbit.InducedSpace
public import Bost.KK.Orbit.InductionData

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact Criterion.Haar

universe u v

attribute [local instance] Top.group

theorem exists_le_of_stage_eq_zero {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] {A : Obj.{u} ℂ G}
    (Y : CocompactSubspace G X) (x : spaceObj (G := G) ℂ Y ⟶ A) (h : Top.stage Y A x = 0) :
    ∃ (W : CocompactSubspace G X) (k : Y ≤ W),
      ofHom (Criterion.Haar.restrict (𝕜 := ℂ) k) ≫ x = 0 := by
  let F (W : CocompactSubspace G X) := spaceObj (G := G) ℂ W ⟶ A
  let f (W W' : CocompactSubspace G X) (k : W ≤ W') : F W →+ F W' :=
    AddMonoidHom.mk' (fun y => ofHom (Criterion.Haar.restrict (𝕜 := ℂ) k) ≫ y)
      fun _ _ => Preadditive.comp_add _ _ _ _ _ _
  have : DirectedSystem F fun W W' k => f W W' k := by
    refine ⟨fun W y => ?_,fun W₁ W₂ W₃ k l y => ?_⟩
    · have e : Criterion.Haar.restrict (𝕜 := ℂ) (le_refl W) = EquivHom.id _ :=
        EquivHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      change ofHom (Criterion.Haar.restrict (𝕜 := ℂ) (le_refl W)) ≫ y = y
      rw [e,ofHom_id,Category.id_comp]
    · have e : (Criterion.Haar.restrict (𝕜 := ℂ) l).comp (Criterion.Haar.restrict (𝕜 := ℂ) k) =
          Criterion.Haar.restrict (𝕜 := ℂ) (k.trans l) :=
        EquivHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      change ofHom (Criterion.Haar.restrict (𝕜 := ℂ) l) ≫
          (ofHom (Criterion.Haar.restrict (𝕜 := ℂ) k) ≫ y) =
        ofHom (Criterion.Haar.restrict (𝕜 := ℂ) (k.trans l)) ≫ y
      rw [← Category.assoc,← ofHom_comp,e]
  have : Nonempty (CocompactSubspace G X) := ⟨Y⟩
  let toLim : Top.space (G := G) X A →+ AddCommGroup.DirectLimit F f :=
    Top.fromStages (fun W => AddCommGroup.DirectLimit.of F f W) fun {W W'} k y =>
      AddCommGroup.DirectLimit.of_f (G := F) (f := f) k y
  have z : AddCommGroup.DirectLimit.of F f Y x = 0 :=
    (show toLim (Top.stage Y A x) = AddCommGroup.DirectLimit.of F f Y x from rfl).symm.trans
      ((congrArg toLim h).trans (map_zero toLim))
  exact AddCommGroup.DirectLimit.of.zero_exact (G := F) (f := f) Y x z

theorem isEGModel_of_compact_subgroup {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) (hH : IsCompact (H : Set G)) {X : Type (max u v)} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MulAction G X]
    [ContinuousSMul G X] [ProperSMul G X] (hX : IsEGModel G X) : IsEGModel H X := by
  intro Z _ _ _ _ _ _ _
  have : IsClosed (H : Set G) := hH.isClosed
  have : ProperSMul G (G ⧸ H) := properSMul_compactCoset H hH
  have : LocallyCompactSpace (ULift.{u} (G ⧸ H)) :=
    Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology (ULift.{u} (G ⧸ H)) :=
    Homeomorph.ulift.isInducing.secondCountableTopology
  have : ContinuousSMul G (ULift.{u} (G ⧸ H)) :=
    ⟨continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩
  have : ProperSMul G (ULift.{u} (G ⧸ H)) :=
    properSMul_of_map ULift.down continuous_uliftDown fun _ _ => rfl
  obtain ⟨⟨f,hf⟩,_⟩ := hX (ULift.{u} (G ⧸ H))
  let x₀ := f ⟨QuotientGroup.mk 1⟩
  have hx₀ (h : H) : h • x₀ = x₀ := by
    change (h : G) • x₀ = x₀
    refine (hf (h : G) _).symm.trans (congrArg (fun q => f (ULift.up q)) ?_)
    change (QuotientGroup.mk ((h : G) * 1) : G ⧸ H) = QuotientGroup.mk 1
    rw [mul_one]
    exact QuotientGroup.eq.mpr (by simp)
  have : ProperSMul G (X × X) := properSMul_prod
  obtain ⟨_,hu⟩ := hX (X × X)
  obtain ⟨F,hF⟩ := hu ⟨Prod.fst,continuous_fst⟩ ⟨Prod.snd,continuous_snd⟩ (fun _ _ => rfl)
    (fun _ _ => rfl)
  refine ⟨⟨ContinuousMap.const Z x₀,fun h _ => (hx₀ h).symm⟩,fun a b ha hb => ?_⟩
  refine ⟨{ toContinuousMap := F.toContinuousMap.comp
              ((ContinuousMap.id unitInterval).prodMap (a.prodMk b))
            map_zero_left := fun z => F.apply_zero (a z,b z)
            map_one_left := fun z => F.apply_one (a z,b z) },fun t h z => ?_⟩
  change F (t,(a (h • z),b (h • z))) = h • F (t,(a z,b z))
  rw [ha,hb]
  exact hF t (h : G) (a z,b z)

theorem isEGModel_of_openSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (U : OpenSubgroup G) {X : Type (max u v)} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (hX : IsEGModel G X) : IsEGModel U X := by
  intro Z _ _ _ _ _ _ _
  let s := KK.Orbit.representatives U
  have hs := KK.Orbit.representatives_smul U
  have : ProperSMul G (KK.Orbit.InducedSpace U s hs Z) := KK.Orbit.inducedSpace_proper U s hs
  obtain ⟨⟨f,hf⟩,hu⟩ := hX (KK.Orbit.InducedSpace U s hs Z)
  let i : C(Z,KK.Orbit.InducedSpace U s hs Z) :=
    ⟨fun z => (KK.Orbit.origin U,z),continuous_const.prodMk continuous_id⟩
  have hi (h : U) (z : Z) : (h : G) • i z = i (h • z) := by
    have k := KK.Orbit.inducedSpace_reach U s hs (KK.Orbit.representatives_origin U)
      (KK.Orbit.origin U) h z
    have e : s (KK.Orbit.origin U) * h.val = h.val := by
      change KK.Orbit.representatives U (KK.Orbit.origin U) * h.val = h.val
      rw [KK.Orbit.representatives_origin,one_mul]
    rw [e] at k
    exact k
  refine ⟨⟨f.comp i,fun h z => (congrArg f (hi h z).symm).trans (hf (h : G) (i z))⟩,
    fun a b ha hb => ?_⟩
  have extend (a : C(Z,X)) (ha : ∀ (h : U) (z : Z), a (h • z) = h • a z) :
      ∃ A : C(KK.Orbit.InducedSpace U s hs Z,X),
        (∀ (g : G) (y : KK.Orbit.InducedSpace U s hs Z), A (g • y) = g • A y) ∧
          ∀ z, A (i z) = a z := by
    refine ⟨⟨fun y => s y.1 • a y.2,
      (continuous_prod_of_discrete_left (f := fun y : KK.Orbit.Cosets U × Z => s y.1 • a y.2)).mpr
        fun t => a.continuous.const_smul (s t)⟩,fun g y => ?_,fun z => ?_⟩
    · change s (g • y.1) • a (KK.Orbit.spaceCocycle U s hs g y.1 • y.2) = g • s y.1 • a y.2
      rw [ha]
      change s (g • y.1) • ((KK.Orbit.spaceCocycle U s hs g y.1 : G) • a y.2) = g • s y.1 • a y.2
      rw [← mul_smul,← mul_smul,KK.Orbit.spaceCocycle_val]
      congr 1
      group
    · change KK.Orbit.representatives U (KK.Orbit.origin U) • a z = a z
      rw [KK.Orbit.representatives_origin,one_smul]
  obtain ⟨A,hA,hAi⟩ := extend a ha
  obtain ⟨B,hB,hBi⟩ := extend b hb
  obtain ⟨F,hF⟩ := hu A B hA hB
  refine ⟨{ toContinuousMap := F.toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap i)
            map_zero_left := fun z => (F.apply_zero (i z)).trans (hAi z)
            map_one_left := fun z => (F.apply_one (i z)).trans (hBi z) },fun t h z => ?_⟩
  change F (t,i (h • z)) = h • F (t,i z)
  rw [← hi]
  exact hF t (h : G) (i z)

end Bost.Simplicial
