module

public import Bost.Criterion.Simplicial.Theory
public import Bost.Criterion.Simplicial.Colimit
public import Bost.Criterion.Simplicial.CoefficientTheory
public import Bost.MeyerNest.StableLocalizing
public import Bost.KK.SuspensionFullyFaithful

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty DirectSum

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Criterion.Haar

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] Top.group

local instance continuitySuspensionEquivalence :
    (KK.suspension : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G).IsEquivalence := {}

local instance continuityModelProper : ProperSMul G (S × E.Space) := properSMul_prod

variable (B : Obj.{u} ℂ G) (Φ : CellType G V)
  (hd : ∀ s ∈ Φ.set, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ Φ.set)

def skeletonPart (X : Total E (S := S)) : CocompactSubspace G (S × E.Space) where
  carrier := {w | w ∈ X ∧ support E w.2 ∈ Φ.set}
  smul_mem g w h := ⟨X.smul_mem g h.1,by
    change support E (g • w.2) ∈ Φ.set
    rw [support_smul]
    exact Φ.invariant g _ h.2⟩
  isClosed := X.isClosed.inter ((support_closed E Φ.set hd).preimage continuous_snd)
  exists_isCompact := by
    obtain ⟨C,hC,h⟩ := X.exists_isCompact
    refine ⟨C ∩ {w | support E w.2 ∈ Φ.set},
      hC.inter_right ((support_closed E Φ.set hd).preimage continuous_snd),?_⟩
    rintro w ⟨hw,hf⟩
    obtain ⟨g,_,c,hc,he⟩ := h hw
    refine ⟨g,mem_univ _,c,⟨hc,?_⟩,he⟩
    have k : c = g⁻¹ • w := by
      rw [← he,inv_smul_smul]
    change support E c.2 ∈ Φ.set
    rw [k]
    change support E (g⁻¹ • w.2) ∈ Φ.set
    rw [support_smul]
    exact Φ.invariant g⁻¹ _ hf

def skeletonPartHomeo (X : Total E (S := S)) :
    piece E X Φ ≃ₜ skeletonPart E Φ hd X where
  toFun z := ⟨z.val.val,z.val.prop,z.prop⟩
  invFun w := ⟨⟨w.val,w.prop.1⟩,w.prop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def toSkeletonPart (X : Total E (S := S)) :
    EquivHom (spaceObj (G := G) ℂ (skeletonPart E Φ hd X)) (obj E X Φ) where
  toHom := {
    toFun := fun f => ofValue (G := G) (restrictClosedC0Hom
      (skeletonPartHomeo E Φ hd X).isClosedEmbedding (show C₀(skeletonPart E Φ hd X,ℂ) from f))
    map_zero' := value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_add' := fun _ _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_mul' := fun _ _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_smul' := fun _ _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_star' := fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl) }
  equivariant _ _ := value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)

def fromSkeletonPart (X : Total E (S := S)) :
    EquivHom (obj E X Φ) (spaceObj (G := G) ℂ (skeletonPart E Φ hd X)) where
  toHom := {
    toFun := fun f => restrictClosedC0Hom
      (skeletonPartHomeo E Φ hd X).symm.isClosedEmbedding (value (G := G) f)
    map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_mul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_star' := fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  equivariant _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem toSkeletonPart_from (X : Total E (S := S)) :
    (toSkeletonPart E Φ hd X).comp (fromSkeletonPart E Φ hd X) = EquivHom.id _ :=
  EquivHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem skeletonPart_le {X X' : Total E (S := S)} (h : X ≤ X') :
    skeletonPart E Φ hd X ≤ skeletonPart E Φ hd X' := fun _ hw => ⟨h hw.1,hw.2⟩

def levelClass (X : Total E (S := S)) :
    ((system E (S := S) Φ).obj X ⟶ coefficient B 0) →+
      Top.space (G := G) (S × E.Space) B := by
  refine AddMonoidHom.mk' (fun z => Top.stage (skeletonPart E Φ hd X) B
    (ofHom (toSkeletonPart E Φ hd X) ≫
      stab.preimage (z ≫ (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B))))
    fun a b => ?_
  have h : stab.preimage ((a + b) ≫ (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app
      (stab.obj B)) =
      stab.preimage (a ≫ (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B)) +
        stab.preimage (b ≫ (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B)) := by
    apply stab.map_injective
    rw [stab.map_add,stab.map_preimage,stab.map_preimage,stab.map_preimage]
    exact Preadditive.add_comp _ _ _ _ _ _
  rw [h,Preadditive.comp_add,map_add]

omit [ProperSMul G S] in
theorem levelClass_transition {X X' : Total E (S := S)} (h : X ≤ X')
    (z : (system E (S := S) Φ).obj X ⟶ coefficient B 0) :
    levelClass E B Φ hd X' ((system E Φ).precompose (coefficient B 0) X X' h z) =
      levelClass E B Φ hd X z := by
  let w : stab.obj (obj E X Φ) ⟶ (stab.obj B : Stabilized (G := G)) :=
    z ≫ (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B)
  let w' : stab.obj (obj E X' Φ) ⟶ (stab.obj B : Stabilized (G := G)) :=
    (stab.map (ofHom (restrictMap E Φ h)) ≫ z) ≫
      (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B)
  have k : stab.preimage w' = ofHom (restrictMap E Φ h) ≫ stab.preimage w := by
    apply stab.map_injective
    rw [stab.map_comp,stab.map_preimage,stab.map_preimage]
    exact Category.assoc _ _ _
  have e : (toSkeletonPart E Φ hd X').comp (restrictMap E Φ h) =
      (Criterion.Haar.restrict (𝕜 := ℂ) (skeletonPart_le E Φ hd h)).comp (toSkeletonPart E Φ hd X) :=
    EquivHom.ext fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  change Top.stage (skeletonPart E Φ hd X') B (ofHom (toSkeletonPart E Φ hd X') ≫ stab.preimage w') =
    Top.stage (skeletonPart E Φ hd X) B (ofHom (toSkeletonPart E Φ hd X) ≫ stab.preimage w)
  rw [k,← Category.assoc,← ofHom_comp,e,ofHom_comp,Category.assoc,
    ← Top.step (skeletonPart_le E Φ hd h)]

def cellToTop : (system E (S := S) Φ).Colim (coefficient B 0) →+ Top.space (G := G) (S × E.Space) B :=
  AddCommGroup.DirectLimit.lift _ _ _ (levelClass E B Φ hd)
    (fun _ _ h z => levelClass_transition E B Φ hd h z)

omit [ProperSMul G S] in
theorem cellToTop_of (X : Total E (S := S))
    (z : (system E (S := S) Φ).obj X ⟶ coefficient B 0) :
    cellToTop E B Φ hd (AddCommGroup.DirectLimit.of
      (fun l => ((system E (S := S) Φ).obj l ⟶ coefficient B 0))
      ((system E Φ).precompose (coefficient B 0)) X z) =
    levelClass E B Φ hd X z :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

omit [ProperSMul G S] in
theorem cellToTop_natural {B' : Obj.{u} ℂ G} (f : B ⟶ B')
    (z : (system E (S := S) Φ).Colim (coefficient B 0)) :
    cellToTop E B' Φ hd ((system E Φ).post (coefficientMap f 0) z) =
      Top.map (G := G) (S × E.Space) f (cellToTop E B Φ hd z) := by
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih X x₀ =>
    obtain ⟨x,rfl⟩ : ∃ x : stab.obj (obj E X Φ) ⟶ coefficient B 0, x = x₀ := ⟨x₀,rfl⟩
    have k : stab.preimage ((x ≫ coefficientMap f 0) ≫
        (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B')) =
        stab.preimage (x ≫ (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B)) ≫
          f := by
      apply stab.map_injective
      have n := (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.naturality (stab.map f)
      rw [stab.map_comp,stab.map_preimage,stab.map_preimage]
      exact (Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) n).trans (Category.assoc _ _ _).symm)
    have e₁ : (system E Φ).post (coefficientMap f 0)
        (AddCommGroup.DirectLimit.of
          (fun l => ((system E (S := S) Φ).obj l ⟶ coefficient B 0))
          ((system E Φ).precompose (coefficient B 0)) X x) =
        AddCommGroup.DirectLimit.of
          (fun l => ((system E (S := S) Φ).obj l ⟶ coefficient B' 0))
          ((system E Φ).precompose (coefficient B' 0)) X (x ≫ coefficientMap f 0) :=
      InverseSystem.post_of _ _ _ _
    refine (congrArg (cellToTop E B' Φ hd) e₁).trans ((cellToTop_of E B' Φ hd X _).trans (Eq.trans ?_
      (congrArg _ (cellToTop_of E B Φ hd X _)).symm))
    change Top.stage (skeletonPart E Φ hd X) B' (ofHom (toSkeletonPart E Φ hd X) ≫
        stab.preimage ((x ≫ coefficientMap f 0) ≫
          (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B'))) =
      Top.map (G := G) (S × E.Space) f
        (Top.stage (skeletonPart E Φ hd X) B (ofHom (toSkeletonPart E Φ hd X) ≫
          stab.preimage (x ≫ (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B))))
    exact (congrArg (fun m => Top.stage (skeletonPart E Φ hd X) B'
        (ofHom (toSkeletonPart E Φ hd X) ≫ m)) k).trans
      ((congrArg (Top.stage (skeletonPart E Φ hd X) B') (Category.assoc _ _ _).symm).trans
        (Top.map_stage _ _ _).symm)

omit [ProperSMul G S] in
theorem cellToTop_stage (W : Total E (S := S)) (hW : ∀ w ∈ W, support E w.2 ∈ Φ.set)
    (a : spaceObj (G := G) ℂ W ⟶ B) :
    ∃ x : (system E (S := S) Φ).obj W ⟶ coefficient B 0,
      cellToTop E B Φ hd (AddCommGroup.DirectLimit.of
        (fun l => ((system E (S := S) Φ).obj l ⟶ coefficient B 0))
        ((system E Φ).precompose (coefficient B 0)) W x) = Top.stage W B a := by
  have h₁ : skeletonPart E Φ hd W ≤ W := fun _ h => h.1
  have h₂ : W ≤ skeletonPart E Φ hd W := fun w hw => ⟨hw,hW w hw⟩
  let y : spaceObj (G := G) ℂ (skeletonPart E Φ hd W) ⟶ B :=
    ofHom (Criterion.Haar.restrict (𝕜 := ℂ) h₂) ≫ a
  let z : (system E (S := S) Φ).obj W ⟶ coefficient B 0 :=
    stab.map (ofHom (fromSkeletonPart E Φ hd W) ≫ y) ≫
      (shiftFunctorZero (Stabilized (G := G)) ℤ).inv.app (stab.obj B)
  refine ⟨z,?_⟩
  have k : stab.preimage (z ≫ (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B)) =
      ofHom (fromSkeletonPart E Φ hd W) ≫ y := by
    apply stab.map_injective
    rw [stab.map_preimage]
    refine (Category.assoc _ _ _).trans ?_
    rw [Iso.inv_hom_id_app]
    exact Category.comp_id _
  rw [cellToTop_of]
  change Top.stage (skeletonPart E Φ hd W) B (ofHom (toSkeletonPart E Φ hd W) ≫ _) = Top.stage W B a
  rw [k,← Category.assoc,← ofHom_comp,toSkeletonPart_from,ofHom_id,Category.id_comp]
  exact (Top.step h₂ a).symm

variable (K : Complex G V)

def toTop : totalGroup E (S := S) B K 0 →+ Top.space (G := G) (S × E.Space) B :=
  cellToTop E B (faceType K) K.down

omit [ProperSMul G S] in
theorem toTop_natural {B' : Obj.{u} ℂ G} (f : B ⟶ B') (z : totalGroup E (S := S) B K 0) :
    toTop E B' K ((system E (faceType K)).post (coefficientMap f 0) z) =
      Top.map (G := G) (S × E.Space) f (toTop E B K z) :=
  cellToTop_natural E B (faceType K) K.down f z

omit [ProperSMul G S] in
theorem toTop_surjective (x : Top.space (G := G) (S × E.Space) B) :
    ∃ (K : Complex G V) (z : totalGroup E (S := S) B K 0), toTop E B K z = x := by
  refine Top.induction (P := fun w => ∃ (K : Complex G V) (z : totalGroup E (S := S) B K 0),
    toTop E B K z = w) ?_ x
  intro W a
  obtain ⟨K,_,hK⟩ := exists_subcomplex E W
  have hs (w : S × E.Space) (hw : w ∈ W) : support E w.2 ∈ (faceType K).set := by
    obtain ⟨_,t,ht,ho,_⟩ := hK ⟨w,hw⟩
    refine K.down t ht _ (fun v hv => ?_) (support_nonempty E w.2)
    by_contra h
    exact (mem_support E w.2 v).mp hv (ho v h)
  obtain ⟨z,hz⟩ := cellToTop_stage E B (faceType K) K.down W hs a
  exact ⟨K,_,hz⟩

end Bost.Simplicial
