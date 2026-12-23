module

public import Bost.KK.Pullback
public import Bost.MeyerNest.KKCone
public import Bost.Criterion.Simplicial.InducedModel

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement MeyerNest Criterion.Haar

universe u v

attribute [local instance] Top.group

variable {V W : Type v} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [T2Space V] [SecondCountableTopology V]
  [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [LocallyCompactSpace W] [T2Space W] [SecondCountableTopology W]

omit [LocallyCompactSpace V] in
theorem pullback_eq_id [LocallyCompactSpace V] (r : V →* V) (hr : Continuous r)
    (h : r = MonoidHom.id V) :
    KK.pullback.{u} (𝕜 := ℂ) r hr = 𝟭 _ := by
  subst h
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun X Y x => ?_
  obtain ⟨c,rfl⟩ := cls_surjective x
  change cls c = 𝟙 _ ≫ cls c ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]

structure GroupPair (V W : Type v) [Group V] [TopologicalSpace V] [Group W]
    [TopologicalSpace W] where
  toHom : V →* W
  invHom : W →* V
  continuous_toHom : Continuous toHom
  continuous_invHom : Continuous invHom
  left_inv : ∀ v, invHom (toHom v) = v
  right_inv : ∀ w, toHom (invHom w) = w

variable (φ : GroupPair V W)

def GroupPair.functor : Obj.{u} ℂ W ⥤ Obj.{u} ℂ V :=
  KK.pullback φ.toHom φ.continuous_toHom

def GroupPair.equivalence : Obj.{u} ℂ W ≌ Obj.{u} ℂ V :=
  CategoryTheory.Equivalence.mk φ.functor (KK.pullback φ.invHom φ.continuous_invHom)
    (eqToIso ((pullback_comp φ.invHom φ.continuous_invHom φ.toHom φ.continuous_toHom).trans
      (pullback_eq_id _ _ (MonoidHom.ext φ.right_inv))).symm)
    (eqToIso ((pullback_comp φ.toHom φ.continuous_toHom φ.invHom φ.continuous_invHom).trans
      (pullback_eq_id _ _ (MonoidHom.ext φ.left_inv))))

instance GroupPair.functor_isEquivalence : φ.functor.IsEquivalence :=
  φ.equivalence.isEquivalence_functor

instance GroupPair.functor_additive :
    (φ.functor : Obj.{u} ℂ W ⥤ Obj.{u} ℂ V).Additive :=
  pullback_additive φ.toHom φ.continuous_toHom

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction V S] [ContinuousSMul V S]
  {T : Type u} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MulAction W T] [ContinuousSMul W T]
  (f : S ≃ₜ T) (hf : ∀ (v : V) (x : S), f (v • x) = φ.toHom v • f x)

include hf

def pullSubspace (Z : CocompactSubspace W T) : CocompactSubspace V S where
  carrier := f ⁻¹' Z.carrier
  smul_mem v x hx := by
    change f (v • x) ∈ Z.carrier
    rw [hf]
    exact Z.smul_mem _ hx
  isClosed := Z.isClosed.preimage f.continuous
  exists_isCompact := by
    obtain ⟨K,hK,h⟩ := Z.exists_isCompact
    refine ⟨f.symm '' K,hK.image f.symm.continuous,fun x hx => ?_⟩
    obtain ⟨w,_,k,hk,e⟩ := h hx
    refine ⟨φ.invHom w,mem_univ _,f.symm k,⟨k,hk,rfl⟩,f.injective ?_⟩
    change f (φ.invHom w • f.symm k) = f x
    rw [hf,φ.right_inv,f.apply_symm_apply]
    exact e

def pushSubspace (Y : CocompactSubspace V S) : CocompactSubspace W T where
  carrier := f.symm ⁻¹' Y.carrier
  smul_mem w y hy := by
    change f.symm (w • y) ∈ Y.carrier
    have e : f.symm (w • y) = φ.invHom w • f.symm y := by
      refine f.injective ?_
      rw [hf,φ.right_inv,f.apply_symm_apply,f.apply_symm_apply]
    rw [e]
    exact Y.smul_mem _ hy
  isClosed := Y.isClosed.preimage f.symm.continuous
  exists_isCompact := by
    obtain ⟨K,hK,h⟩ := Y.exists_isCompact
    refine ⟨f '' K,hK.image f.continuous,fun y hy => ?_⟩
    obtain ⟨v,_,k,hk,e⟩ := h hy
    refine ⟨φ.toHom v,mem_univ _,f k,⟨k,hk,rfl⟩,?_⟩
    change φ.toHom v • f k = y
    rw [← hf]
    exact (congrArg f e).trans (f.apply_symm_apply y)

omit [IsTopologicalGroup V] [LocallyCompactSpace V] [T2Space V] [SecondCountableTopology V]
  [IsTopologicalGroup W] [LocallyCompactSpace W] [T2Space W] [SecondCountableTopology W]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul V S]
  [T2Space T] [LocallyCompactSpace T] [SecondCountableTopology T] [ContinuousSMul W T] in
theorem le_pullSubspace_push (Y : CocompactSubspace V S) :
    Y ≤ pullSubspace φ f hf (pushSubspace φ f hf Y) := fun x hx => by
  change f.symm (f x) ∈ Y
  rwa [f.symm_apply_apply]

omit [IsTopologicalGroup V] [LocallyCompactSpace V] [T2Space V] [SecondCountableTopology V]
  [IsTopologicalGroup W] [LocallyCompactSpace W] [T2Space W] [SecondCountableTopology W]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul V S]
  [T2Space T] [LocallyCompactSpace T] [SecondCountableTopology T] [ContinuousSMul W T] in
theorem pullSubspace_mono {Z Z' : CocompactSubspace W T} (h : Z ≤ Z') :
    pullSubspace φ f hf Z ≤ pullSubspace φ f hf Z' := fun _ hx => h hx

def transportMap (Z : CocompactSubspace W T) : C(Z,pullSubspace φ f hf Z) :=
  ⟨fun z => ⟨f.symm z.val,show f (f.symm z.val) ∈ Z by
    rw [f.apply_symm_apply]
    exact z.prop⟩,(f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

def transportHomeo (Z : CocompactSubspace W T) : Z ≃ₜ pullSubspace φ f hf Z where
  toFun := transportMap φ f hf Z
  invFun x := ⟨f x.val,x.prop⟩
  left_inv z := Subtype.ext (f.apply_symm_apply z.val)
  right_inv x := Subtype.ext (f.symm_apply_apply x.val)
  continuous_toFun := (transportMap φ f hf Z).continuous
  continuous_invFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

def transportHom (Z : CocompactSubspace W T) :
    EquivHom (spaceObj (G := V) ℂ (pullSubspace φ f hf Z))
      ((spaceObj (G := W) ℂ Z).pullback φ.toHom φ.continuous_toHom) where
  toHom :=
    { toFun := fun g => ((show C₀(pullSubspace φ f hf Z,ℂ) from g).comp
        ⟨transportMap φ f hf Z,
          (transportHomeo φ f hf Z).isClosedEmbedding.tendsto_cocompact⟩ : C₀(Z,ℂ))
      map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_mul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_star' := fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  equivariant v g := by
    refine ZeroAtInftyContinuousMap.ext fun z => ?_
    let g' : C₀(pullSubspace φ f hf Z,ℂ) := g
    change g' (v⁻¹ • transportMap φ f hf Z z) = g' (transportMap φ f hf Z ((φ.toHom v)⁻¹ • z))
    refine congrArg _ (Subtype.ext (f.injective ?_))
    change f (v⁻¹ • f.symm z.val) = f (f.symm ((φ.toHom v)⁻¹ • z.val))
    rw [hf,f.apply_symm_apply,f.apply_symm_apply,map_inv]

omit [T2Space V] [SecondCountableTopology V] [T2Space W] [SecondCountableTopology W] in
theorem transportHom_bijective (Z : CocompactSubspace W T) :
    Function.Bijective (transportHom φ f hf Z).toHom := by
  constructor
  · intro a b h
    let a' : C₀(pullSubspace φ f hf Z,ℂ) := a
    let b' : C₀(pullSubspace φ f hf Z,ℂ) := b
    change a' = b'
    refine ZeroAtInftyContinuousMap.ext fun x => ?_
    have k := DFunLike.congr_fun (F := C₀(Z,ℂ)) h ((transportHomeo φ f hf Z).symm x)
    change a' (transportHomeo φ f hf Z ((transportHomeo φ f hf Z).symm x)) =
      b' (transportHomeo φ f hf Z ((transportHomeo φ f hf Z).symm x)) at k
    rwa [Homeomorph.apply_symm_apply] at k
  · intro b
    let c : C₀(Z,ℂ) := b
    refine ⟨(c.comp ⟨⟨(transportHomeo φ f hf Z).symm,(transportHomeo φ f hf Z).symm.continuous⟩,
      (transportHomeo φ f hf Z).symm.isClosedEmbedding.tendsto_cocompact⟩ :
        C₀(pullSubspace φ f hf Z,ℂ)),ZeroAtInftyContinuousMap.ext fun z => ?_⟩
    exact congrArg c ((transportHomeo φ f hf Z).symm_apply_apply z)

def transportIso (Z : CocompactSubspace W T) :
    spaceObj (G := V) ℂ (pullSubspace φ f hf Z) ≅ φ.functor.obj (spaceObj (G := W) ℂ Z) :=
  KKCone.isoOfBijective (transportHom φ f hf Z) (transportHom_bijective φ f hf Z)

theorem transportIso_restrict {Z Z' : CocompactSubspace W T} (h : Z ≤ Z') :
    ofHom (Criterion.Haar.restrict (𝕜 := ℂ) (pullSubspace_mono φ f hf h)) ≫
        (transportIso φ f hf Z).hom =
      (transportIso φ f hf Z').hom ≫
        φ.functor.map (ofHom (Criterion.Haar.restrict (𝕜 := ℂ) h)) := by
  have e : φ.functor.map (ofHom (Criterion.Haar.restrict (𝕜 := ℂ) h)) =
      ofHom ((Criterion.Haar.restrict (𝕜 := ℂ) h).pullback φ.toHom φ.continuous_toHom) :=
    pullback_map_ofHom _ _ _
  rw [e]
  change ofHom _ ≫ ofHom (transportHom φ f hf Z) = ofHom (transportHom φ f hf Z') ≫ ofHom _
  exact (ofHom_comp _ _).symm.trans ((congrArg ofHom (EquivHom.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)).trans (ofHom_comp _ _))

variable (D : Obj.{u} ℂ W)

def topTransportStage (Z : CocompactSubspace W T) :
    (spaceObj (G := W) ℂ Z ⟶ D) →+ Top.space (G := V) S (φ.functor.obj D) :=
  (Top.stage (pullSubspace φ f hf Z) (φ.functor.obj D)).comp
    (AddMonoidHom.mk' (fun x => (transportIso φ f hf Z).hom ≫ φ.functor.map x) fun x y => by
      rw [φ.functor.map_add,Preadditive.comp_add])

def topTransport : Top.space (G := W) T D →+ Top.space (G := V) S (φ.functor.obj D) :=
  Top.fromStages (topTransportStage φ f hf D) fun {Z Z'} h x => by
    have e : (transportIso φ f hf Z').hom ≫
          φ.functor.map (ofHom (Criterion.Haar.restrict (𝕜 := ℂ) h) ≫ x) =
        ofHom (Criterion.Haar.restrict (𝕜 := ℂ) (pullSubspace_mono φ f hf h)) ≫
          ((transportIso φ f hf Z).hom ≫ φ.functor.map x) := by
      rw [Functor.map_comp,← Category.assoc,← transportIso_restrict φ f hf h,Category.assoc]
    exact (congrArg (Top.stage _ _) e).trans (Top.step (pullSubspace_mono φ f hf h) _).symm

theorem topTransport_stage (Z : CocompactSubspace W T) (x : spaceObj (G := W) ℂ Z ⟶ D) :
    topTransport φ f hf D (Top.stage Z D x) =
      Top.stage (pullSubspace φ f hf Z) (φ.functor.obj D)
        ((transportIso φ f hf Z).hom ≫ φ.functor.map x) := rfl

theorem topTransport_bijective : Function.Bijective (topTransport φ f hf D) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z => ?_
    refine Top.induction (P := fun y => topTransport φ f hf D y = 0 → y = 0) ?_ z
    intro Z x hx
    obtain ⟨Y,k,hk⟩ := exists_le_of_stage_eq_zero (pullSubspace φ f hf Z) _ hx
    replace hk : ofHom (Criterion.Haar.restrict (𝕜 := ℂ) k) ≫
        (transportIso φ f hf Z).hom ≫ φ.functor.map x = 0 := hk
    let Z' := Z ⊔ pushSubspace φ f hf Y
    have h : Z ≤ Z' := le_sup_left
    have m : Y ≤ pullSubspace φ f hf Z' :=
      (le_pullSubspace_push φ f hf Y).trans (pullSubspace_mono φ f hf le_sup_right)
    have r : Criterion.Haar.restrict (𝕜 := ℂ) (pullSubspace_mono φ f hf h) =
        (Criterion.Haar.restrict (𝕜 := ℂ) m).comp (Criterion.Haar.restrict (𝕜 := ℂ) k) :=
      EquivHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    have t : (transportIso φ f hf Z').hom ≫
        φ.functor.map (ofHom (Criterion.Haar.restrict (𝕜 := ℂ) h) ≫ x) = 0 := by
      rw [Functor.map_comp,← Category.assoc,← transportIso_restrict φ f hf h,Category.assoc,r,
        ofHom_comp,Category.assoc,hk,comp_zero]
    have u : ofHom (Criterion.Haar.restrict (𝕜 := ℂ) h) ≫ x = 0 :=
      φ.functor.map_injective (((cancel_epi (transportIso φ f hf Z').hom).mp
        (t.trans (Eq.symm comp_zero))).trans (φ.functor.map_zero _ _).symm)
    exact (Top.step h x).trans ((congrArg _ u).trans (map_zero _))
  · refine fun z => Top.induction (P := fun y => ∃ a, topTransport φ f hf D a = y) ?_ z
    intro Y w
    let Z := pushSubspace φ f hf Y
    have m : Y ≤ pullSubspace φ f hf Z := le_pullSubspace_push φ f hf Y
    let x := φ.functor.preimage ((transportIso φ f hf Z).inv ≫
      ofHom (Criterion.Haar.restrict (𝕜 := ℂ) m) ≫ w)
    refine ⟨Top.stage Z D x,(topTransport_stage φ f hf D Z x).trans ?_⟩
    have e : (transportIso φ f hf Z).hom ≫ φ.functor.map x =
        ofHom (Criterion.Haar.restrict (𝕜 := ℂ) m) ≫ w := by
      dsimp only [x]
      rw [Functor.map_preimage,Iso.hom_inv_id_assoc]
    exact (congrArg (Top.stage _ _) e).trans (Top.step m w).symm

end Bost.Simplicial
