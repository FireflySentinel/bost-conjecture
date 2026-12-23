module

public import Bost.Criterion.Haar.CompactGreenJulg
public import Bost.Criterion.Haar.CompactGreenJulgClasses
public import Bost.Criterion.Haar.CompactGreenJulgRegularNaturality
public import Bost.Criterion.Haar.CompactGreenJulgNormalizeHaar
public import Bost.Criterion.Haar.CompactGreenJulgScalarCutoff
public import Bost.KK.ScalarIndex.OmegaEquivalence
public import Bost.KK.Pullback
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open CategoryTheory Statement Analytic LocallyCompact MeasureTheory MeasureTheory.Measure KK
open KK.ScalarIndex TopSide

universe u v w z

section ScalarSource

variable {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H] (X : Obj.{z} ℂ H)

local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ H ℂ)
local notation "S" => scalarObj.{z,w} ℂ H
local instance greenScalarLiteralSC : IsometricAction.StronglyContinuous τ := ⟨fun _ => continuous_const⟩

private def greenScalarUp : ℂ →⋆ₙₐ[ℂ] (S).alg.carrier where
  toFun := ULift.up
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

private def greenScalarCycle (c : ContinuousKasparovCycle.{w,0,0,z,z} τ X.alg.action) : (S).Cycle X :=
  c.homPullback (scalarDown.{z,w} ℂ H) (fun _ => le_rfl) (fun _ _ => rfl)

private def greenScalarClasses : ContinuousKasparovHomotopyClasses.{0,w,0,z,z} τ X.alg.action ≃ (S ⟶ X) where
  toFun := ContinuousKasparovHomotopyClasses.pullbackCoefficients (scalarDown.{z,w} ℂ H) (fun _ => le_rfl) (fun _ _ => rfl)
  invFun := ContinuousKasparovHomotopyClasses.pullbackCoefficients
    (greenScalarUp (H := H) : ℂ →⋆ₙₐ[ℂ] (S).alg.carrier) (fun _ => le_rfl) (fun _ _ => rfl)
  left_inv a := by
    rw [ContinuousKasparovHomotopyClasses.pullbackCoefficients_comp]
    have h : (scalarDown.{z,w} ℂ H).comp (greenScalarUp (H := H)) = NonUnitalStarAlgHom.id ℂ ℂ := by
      ext x
      rfl
    simp only [h,ContinuousKasparovHomotopyClasses.pullbackCoefficients_id]
  right_inv a := by
    rw [ContinuousKasparovHomotopyClasses.pullbackCoefficients_comp]
    have h : (greenScalarUp (H := H)).comp (scalarDown.{z,w} ℂ H) = NonUnitalStarAlgHom.id ℂ (S).alg.carrier := by
      ext x
      rfl
    simp only [h,ContinuousKasparovHomotopyClasses.pullbackCoefficients_id]

end ScalarSource

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]

local notation "S" => scalarObj.{max u v,v} ℂ G
local notation "𝒞" => Obj.{max u v} ℂ G
local notation "S₀" => scalarObj.{max u v,0} ℂ singletonGroup
local notation "D" => greenReducedObj μ singletonGroup
local notation "F₀" => reducedLift.{max u v,v} μ 0
local notation "F" => F₀ ⋙ AddCommGrpCat.uliftFunctor.{(max u v)+1}
local notation "Y" => preadditiveCoyoneda.obj (Opposite.op (S))
local notation "q" => (1 : G →* singletonGroup)
local notation "i" => KK.pullback.{max u v} (𝕜 := ℂ) q continuous_const

variable (X : (Obj.{max u v} ℂ G))

local instance greenAssemblyCoeffOrder : PartialOrder X.alg.carrier := CStarAlgebra.spectralOrder _
local instance greenAssemblyCoeffStarOrder : StarOrderedRing X.alg.carrier := CStarAlgebra.spectralOrderedRing _

private def greenProductMap : (S₀ ⟶ D X) →+ (S ⟶ X) where
  toFun a := (i).map a ≫ greenCanonicalClass μ X
  map_zero' := by rw [(i).map_zero,Limits.zero_comp]
  map_add' a b := by rw [(i).map_add,Preadditive.add_comp]

private theorem greenProductMap_hom {X₁ X₂ : 𝒞} (f : EquivHom X₁ X₂) (a : S₀ ⟶ D X₁) :
    greenProductMap μ X₂ (a ≫ ofHom (greenReducedHom μ singletonGroup f)) =
      greenProductMap μ X₁ a ≫ ofHom f := by
  change (i).map (a ≫ ofHom (greenReducedHom μ singletonGroup f)) ≫ greenCanonicalClass μ X₂ = _
  rw [Functor.map_comp,Category.assoc,pullback_map_ofHom]
  have h : (greenReducedHom μ singletonGroup f).pullback q continuous_const=greenReducedHom μ G f := rfl
  rw [h,greenCanonicalClass_natural μ f,← Category.assoc] <;> rfl

private theorem greenProductMap_formula (a : S₀ ⟶ D X) :
    greenProductMap μ X a=greenScalarClasses X (greenForwardClass μ ((greenScalarClasses (D X)).symm a)) := by
  let T := greenReducedObj μ G X
  obtain ⟨d,hd⟩ := Quotient.exists_rep ((greenScalarClasses (D X)).symm a)
  have ha : a = cls (greenScalarCycle (D X) d) :=
    ((greenScalarClasses (D X)).apply_symm_apply a).symm.trans (congrArg (greenScalarClasses (D X)) hd.symm)
  let dS := KK.Uniqueness.saCycle d
  have hS := KK.Uniqueness.saCycle_isSA d
  have hD : (Quotient.mk _ dS : ContinuousKasparovHomotopyClasses
      (IsometricAction.trivial : IsometricAction ℂ singletonGroup ℂ) (D X).alg.action)=Quotient.mk _ d :=
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨KK.Uniqueness.saOperatorHomotopy d⟩))
  have haS : a = cls (greenScalarCycle (D X) dS) := ha.trans (congrArg (greenScalarClasses (D X)) hD.symm)
  rw [← hd,← hD,greenForwardClass_mk μ dS hS,haS]
  let C : T.Cycle X := greenCanonicalCorrespondence μ
  let y : (S).Cycle T := greenScalarCycle T (greenInflatedCycle μ dS)
  let z : (S).Cycle X := greenScalarCycle X (greenForwardCycle μ dS)
  change cls y ≫ cls C = cls z
  obtain ⟨hx,hy,hz,W,hI,hD',hR,hΓ,hG,hK,P,hP,hPos⟩ := greenForwardProduct μ dS hS
  exact comp_eq_of_isKasparovProduct _ _ _ ⟨hx,hy,hz,W,hI,hD',
    fun b x t => hR b.down x t,hΓ,hG,hK,P,hP,fun b => hPos b.down⟩

private theorem greenProductMap_bijective : Function.Bijective (greenProductMap μ X) := by
  have h : ⇑(greenProductMap μ X) = greenScalarClasses X ∘ greenForwardClass μ ∘ (greenScalarClasses (D X)).symm :=
    funext (greenProductMap_formula μ X)
  rw [h]
  exact (greenScalarClasses X).bijective.comp
    (⟨(greenForwardClass_rightInverse μ).injective,(greenForwardClass_leftInverse μ).surjective⟩.comp
      (greenScalarClasses (D X)).symm.bijective)

private def greenProductEquiv : (S₀ ⟶ D X) ≃+ (S ⟶ X) :=
  AddEquiv.ofBijective (greenProductMap μ X) (greenProductMap_bijective μ X)

private def greenAssemblyApp : (Y).obj X ⟶ (F).obj X :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((omega (D X)).comp (greenProductEquiv μ X).symm.toAddMonoidHom))

private theorem greenAssembly_hom {X₁ X₂ : 𝒞} (f : EquivHom X₁ X₂) :
    (Y).map (ofHom f) ≫ greenAssemblyApp μ X₂ =
      greenAssemblyApp μ X₁ ≫ (F).map (ofHom f) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  let b := (greenProductEquiv μ X₁).symm a
  have hb : greenProductMap μ X₁ b=a := (greenProductEquiv μ X₁).apply_symm_apply a
  have h : (greenProductEquiv μ X₂).symm (a ≫ ofHom f) = b ≫ ofHom (greenReducedHom μ singletonGroup f) := by
    apply (greenProductEquiv μ X₂).injective
    rw [AddEquiv.apply_symm_apply]
    change a ≫ ofHom f = greenProductMap μ X₂ (b ≫ ofHom (greenReducedHom μ singletonGroup f))
    rw [greenProductMap_hom μ f b,hb]
  have hf := omega_natural (ofHom (greenReducedHom μ singletonGroup f)) b
  rw [scalarKMap_ofHom] at hf
  apply ULift.down_injective
  change omega (D X₂) ((greenProductEquiv μ X₂).symm (a ≫ ofHom f)) =
    (F₀).map (ofHom f) (omega (D X₁) b)
  rw [h,reducedLift_hom]
  exact hf

private def greenAssemblyNat : Y ⟶ F where
  app X := greenAssemblyApp μ X
  naturality _ _ f := Criterion.naturality (fun X => greenAssemblyApp μ X)
    (fun {_ _} f => greenAssembly_hom μ f) f

section Unit

local notation "B" => GAlgebra.carrier (Obj.alg S)
local notation "e₁" => (ULift.up (1 : ℂ) : B)
local notation "p" => greenConstantCutoff μ e₁
local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local notation "C" => greenCanonicalCorrespondence (β := GAlgebra.action (Obj.alg S)) μ
local notation "E" => KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle C)
local notation "M" => EquivariantHilbertModule.hilbert E
local notation "v" => greenConstantVector (B := B) μ
local notation "I" => selfHomCycle (EquivHom.id (S))

local instance greenAssemblyScalarSC : IsometricAction.StronglyContinuous τ := ⟨fun _ => continuous_const⟩
local instance greenAssemblyScalarCStar : Fact (IsCStar ℂ B) := ⟨(S).admissible.2.1⟩
local instance greenAssemblyScalarOrder : PartialOrder B := CStarAlgebra.spectralOrder _
local instance greenAssemblyScalarStarOrder : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _
local instance greenAssemblyRegular : μ.Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ

private theorem greenAssemblyScalar_leftUnit (b : B) : e₁ * b = b :=
  ULift.down_injective (one_mul b.down)

private theorem greenAssemblyScalar_star : star e₁ = e₁ :=
  ULift.down_injective (star_one ℂ)

private theorem greenAssemblyUnit_square : (p)*(p)=p := by
  change universalRegularHaarComparison (S).alg.action μ (compactScalarHaarIdempotent  (𝕜 := ℂ) μ) *
    universalRegularHaarComparison (S).alg.action μ (compactScalarHaarIdempotent (𝕜 := ℂ) μ) = _
  rw [← map_mul,compactScalarHaarIdempotent_sq] <;> rfl

private theorem greenAssemblyUnit_star : star (p)=p := by
  let b : C(G,B) := ContinuousMap.const G e₁
  have h : greenCoeffStar (S).alg.action b = b := ContinuousMap.ext fun t => by
    change star e₁ = e₁
    exact greenAssemblyScalar_star (G := G)
  change star (universalRegularHaarComparison (S).alg.action μ (compactHaarClass (S).alg.action μ b))= _
  rw [← map_star,← greenCoeffStar_class,h] <;> rfl

local notation "f" => scalarProjectionHom (D (S)) (p) (greenAssemblyUnit_square μ) (greenAssemblyUnit_star μ)
local notation "fG" => EquivHom.pullback q continuous_const f

private def greenUnitPulledCycle : ContinuousKasparovCycle τ (S).alg.action :=
  (C).pullbackCoefficients ((fG).toHom.comp (greenScalarUp (H := G)))
    (fun b => (fG).norm_le (greenScalarUp (H := G) b)) (fun _ _ => rfl)

local notation "c" => greenUnitPulledCycle.{u,v} μ

private theorem greenUnitCycle_commute : Commute (c).operator (scalarCycleProjection (c).toKasparovCycle) :=
  Commute.zero_left _

private theorem greenUnitCycle_fixed (g : G) : (c).E.translate g (c).operator=(c).operator := by
  change (E).translate g 0=0
  exact ((E).conjugationStarAlgHom g).map_zero

local notation "c₀" => greenEssentialCycle (c) (greenUnitCycle_commute μ) (greenUnitCycle_fixed μ)

private theorem greenUnitProjection_range :
    Set.range (scalarCycleProjection (c).toKasparovCycle).val=Set.range (v) := by
  change Set.range ((C).representation ((fG).toHom (greenScalarUp (H := G) 1))) = _
  have h : (fG).toHom (greenScalarUp (H := G) 1)=p := scalarProjectionHom_unit _ _ _ _
  rw [h]
  exact greenConstantCutoff_range μ e₁ (greenAssemblyScalar_leftUnit (G := G))
    (greenAssemblyScalar_star (G := G))

private def greenUnitEquivalence : (I).E.hilbert.V ≃ₗᵢ[ℂ] (c₀).E.hilbert.V where
  toLinearEquiv :=
    { toFun := fun b => ⟨v b,by
        change v b ∈ ((M).fixedVectors (scalarCycleProjection (c).toKasparovCycle) : Set (M).V)
        rw [greenScalarFixedRange (c),greenUnitProjection_range μ]
        exact Set.mem_range_self b⟩
      invFun := fun x => (M).inner (v e₁) x.val
      left_inv b := by
        change (M).inner (v e₁) (v b)=b
        rw [greenConstantVector_inner,greenAssemblyScalar_star (G := G),greenAssemblyScalar_leftUnit (G := G)]
      right_inv x := by
        apply Subtype.ext
        have hx : x.val ∈ Set.range (v) := by
          rw [← greenUnitProjection_range μ,← greenScalarFixedRange (c)]
          exact x.property
        obtain ⟨b,hb⟩ := hx
        change v ((M).inner (v e₁) x.val)=x.val
        rw [← hb,greenConstantVector_inner,greenAssemblyScalar_star (G := G),greenAssemblyScalar_leftUnit (G := G)]
      map_add' a b := by
        apply Subtype.ext
        change v (a+b)=v a+v b
        rw [greenConstantVector,greenConstantVector,greenConstantVector,← map_add] <;> rfl
      map_smul' a b := by
        apply Subtype.ext
        change v (a • b)=a • v b
        rw [greenConstantVector,greenConstantVector,← map_smul] <;> rfl }
  norm_map' b := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (I).E.hilbert.inner_norm,← (c₀).E.hilbert.inner_norm]
    change ‖(M).inner (v b) (v b)‖=‖star b*b‖
    rw [greenConstantVector_inner]

private def greenUnitCycleEquiv : KK.Group.CycleEquiv (I).toKasparovCycle (greenScalarCycle (S) (c₀)).toKasparovCycle where
  map := (greenUnitEquivalence μ).toContinuousLinearEquiv
  right x b := Subtype.ext (greenConstantVector_right μ x b).symm
  inner x y := greenConstantVector_inner μ x y
  action g x := Subtype.ext (greenConstantVector_fixed μ g x).symm
  grading x := by
    apply Subtype.ext
    rfl
  representation a x := by
    apply Subtype.ext
    change v (a*x)=a.down • v x
    change v (a.down • x)=a.down • v x
    rw [greenConstantVector,greenConstantVector,← map_smul] <;> rfl
  operator x := by
    apply Subtype.ext
    change v (0:B)=(0 : (M).V)
    change (greenContinuousEmbed μ) (0 : C(G,B))=0
    rw [map_zero]

private theorem greenProductMap_unit : greenProductMap μ (S) (ofHom (f))=𝟙 (S) := by
  change (i).map (ofHom (f)) ≫ cls (C) = _
  rw [pullback_map_ofHom,ofHom_comp_cls_pullback (fG) (C) (star_zero _)
    (greenCanonicalCorrespondence_essential μ)]
  have h : cls (greenScalarCycle (S) (c₀))=cls (greenScalarCycle (S) (c)) :=
    congrArg (greenScalarClasses (S)) (greenEssentialClass (c) (greenUnitCycle_commute μ) (greenUnitCycle_fixed μ))
  have h₀ : cls (I)=cls (greenScalarCycle (S) (c₀)) := (greenUnitCycleEquiv μ).mk_eq
  have h₁ : (greenScalarCycle (S) (c)) = (C).homPullback (fG).toHom (fG).norm_le (fG).equivariant := by
    unfold greenScalarCycle greenUnitPulledCycle
    rfl
  rw [h₁] at h
  rw [← h,← h₀,← ofHom_eq_cls_selfHomCycle,ofHom_id]

private theorem greenAssembly_unit :
    (greenAssemblyNat μ).app (S) (𝟙 (S))=ULift.up (idealIdempotentKZero (p) (greenAssemblyUnit_square μ)) := by
  have hp := omega_projection (D (S)) (p) (greenAssemblyUnit_square μ) (greenAssemblyUnit_star μ)
  have h : (greenProductEquiv μ (S)).symm (𝟙 (S))=ofHom (f) := by
    apply (greenProductEquiv μ (S)).injective
    rw [AddEquiv.apply_symm_apply]
    exact (greenProductMap_unit μ).symm
  change ULift.up (omega (D (S)) ((greenProductEquiv μ (S)).symm (𝟙 (S)))) = _
  rw [h,hp]

private theorem greenReducedComparison_hom (A : 𝒞) :
    (reducedComparison μ A).hom = (universalRegularHaarComparison A.alg.action μ).toNonUnitalAlgHom := by
  obtain ⟨A₀,rfl⟩ : ∃ A₀, canonicalObj A₀ = A := ⟨A,canonicalObj_eq A⟩
  rw [reducedComparison_canonical] <;> rfl

private theorem greenPointScalar_reducedCutoff :
    (F₀).map (compactPointScalarIso (𝕜 := ℂ) (G := G)).hom
      ((reducedComparisonNat μ 0).app _ (point μ ℂ (compactPointStage.{max u v} (G := G)))) =
      idealIdempotentKZero (p) (greenAssemblyUnit_square μ) := by
  let Z := spaceObj ℂ (compactPointStage.{max u v} (G := G))
  let e := compactPointScalarIso (𝕜 := ℂ) (G := G)
  let k := point μ ℂ (compactPointStage.{max u v} (G := G))
  have hh := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    ((reducedComparisonNat μ 0).naturality (X := Z) (Y := S) e.hom)) k
  change (reducedComparisonNat μ 0).app (S) ((lift μ 0).map e.hom k) =
    (F₀).map e.hom ((reducedComparisonNat μ 0).app Z k) at hh
  rw [← hh]
  change (reducedComparisonNat μ 0).app (S) ((lift μ 0).map (ofHom (compactPointEval (𝕜 := ℂ) (G := G))) k) = _
  rw [compactPointEval_cutoff]
  change nonUnitalKComparisonMap (reducedComparison μ (S)).hom (reducedComparison μ (S)).continuous 0
    (idealIdempotentKZero (compactScalarHaarIdempotent μ) (compactScalarHaarIdempotent_sq μ)) = _
  exact map_idealIdempotentKZero_eq _ _ _ _ _ _
    (DFunLike.congr_fun (greenReducedComparison_hom μ S) (compactScalarHaarIdempotent μ))

private theorem greenAssembly_point :
    (greenAssemblyNat μ).app _ (compactPointScalarIso (𝕜 := ℂ) (G := G)).inv =
      ULift.up ((reducedComparisonNat μ 0).app _ (point μ ℂ (compactPointStage.{max u v} (G := G)))) := by
  let Z := spaceObj ℂ (compactPointStage.{max u v} (G := G))
  let e : Z ≅ S := compactPointScalarIso (𝕜 := ℂ) (G := G)
  let k := (reducedComparisonNat μ 0).app Z (point μ ℂ (compactPointStage.{max u v} (G := G)))
  let ψ := greenAssemblyNat μ
  have hh := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (ψ.naturality e.hom)) e.inv
  change ψ.app (S) (e.inv ≫ e.hom) = ULift.up ((F₀).map e.hom (ψ.app Z e.inv).down) at hh
  rw [e.inv_hom_id,greenAssembly_unit μ] at hh
  have hm : IsIso ((F₀).map e.hom) := ((F₀).mapIso e).isIso_hom
  apply ULift.down_injective
  apply ((ConcreteCategory.isIso_iff_bijective ((F₀).map e.hom)).mp hm).injective
  exact (congrArg ULift.down hh).symm.trans (greenPointScalar_reducedCutoff μ).symm

end Unit

private theorem greenAssemblyApp_bijective : Function.Bijective ((greenAssemblyNat μ).app X) :=
  Equiv.ulift.symm.bijective.comp
    ((omega_bijective (D X)).comp (greenProductEquiv μ X).symm.bijective)

private theorem compactAssembly_bijective_probability
    {Z : Type (max u v)} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [SecondCountableTopology Z] [MulAction G Z] [ContinuousSMul G Z] [ProperSMul G Z]
    (hZ : IsEGModel G Z) : Function.Bijective (assembly μ Z X) := by
  apply (compactAssembly_bijective_iff_point μ X hZ).mpr
  let P := spaceObj ℂ (compactPointStage.{max u v} (G := G))
  let e : P ≅ S := compactPointScalarIso (𝕜 := ℂ) (G := G)
  let ψ := greenAssemblyNat μ
  let k := (reducedComparisonNat μ 0).app P (point μ ℂ (compactPointStage.{max u v} (G := G)))
  let a : (P ⟶ X) → (F₀).obj X := fun x => (F₀).map x k
  let b : (P ⟶ X) → (S ⟶ X) := fun x => e.inv ≫ x
  have h : Equiv.ulift.symm ∘ a = ⇑(ψ.app X) ∘ b := by
    funext x
    have hh := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (ψ.naturality x)) e.inv
    change ψ.app X (e.inv ≫ x) = ULift.up ((F₀).map x (ψ.app P e.inv).down) at hh
    rw [greenAssembly_point μ] at hh
    exact hh.symm
  have hb : Function.Bijective b := by
    refine ⟨(fun {_ _} h' => by
      have h'' := congrArg (fun y => e.hom ≫ y) h'
      change e.hom ≫ e.inv ≫ _ = e.hom ≫ e.inv ≫ _ at h''
      simpa only [← Category.assoc,e.hom_inv_id,Category.id_comp] using h''),fun y => ⟨e.hom ≫ y,?_⟩⟩
    change e.inv ≫ e.hom ≫ y = y
    rw [← Category.assoc,e.inv_hom_id,Category.id_comp]
  apply (Function.Bijective.of_comp_iff' Equiv.ulift.symm.bijective a).mp
  rw [h]
  exact (greenAssemblyApp_bijective μ X).comp hb

end Bost.Criterion.Haar

namespace Bost.Criterion.Haar

open Statement Analytic MeasureTheory MeasureTheory.Measure KK KK.ScalarIndex

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

theorem compactAssembly_bijective
    {Z : Type (max u v)} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [SecondCountableTopology Z] [MulAction G Z] [ContinuousSMul G Z] [ProperSMul G Z]
    (X : Obj.{max u v} ℂ G) (hZ : IsEGModel G Z) : Function.Bijective (assembly μ Z X) := by
  let ν := compactNormalizedHaar μ
  let : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  exact (assembly_bijective_normalized_iff μ X).mpr
    (compactAssembly_bijective_probability ν X hZ)

end Bost.Criterion.Haar
