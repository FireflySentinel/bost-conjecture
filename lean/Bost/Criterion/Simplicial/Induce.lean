module

public import Bost.Criterion.Haar.StageMap
public import Bost.MeyerNest.ClosedInductionCoproduct

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Topology Filter
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact Lafforgue.Dirac MeyerNest Criterion.Haar
  Criterion.Haar.Top

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

local instance inducedTopLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

attribute [local instance] Top.group

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hH
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S] in
theorem compactSpace_cocompact (X : CocompactSubspace H S) : CompactSpace X := by
  obtain ⟨K,hK,h⟩ := X.exists_isCompact_cover
  refine ⟨?_⟩
  have he : (fun p : H × X => p.1 • p.2) '' (univ ×ˢ K) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨g,hg⟩ := h y
    exact ⟨(g,g⁻¹ • y),⟨mem_univ _,hg⟩,smul_inv_smul g y⟩
  rw [← he]
  exact (isCompact_univ.prod hK).image continuous_smul

variable (X : CocompactSubspace H S) (Z : CocompactSubspace G S)
  (h : ∀ (g : G) (x : X), g • (x : S) ∈ Z)

def orbitPoint : C(G × X,Z) :=
  ⟨fun p => ⟨p.1 • (p.2 : S),h p.1 p.2⟩,
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

def pullValue (f : C₀(Z,ℂ)) (g : G) : C₀(X,ℂ) :=
  haveI := compactSpace_cocompact H X
  ⟨((f : C(Z,ℂ)).comp (orbitPoint H X Z h)).curry g,by
    rw [cocompact_eq_bot]
    exact tendsto_bot⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S] hH in
theorem pullValue_apply (f : C₀(Z,ℂ)) (g : G) (x : X) :
    pullValue H X Z h f g x = f ⟨g • (x : S),h g x⟩ := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S] hH in
theorem continuous_pullValue (f : C₀(Z,ℂ)) : Continuous (pullValue H X Z h f) := by
  have := compactSpace_cocompact H X
  refine (ZeroAtInftyContinuousMap.isometry_toBCF.isEmbedding.continuous_iff).mpr ?_
  exact (ContinuousMap.isometryEquivBoundedOfCompact X ℂ).continuous.comp
    ((f : C(Z,ℂ)).comp (orbitPoint H X Z h)).curry.continuous

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S] hH in
theorem norm_pullValue_le (f : C₀(Z,ℂ)) (g : G) : ‖pullValue H X Z h f g‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
    f.toBCF.norm_coe_le_norm _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] hH in
theorem pullValue_vanishes (f : C₀(Z,ℂ)) :
    VanishesModulo H fun g => ‖pullValue H X Z h f g‖ := by
  intro ε hε
  have := compactSpace_cocompact H X
  have hf : ∀ᶠ z : Z in cocompact Z, ‖f z‖ < ε / 2 := by
    have k := Metric.tendsto_nhds.mp f.zero_at_infty' (ε / 2) (half_pos hε)
    simpa only [dist_zero_right] using! k
  obtain ⟨C,hC,hsub⟩ := mem_cocompact.mp hf
  let D : Set S := range fun x : X => (x : S)
  have hD : IsCompact D := isCompact_range continuous_subtype_val
  let K : Set G := {g | (g • D ∩ Subtype.val '' C).Nonempty}
  have hK : IsCompact K :=
    ProperSMul.isCompact_setOfPred_inter_nonempty hD (hC.image continuous_subtype_val)
  refine ⟨QuotientGroup.mk '' K,hK.image QuotientGroup.continuous_mk,fun g hg => ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change ‖pullValue H X Z h f g‖ ≤ ε / 2
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x => ?_
  refine (show ‖f ⟨g • (x : S),h g x⟩‖ < ε / 2 from hsub fun hm => hg ?_).le
  exact ⟨g,⟨g • (x : S),smul_mem_smul_set ⟨x,rfl⟩,_,hm,rfl⟩,rfl⟩

def pullInduced (f : C₀(Z,ℂ)) :
    Induced H (spaceObj (G := H) ℂ X).alg.action :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (pullValue H X Z h f)
      (continuous_pullValue H X Z h f) ‖f‖ (norm_pullValue_le H X Z h f),fun g l => by
    refine ZeroAtInftyContinuousMap.ext fun x => ?_
    change f ⟨(g * (l : G)) • (x : S),h _ x⟩ = f ⟨g • ((l⁻¹)⁻¹ • x : X).val,h g _⟩
    refine congrArg f (Subtype.ext ?_)
    change (g * (l : G)) • (x : S) = g • ((l⁻¹)⁻¹ : H) • (x : S)
    rw [inv_inv,mul_smul]
    rfl,pullValue_vanishes H X Z h f⟩

def inducedPull :
    EquivHom (spaceObj (G := G) ℂ Z) ((spaceObj (G := H) ℂ X).ind H) where
  toHom := {
    toFun := fun f => pullInduced H X Z h (show C₀(Z,ℂ) from f)
    map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_add' := fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_mul' := fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_smul' := fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      ZeroAtInftyContinuousMap.ext fun _ => rfl)
    map_star' := fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      ZeroAtInftyContinuousMap.ext fun _ => rfl) }
  equivariant k f := by
    refine Subtype.ext (BoundedContinuousFunction.ext fun g =>
      ZeroAtInftyContinuousMap.ext fun x => ?_)
    change (show C₀(Z,ℂ) from f) (k⁻¹ • (⟨g • (x : S),h g x⟩ : Z)) =
      (show C₀(Z,ℂ) from f) ⟨(k⁻¹ * g) • (x : S),h _ x⟩
    refine congrArg (show C₀(Z,ℂ) from f) (Subtype.ext ?_)
    change k⁻¹ • g • (x : S) = (k⁻¹ * g) • (x : S)
    rw [mul_smul]

include hc in
omit hH [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] in
theorem exists_orbitStage (X : CocompactSubspace H S) :
    ∃ Z : CocompactSubspace G S, ∀ (g : G) (x : X), g • (x : S) ∈ Z := by
  have := compactSpace_cocompact H X
  obtain ⟨Z,hZ⟩ := CocompactSubspace.exists_le_of_isCompact (G := G)
    (isCompact_range (continuous_subtype_val : Continuous fun x : X => (x : S)))
  exact ⟨Z,fun g x => Z.smul_mem g (hZ ⟨x,rfl⟩)⟩

theorem inducedPull_restrict (Z' : CocompactSubspace G S) (k : Z ≤ Z')
    (h' : ∀ (g : G) (x : X), g • (x : S) ∈ Z') :
    (Criterion.Haar.restrict (𝕜 := ℂ) k).comp (inducedPull H X Z h) = inducedPull H X Z' h' :=
  EquivHom.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)

theorem inducedPull_sub {X' : CocompactSubspace H S} (k : X ≤ X') (Z : CocompactSubspace G S)
    (h : ∀ (g : G) (x : X), g • (x : S) ∈ Z) (h' : ∀ (g : G) (x : X'), g • (x : S) ∈ Z) :
    (inducedPull H X' Z h').comp
        (ClosedInduction.indHom H (Criterion.Haar.restrict (𝕜 := ℂ) k)) =
      inducedPull H X Z h :=
  EquivHom.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
  (B : Obj.{max u v} ℂ H)

def inducedStage (X : CocompactSubspace H S) :
    (spaceObj (G := H) ℂ X ⟶ B) →+ space (G := G) S (B.ind H) :=
  let Z := (exists_orbitStage (G := G) H X).choose
  let q := inducedPull H X Z (exists_orbitStage (G := G) H X).choose_spec
  AddMonoidHom.mk' (fun x => stage Z (B.ind H)
    (ofHom q ≫ (ClosedInduction.indFunctor H μ).map x)) fun x y =>
      (congrArg (fun z => stage Z (B.ind H) (ofHom q ≫ z))
        ((ClosedInduction.indFunctor H μ).map_add (f := x) (g := y))).trans
          ((congrArg (stage Z (B.ind H)) (Preadditive.comp_add _ _ _ _ _ _)).trans (map_add _ _ _))

theorem inducedStage_eq (X : CocompactSubspace H S) (Z : CocompactSubspace G S)
    (h : ∀ (g : G) (x : X), g • (x : S) ∈ Z) (x : spaceObj (G := H) ℂ X ⟶ B) :
    inducedStage H μ B X x =
      stage Z (B.ind H) (ofHom (inducedPull H X Z h) ≫ (ClosedInduction.indFunctor H μ).map x) := by
  have key : ∀ (Z₁ Z₂ : CocompactSubspace G S) (k : Z₁ ≤ Z₂)
      (h₁ : ∀ (g : G) (x : X), g • (x : S) ∈ Z₁) (h₂ : ∀ (g : G) (x : X), g • (x : S) ∈ Z₂),
      stage Z₁ (B.ind H) (ofHom (inducedPull H X Z₁ h₁) ≫ (ClosedInduction.indFunctor H μ).map x) =
        stage Z₂ (B.ind H)
          (ofHom (inducedPull H X Z₂ h₂) ≫ (ClosedInduction.indFunctor H μ).map x) := by
    intro Z₁ Z₂ k h₁ h₂
    rw [step k]
    exact congrArg (stage Z₂ (B.ind H)) ((Category.assoc _ _ _).symm.trans
      (congrArg (fun z => z ≫ (ClosedInduction.indFunctor H μ).map x)
        ((ofHom_comp _ _).symm.trans (congrArg ofHom (inducedPull_restrict H X Z₁ h₁ Z₂ k h₂)))))
  let Z₀ := (exists_orbitStage (G := G) H X).choose
  have h₀ := (exists_orbitStage (G := G) H X).choose_spec
  have hu (g : G) (x : X) : g • (x : S) ∈ Z₀ ⊔ Z :=
    (show Z₀ ≤ Z₀ ⊔ Z from le_sup_left) (h₀ g x)
  exact (key Z₀ (Z₀ ⊔ Z) le_sup_left h₀ hu).trans (key Z (Z₀ ⊔ Z) le_sup_right h hu).symm

def inducedTop : space (G := H) S B →+ space (G := G) S (B.ind H) :=
  fromStages (inducedStage H μ B) (fun {X X'} k x => by
    let Z := (exists_orbitStage (G := G) H X').choose
    have h' := (exists_orbitStage (G := G) H X').choose_spec
    have h (g : G) (y : X) : g • (y : S) ∈ Z := h' g ⟨y.val,k y.prop⟩
    rw [inducedStage_eq H μ B X' Z h',inducedStage_eq H μ B X Z h,
      (ClosedInduction.indFunctor H μ).map_comp,ClosedInduction.indFunctor_ofHom]
    exact congrArg (stage Z (B.ind H)) ((Category.assoc _ _ _).symm.trans
      (congrArg (fun z => z ≫ (ClosedInduction.indFunctor H μ).map x)
        ((ofHom_comp _ _).symm.trans (congrArg ofHom (inducedPull_sub H X k Z h h'))))))

theorem inducedTop_stage (X : CocompactSubspace H S) (Z : CocompactSubspace G S)
    (h : ∀ (g : G) (x : X), g • (x : S) ∈ Z) (x : spaceObj (G := H) ℂ X ⟶ B) :
    inducedTop H μ B (stage X B x) =
      stage Z (B.ind H) (ofHom (inducedPull H X Z h) ≫ (ClosedInduction.indFunctor H μ).map x) :=
  inducedStage_eq H μ B X Z h x

theorem inducedTop_natural {B' : Obj.{max u v} ℂ H} (α : B ⟶ B') (y : space (G := H) S B) :
    inducedTop H μ B' (Top.map (G := H) S α y) =
      Top.map (G := G) S ((ClosedInduction.indFunctor H μ).map α) (inducedTop H μ B y) := by
  refine Top.induction (P := fun w => inducedTop H μ B' (Top.map (G := H) S α w) =
    Top.map (G := G) S ((ClosedInduction.indFunctor H μ).map α) (inducedTop H μ B w)) ?_ y
  intro X x
  obtain ⟨Z,h⟩ := exists_orbitStage (G := G) H X
  rw [Top.map_stage,inducedTop_stage H μ B' X Z h,inducedTop_stage H μ B X Z h]
  exact (congrArg (fun z => stage Z (B'.ind H) (ofHom (inducedPull H X Z h) ≫ z))
    ((ClosedInduction.indFunctor H μ).map_comp x α)).trans
      ((congrArg (stage Z (B'.ind H)) (Category.assoc _ _ _).symm).trans (Top.map_stage _ _ _).symm)

end Bost.Simplicial
