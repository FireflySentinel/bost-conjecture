module

public import Bost.Criterion.Haar.CompactGreenJulgFixedModule
public import Bost.Criterion.Haar.CompactGreenJulgTensorPairing
public import Bost.KK.Existence.TensorGrading
public import Bost.Criterion.Haar.CompactGreenJulgFixedProjection
public import Bost.LocallyCompact.KasparovGroupRestriction
public import Bost.KK.Relations
public import Bost.Analytic.HilbertModuleMixedIdeal

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B] {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]

local instance greenInverseRegularMeasure : μ.Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ

local instance greenInverseBaseCStar : Fact (IsCStar ℂ B) := ⟨cstar_isCStar_generic B⟩

local notation "R" => UniversalReducedHaarCrossedProduct β μ
local notation "τR" => (IsometricAction.trivial : IsometricAction ℂ G ↥R)
local notation "ρ" => faithfulCoefficientRepresentation B
local notation "ρn" => NonUnitalStarAlgHom.toNonUnitalAlgHom ρ
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "hstar" => map_star ρ
local notation "hiso" => NonUnitalStarAlgHom.norm_map ρ (faithfulCoefficientRepresentation_injective B)
local instance greenInverseReducedCStar : NonUnitalCStarAlgebra ↥R :=
  universalReducedHaarCStarAlgebra β μ
local instance greenInverseReducedOrder : PartialOrder ↥R := CStarAlgebra.spectralOrder _
local instance greenInverseReducedStarOrder : StarOrderedRing ↥R := CStarAlgebra.spectralOrderedRing _
local instance greenInverseReducedIsCStar : Fact (IsCStar ℂ ↥R) :=
  ⟨cstar_isCStar_generic ↥R⟩

def greenCanonicalCorrespondence : ContinuousKasparovCycle τR β :=
  greenCompactCorrespondence β μ ρn hρ hstar hiso

local notation "Eᵣ" => greenRegularEquivariant β μ
local notation "Jᵣ" => greenContinuousEmbed (𝕜 := ℂ) (B := B) μ
local instance greenCanonicalCoeffReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
local instance greenCanonicalCoeffTower : IsScalarTower ℝ ℂ B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance greenCanonicalModuleReal : NormedSpace ℝ (Eᵣ).hilbert.V :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance greenCanonicalModuleTower : IsScalarTower ℝ ℂ (Eᵣ).hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

theorem greenCanonicalCorrespondence_tensor (b d : C(G,B)) :
    greenTensorValue β (Eᵣ) μ (Jᵣ b) d =
      (greenCanonicalCorrespondence (β := β) μ).representation
        (greenReducedCoefficient β μ ρn hρ hstar (greenCrossedVector β b)) (Jᵣ d) := by
  let K := greenInvariantKernel β (greenCrossedVector β b)
  let W : C(G × G,B) := ⟨fun p => K (p.2,p.1) * d p.1,
    (K.continuous.comp (continuous_snd.prodMk continuous_fst)).mul (d.continuous.comp continuous_fst)⟩
  let j : C(G,B) →L[ℂ] (Eᵣ).hilbert.V := (Jᵣ).mkContinuous 1 (fun z => by
    rw [one_mul]
    exact greenContinuousEmbed_norm_le μ z)
  let J := j.restrictScalars ℝ
  have hW : Integrable W.curry μ := W.curry.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hK (s t : G) : K (s,t) = β t⁻¹ (b (s*t⁻¹)) := by
    change β s⁻¹ (β (s*t⁻¹) (b (s*t⁻¹))) = _
    rw [← β.mul_apply,inv_mul_cancel_left]
  have hI : (∫ t, W.curry t ∂μ) = greenKernelIntegral (𝕜 := ℂ) μ K d := by
    ext s
    exact (ContinuousMap.evalCLM ℝ s).integral_comp_comm hW
  calc
    _ = ∫ t, J (W.curry t) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      change (Eᵣ).hilbert.right (d t) (greenRegularActionCLM β μ t⁻¹ (Jᵣ b)) = Jᵣ (W.curry t)
      rw [greenRegularActionCLM_embed,greenContinuousEmbed_right]
      apply congrArg (Jᵣ)
      exact ContinuousMap.ext fun s => congrArg (fun a => a * d t) (hK s t).symm
    _ = J (∫ t, W.curry t ∂μ) := J.integral_comp_comm hW
    _ = Jᵣ (greenKernelIntegral (𝕜 := ℂ) μ K d) := congrArg J hI
    _ = _ := by
      change _ = (greenReducedOperatorCLM β μ ρn hρ hstar hiso
        (greenReducedCoefficient β μ ρn hρ hstar (greenCrossedVector β b))).val (Jᵣ d)
      rw [greenReducedOperatorCLM_apply]
      exact (greenKernelOperator_embed μ K d).symm

theorem greenCanonicalCorrespondence_essential :
    Dense (Submodule.span ℂ (range fun p : ↥R × (Eᵣ).hilbert.V =>
      (greenCanonicalCorrespondence (β := β) μ).representation p.1 p.2) : Set (Eᵣ).hilbert.V) := by
  let C := greenCanonicalCorrespondence (β := β) μ
  let S := Submodule.span ℂ (range fun p : ↥R × (Eᵣ).hilbert.V => C.representation p.1 p.2)
  have hx (x : (Eᵣ).hilbert.V) (d : C(G,B)) : greenTensorValue β (Eᵣ) μ x d ∈ S.topologicalClosure := by
    let T := greenTensorValueLeft β (Eᵣ) μ d
    refine (greenContinuousEmbed_dense (𝕜 := ℂ) (B := B) μ).induction_on x
      (S.isClosed_topologicalClosure.preimage T.continuous) fun b => ?_
    change greenTensorValue β (Eᵣ) μ (Jᵣ b) d ∈ S.topologicalClosure
    rw [greenCanonicalCorrespondence_tensor]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_,Jᵣ d),rfl⟩)
  have hd := greenTensorValue_denseSpan β (Eᵣ) μ C.countablyGenerated
  apply dense_closure.mp
  apply hd.mono
  rw [← Submodule.topologicalClosure_coe]
  exact Submodule.span_le.mpr (by rintro _ ⟨⟨x,d⟩,rfl⟩; exact hx x d)

local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
variable (c : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β)
  [c.E.StronglyContinuous]

local notation "Q" => greenFixedModule μ c.E
local notation "C" => ContinuousKasparovCycle.toKasparovCycle (greenCanonicalCorrespondence (β := β) μ)
local notation "J" => greenContinuousEmbed (𝕜 := ℂ) (B := B) μ

local notation "N" => c.E

local notation "W" => KasparovCycle.tensorHilbert C Q

def greenInverseTensorSource (p : (N).hilbert.V × C(G,B)) : (W).V :=
  (C).generalTensorCreation Q (greenFixedVector μ c.E p.1) (J p.2)

def greenInverseTensorTarget (p : (N).hilbert.V × C(G,B)) : (N).hilbert.V :=
  greenTensorValue β N μ p.1 p.2

private theorem dense_span_bilinear_family {L₁ L₂ L₃ P₁ P₂ : Type*}
    [NormedAddCommGroup L₁] [NormedSpace ℂ L₁] [NormedAddCommGroup L₂] [NormedSpace ℂ L₂]
    [NormedAddCommGroup L₃] [NormedSpace ℂ L₃]
    (L : L₁ →L[ℂ] L₂ →L[ℂ] L₃) (hL : Dense (Submodule.span ℂ (range fun p : L₁ × L₂ => L p.1 p.2) : Set L₃))
    (u : P₁ → L₁) (v : P₂ → L₂) (hu : DenseRange u) (hv : DenseRange v) :
    Dense (Submodule.span ℂ (range fun p : P₁ × P₂ => L (u p.1) (v p.2)) : Set L₃) := by
  let S := (Submodule.span ℂ (range fun p : P₁ × P₂ => L (u p.1) (v p.2))).topologicalClosure
  let F : L₁ × L₂ → L₃ := fun p => L p.1 p.2
  have hF : Continuous F := (L.continuous.comp continuous_fst).clm_apply continuous_snd
  have hd := hu.prodMap hv
  have hs : Submodule.span ℂ (range F) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    have hm : range (Prod.map u v) ⊆ F ⁻¹' (S : Set L₃) := by
      rintro _ ⟨q,rfl⟩
      change L (u q.1) (v q.2) ∈ S
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨q,rfl⟩)
    exact closure_minimal hm ((Submodule.isClosed_topologicalClosure _).preimage hF) (hd p)
  apply dense_closure.mp
  exact hL.mono (fun _ h => hs h)

theorem greenInverseTensorSource_dense :
    Dense (Submodule.span ℂ (range (greenInverseTensorSource μ c)) : Set (W).V) :=
  dense_span_bilinear_family ((C).generalTensorCreation Q) ((C).generalTensorCreation_dense Q)
    (greenFixedVector μ c.E) J (greenFixedVector_dense μ c.E) (greenContinuousEmbed_dense (𝕜 := ℂ) (B := B) μ)

omit [SecondCountableTopology G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B] [β.StronglyContinuous] [β.PreservesStar] [μ.InnerRegular] in
theorem greenInverseTensorTarget_dense :
    Dense (Submodule.span ℂ (range (greenInverseTensorTarget μ c)) : Set (N).hilbert.V) := by
  exact greenTensorValue_denseSpan β N μ c.countablyGenerated

theorem greenInverseTensor_pairing (p q : (N).hilbert.V × C(G,B)) :
    (N).hilbert.inner (greenInverseTensorTarget μ c p) (greenInverseTensorTarget μ c q) =
      (W).inner (greenInverseTensorSource μ c p) (greenInverseTensorSource μ c q) := by
  have h := (C).generalTensorCreation_inner Q (greenFixedVector μ c.E p.1)
    (greenFixedVector μ c.E q.1) (J p.2) (J q.2)
  have hr := greenFixedVector_inner μ c.E p.1 q.1
  have hPair := greenTensorValue_inner_regular β μ ρn hρ hstar hiso N p.1 q.1 p.2 q.2
  have hOp := congrArg (fun a : ↥R => (C).E.hilbert.inner (J p.2) ((C).representation a (J q.2))) hr
  exact hPair.trans (hOp.symm.trans h.symm)

def greenInverseTensorEquiv : (W).V ≃ₗᵢ[ℂ] (N).hilbert.V :=
  HilbertModule.equivalenceOfSpanningFamily (W) (N).hilbert
    (greenInverseTensorSource μ c) (greenInverseTensorTarget μ c)
    (greenInverseTensorSource_dense μ c) (greenInverseTensorTarget_dense μ c)
    (greenInverseTensor_pairing μ c)


theorem greenInverseTensorEquiv_apply (x : (N).hilbert.V) (b : C(G,B)) :
    greenInverseTensorEquiv μ c (greenInverseTensorSource μ c (x,b)) =
      greenInverseTensorTarget μ c (x,b) :=
  HilbertModule.equivalenceOfSpanningFamily_apply _ _ _ _ _ _ _ _

theorem greenInverseTensorEquiv_inner (x y : (W).V) :
    (N).hilbert.inner (greenInverseTensorEquiv μ c x) (greenInverseTensorEquiv μ c y) = (W).inner x y :=
  HilbertModule.equivalenceOfSpanningFamily_inner _ _ _ _ _ _ _ x y

theorem greenInverseTensorEquiv_right (x : (W).V) (b : B) :
    greenInverseTensorEquiv μ c ((W).right b x) =
      (N).hilbert.right b (greenInverseTensorEquiv μ c x) :=
  HilbertModule.equivalenceOfSpanningFamily_right _ _ _ _ _ _ _ x b

def greenFixedTrivialAction : EquivariantHilbertModule τR where
  hilbert := Q
  act _ := LinearIsometryEquiv.refl ℂ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_right _ _ _ := rfl
  act_inner _ _ _ := rfl

private theorem greenInverseTensor_ext {U V : (W).V →L[ℂ] (N).hilbert.V}
    (h : ∀ x b, U (greenInverseTensorSource μ c (x,b)) = V (greenInverseTensorSource μ c (x,b))) :
    U=V := by
  apply ContinuousLinearMap.ext_on (greenInverseTensorSource_dense μ c)
  rintro _ ⟨⟨x,b⟩,rfl⟩
  exact h x b

theorem greenInverseTensorEquiv_action (g : G) (z : (W).V) :
    greenInverseTensorEquiv μ c (((C).tensorEquivariant (greenFixedTrivialAction μ c)).act g z) =
      c.E.act g (greenInverseTensorEquiv μ c z) := by
  let e := (greenInverseTensorEquiv μ c).toLinearIsometry.toContinuousLinearMap
  let u := ((C).tensorEquivariant (greenFixedTrivialAction μ c)).act g
  let v := c.E.act g
  have h : e.comp u.toLinearIsometry.toContinuousLinearMap =
      v.toLinearIsometry.toContinuousLinearMap.comp e := by
    apply greenInverseTensor_ext μ c
    intro x b
    change e ((C).tensorActCLM (greenFixedTrivialAction μ c) g
      ((C).generalTensorCreation Q (greenFixedVector μ c.E x) (J b))) =
        v (e (greenInverseTensorSource μ c (x,b)))
    rw [(C).tensorActCLM_creation]
    change e ((C).generalTensorCreation Q (greenFixedVector μ c.E x)
      (greenRegularActionCLM β μ g (J b))) = _
    rw [greenRegularActionCLM_embed]
    change greenInverseTensorEquiv μ c (greenInverseTensorSource μ c (x,greenRegularRightTranslate β g b)) =
      v (greenInverseTensorEquiv μ c (greenInverseTensorSource μ c (x,b)))
    rw [greenInverseTensorEquiv_apply,greenInverseTensorEquiv_apply]
    let : IsMulRightInvariant μ := compactHaarProbability_isMulRightInvariant μ
    exact (greenTensorValue_equivariant β c.E μ g x b).symm
  exact DFunLike.congr_fun h z



theorem greenInverseTensorEquiv_amp (F : (Q).adjointable) (T : (N).hilbert.adjointable)
    (hF : ∀ x, F.val (greenFixedVector μ c.E x) = greenFixedVector μ c.E (T.val x))
    (hT : ∀ g x, T.val (c.E.act g x) = c.E.act g (T.val x)) (z : (W).V) :
    greenInverseTensorEquiv μ c (((C).tensorAmp Q F).val z) = T.val (greenInverseTensorEquiv μ c z) := by
  let e := (greenInverseTensorEquiv μ c).toLinearIsometry.toContinuousLinearMap
  have h : e.comp ((C).tensorAmp Q F).val = T.val.comp e := by
    apply greenInverseTensor_ext μ c
    intro x b
    change e (((C).tensorAmp Q F).val ((C).generalTensorCreation Q (greenFixedVector μ c.E x) (J b))) =
      T.val (e (greenInverseTensorSource μ c (x,b)))
    rw [(C).tensorAmp_creation,hF]
    change greenInverseTensorEquiv μ c (greenInverseTensorSource μ c (T.val x,b)) =
      T.val (greenInverseTensorEquiv μ c (greenInverseTensorSource μ c (x,b)))
    rw [greenInverseTensorEquiv_apply,greenInverseTensorEquiv_apply]
    exact (greenTensorValue_operator β μ c.E T hT x b).symm
  exact DFunLike.congr_fun h z

private theorem greenFixed_operator_commutes (T : (N).hilbert.adjointable)
    (hT : ∀ g, c.E.translate g T=T) (g : G) (x : (N).hilbert.V) :
    T.val (c.E.act g x) = c.E.act g (T.val x) := by
  have h := congrArg (fun S : (N).hilbert.adjointable => S.val (c.E.act g x)) (hT g)
  change c.E.act g (T.val (c.E.act g⁻¹ (c.E.act g x))) = T.val (c.E.act g x) at h
  rw [← c.E.act_mul,inv_mul_cancel,c.E.act_one] at h
  exact h.symm

variable (hf : Continuous fun g : G => c.E.translate g c.operator)
  (hπ : c.representation (1:ℂ)=1) (hF : ∀ g, c.E.translate g c.operator=c.operator)

local notation "P" => greenFixedCycle μ c hf hπ hF

theorem greenInverseTensorEquiv_operator (z : (W).V) :
    greenInverseTensorEquiv μ c (((C).tensorAmp Q (P).operator).val z) =
      c.operator.val (greenInverseTensorEquiv μ c z) :=
  greenInverseTensorEquiv_amp μ c _ _ (greenFixedCycle_operator μ c hf hπ hF)
    (greenFixed_operator_commutes c c.operator hF) z

theorem greenInverseTensorEquiv_grading (z : (W).V) :
    greenInverseTensorEquiv μ c (((C).tensorGrading Q (P).grading (P).grading_star (P).grading_square).val z) =
      c.grading.val (greenInverseTensorEquiv μ c z) := by
  have hgrade : ((C).tensorGrading Q (P).grading (P).grading_star (P).grading_square).val =
      ((C).tensorAmp Q (P).grading).val := by
    apply (C).tensor_ext Q
    intro x y
    rw [(C).tensorGrading_creation,(C).tensorAmp_creation]
    change (C).generalTensorCreation Q ((P).grading.val x) y =
      (C).generalTensorCreation Q ((P).grading.val x) y
    rfl
  rw [hgrade]
  exact greenInverseTensorEquiv_amp μ c _ _ (greenFixedCycle_grading μ c hf hπ hF)
    (greenFixed_operator_commutes c c.grading c.grading_equivariant) z



def greenFixedInflatedCycle :
    ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) τR :=
  (P).pullbackGroup (1 : G →* PUnit.{1}) continuous_const

local notation "I" => greenFixedInflatedCycle μ c hf hπ hF
local notation "U" => LinearIsometry.toContinuousLinearMap (LinearIsometryEquiv.toLinearIsometry (greenInverseTensorEquiv μ c))
local notation "H" => EquivariantHilbertModule.hilbert (KasparovCycle.E C)

def greenInverseCreation : (Q).V →L[ℂ] (H).V →L[ℂ] (N).hilbert.V :=
  (ContinuousLinearMap.compL ℂ (H).V (W).V (N).hilbert.V U).comp ((C).generalTensorCreation Q)

theorem greenInverseCreation_inner (x y : (Q).V) (b d : (H).V) :
    (N).hilbert.inner (greenInverseCreation μ c x b) (greenInverseCreation μ c y d) =
      (H).inner b ((C).representation ((Q).inner x y) d) := by
  change (N).hilbert.inner (greenInverseTensorEquiv μ c ((C).generalTensorCreation Q x b))
      (greenInverseTensorEquiv μ c ((C).generalTensorCreation Q y d)) = _
  rw [greenInverseTensorEquiv_inner,(C).generalTensorCreation_inner]

theorem greenInverseCreation_right (x : (Q).V) (b : (H).V) (a : B) :
    greenInverseCreation μ c x ((H).right a b) = (N).hilbert.right a (greenInverseCreation μ c x b) := by
  change greenInverseTensorEquiv μ c ((C).generalTensorCreation Q x ((H).right a b)) = _
  rw [(C).generalTensorCreation_right,greenInverseTensorEquiv_right]
  rfl

theorem greenInverseCreation_dense :
    Dense (Submodule.span ℂ (range fun p : (Q).V × (H).V => greenInverseCreation μ c p.1 p.2) :
      Set (N).hilbert.V) := by
  apply (greenInverseTensorTarget_dense μ c).mono
  apply Submodule.span_mono
  rintro _ ⟨⟨x,b⟩,rfl⟩
  refine ⟨(greenFixedVector μ c.E x,J b),?_⟩
  exact greenInverseTensorEquiv_apply μ c x b

theorem greenInverseCreation_compact (x : (Q).V) :
    greenInverseCreation μ c x ∈ (H).mixedCompactOperators (N).hilbert := by
  let L := greenInverseCreation μ c
  let S := ((H).mixedCompactOperators (N).hilbert).comap L.toLinearMap
  have hclosed : IsClosed (S : Set (Q).V) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  obtain ⟨v,hv⟩ := (P).countablyGenerated
  have hspan : Submodule.span ℂ {p : (Q).V | ∃ i a, (Q).right a (v i)=p} ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,a,rfl⟩
    change L ((Q).right a (v i)) ∈ (H).mixedCompactOperators (N).hilbert
    have h : L ((Q).right a (v i)) = (L (v i)).comp ((C).representation a) := by
      ext b
      exact congrArg (greenInverseTensorEquiv μ c) ((C).generalTensorCreation_balanced Q a (v i) b)
    rw [h]
    apply (H).comp_compact_mem_mixedCompact (N).hilbert
    · exact greenInverseCreation_right μ c (v i)
    · exact greenReducedRepresentation_compact β μ ρn hρ hstar hiso a
  exact closure_minimal hspan hclosed (hv x)

theorem greenInverseCreation_action (g : G) (x : (Q).V) (b : (H).V) :
    c.E.act g (greenInverseCreation μ c x b) =
      greenInverseCreation μ c ((I).E.act g x) ((C).E.act g b) := by
  change c.E.act g (greenInverseTensorEquiv μ c ((C).generalTensorCreation Q x b)) = _
  rw [← greenInverseTensorEquiv_action,(C).tensorEquivariant_creation]
  rfl

theorem greenInverseCreation_representation (a : ℂ) (x : (Q).V) (b : (H).V) :
    c.representation a (greenInverseCreation μ c x b) =
      greenInverseCreation μ c ((I).representation a x) b := by
  have h : c.representation a = a • 1 := by
    have e := map_smul c.representation a (1:ℂ)
    rw [smul_eq_mul,mul_one,hπ] at e
    exact e
  rw [h]
  change a • greenInverseCreation μ c x b = greenInverseCreation μ c (a • x) b
  exact (DFunLike.congr_fun (map_smul (greenInverseCreation μ c) a x) b).symm

theorem greenInverseCreation_grading (x : (Q).V) (b : (H).V) :
    c.grading.val (greenInverseCreation μ c x b) =
      greenInverseCreation μ c ((I).grading.val x) ((C).grading.val b) := by
  change c.grading.val (greenInverseTensorEquiv μ c ((C).generalTensorCreation Q x b)) = _
  rw [← greenInverseTensorEquiv_grading μ c hf hπ hF,(C).tensorGrading_creation]
  rfl

theorem greenInverseCreation_operator (x : (Q).V) (b : (H).V) :
    c.operator.val (greenInverseCreation μ c x b) =
      greenInverseCreation μ c ((I).operator.val x) b := by
  change c.operator.val (greenInverseTensorEquiv μ c ((C).generalTensorCreation Q x b)) = _
  rw [← greenInverseTensorEquiv_operator μ c hf hπ hF,(C).tensorAmp_creation]
  rfl

theorem greenCycle_positiveSquare (hS : star c.operator=c.operator) (a : ℂ) (v : (N).hilbert.V) :
    ∃ b : B, (N).hilbert.inner v
      ((c.representation a*(c.operator.val*c.operator.val+c.operator.val*c.operator.val)*
        c.representation (star a)) v) = star b*b := by
  have hv : ∀ y, (N).hilbert.inner v (c.representation a y) =
      (N).hilbert.inner (c.representation (star a) v) y := by
    intro y
    have h := c.representation_star (star a) v y
    rw [star_star] at h
    exact h.symm
  have hS' : ∀ u, (N).hilbert.inner u (c.operator.val (c.operator.val u)) =
      (N).hilbert.inner (c.operator.val u) (c.operator.val u) := by
    intro u
    have h := (N).hilbert.isAdjoint_star c.operator u (c.operator.val u)
    rw [hS] at h
    exact h.symm
  obtain ⟨d,hd⟩ := (N).hilbert.inner_positive (c.operator.val (c.representation (star a) v))
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ) • d,?_⟩
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← RCLike.ofReal_mul,Real.mul_self_sqrt zero_le_two,RCLike.ofReal_ofNat]
  have hsq : star (((Real.sqrt 2 : ℝ) : ℂ) • d)*(((Real.sqrt 2 : ℝ) : ℂ) • d)=
      star d*d+star d*d := by
    rw [star_smul,smul_mul_smul_comm,RCLike.star_def,RCLike.conj_ofReal,hr,two_smul]
  rw [hsq]
  change (N).hilbert.inner v (c.representation a
    (c.operator.val (c.operator.val (c.representation (star a) v)) +
      c.operator.val (c.operator.val (c.representation (star a) v)))) = _
  rw [hv,(N).hilbert.inner_add,hS',hd]

theorem greenInverseProduct (hS : star c.operator=c.operator) :
    KasparovCycle.IsKasparovProduct (I).toKasparovCycle (C) c.toKasparovCycle := by
  refine ⟨greenFixedCycle_operator_star μ c hf hπ hF hS,star_zero _,hS,
    greenInverseCreation μ c,greenInverseCreation_inner μ c,greenInverseCreation_dense μ c,
    greenInverseCreation_representation μ c hf hπ hF,greenInverseCreation_grading μ c hf hπ hF,
    greenInverseCreation_action μ c hf hπ hF,?_,c.operator,
    greenInverseCreation_operator μ c hf hπ hF,?_⟩
  · intro x
    change (greenInverseCreation μ c x).comp 0-c.operator.val.comp
      (greenInverseCreation μ c ((I).grading.val x)) ∈ _
    rw [ContinuousLinearMap.comp_zero,zero_sub]
    exact ((H).mixedCompactOperators (N).hilbert).neg_mem
      ((H).adjointable_postcomp_mixedCompact (N).hilbert c.operator
        (greenInverseCreation_compact μ c hf hπ hF ((I).grading.val x)))
  · intro a
    refine ⟨0,Submodule.zero_mem _,?_⟩
    intro v
    rw [add_zero]
    exact greenCycle_positiveSquare c hS a v


end Bost.Criterion.Haar
