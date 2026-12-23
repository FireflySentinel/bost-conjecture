module

public import Bost.Amenable.HigsonKasparovFieldDirac
public import Bost.Amenable.HigsonKasparovAverage
public import Bost.Amenable.HilbertOps
public import Bost.KK.SuspensionModule
public import Bost.KK.ScalarIndex.Object
public import Bost.Criterion.Haar.Objects
public import Bost.KK.BottProductSections

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open ContinuousField FockSpace Bost.Analytic
open Deformation (Time zeroFilter)

theorem mem_compactOperators_hmod {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (T : V →L[ℂ] V) (hT : IsCompactOperator T) :
    T ∈ (Bost.Amenable.hmod V).compactOperators := by
  change T ∈ closure ((Submodule.span ℂ (range fun p : V × V =>
    (Bost.Amenable.hmod V).rankOne p.1 p.2) : Submodule ℂ (V →L[ℂ] V)) : Set (V →L[ℂ] V))
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hK : TotallyBounded (T '' closedBall 0 1) :=
    (hT.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨t,ht,hcov⟩ := Metric.totallyBounded_iff.mp hK (ε/2) (half_pos hε)
  let Y : Submodule ℂ V := Submodule.span ℂ t
  have : FiniteDimensional ℂ Y := FiniteDimensional.span_of_finite ℂ ht
  let e := stdOrthonormalBasis ℂ Y
  let P : V →L[ℂ] V := ∑ k,(Bost.Amenable.hmod V).rankOne (e k : V) (adjoint T (e k : V))
  refine ⟨P,Submodule.sum_mem _ fun k _ =>
    Submodule.subset_span ⟨((e k : V),adjoint T (e k : V)),rfl⟩,?_⟩
  have hPx (x : V) : P x=Y.starProjection (T x) := by
    change (∑ k,(Bost.Amenable.hmod V).rankOne (e k : V) (adjoint T (e k : V))) x=_
    rw [sum_apply,Submodule.starProjection_apply,e.orthogonalProjectionOnto_apply_eq_sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ⟪adjoint T (e k : V),x⟫_ℂ • (e k : V)=_
    rw [adjoint_inner_left]
    rfl
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine opNorm_le_of_unit_norm (half_pos hε).le fun x hx => ?_
  have hx' : T x ∈ T '' closedBall 0 1 := ⟨x,by rw [mem_closedBall_zero_iff,hx],rfl⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx')
  rw [mem_ball,dist_eq_norm] at hxy
  rw [sub_apply,hPx,Submodule.starProjection_minimal]
  exact (ciInf_le ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩
    (⟨y,Submodule.subset_span hy⟩ : Y)).trans hxy.le

theorem continuous_c0_of_uniform {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup V] (F : X → C₀(Y,V)) (hF : Continuous fun p : X × Y => F p.1 p.2)
    (b : Y → ℝ) (hb : Tendsto b (cocompact Y) (𝓝 0)) (hFb : ∀ x y,‖F x y‖ ≤ b y) :
    Continuous F := by
  refine continuous_iff_continuousAt.mpr fun x₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,hK,hKs⟩ := mem_cocompact.mp (hb (gt_mem_nhds (show (0:ℝ)<ε/4 by positivity)))
  have h : ∀ᶠ x in 𝓝 x₀,∀ y ∈ K,‖F x y-F x₀ y‖<ε/2 := by
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous fun p : X × Y => ‖F p.1 p.2-F x₀ p.2‖ :=
      (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm
    have h0 : ‖F x₀ y-F x₀ y‖<ε/2 := by
      rw [sub_self,norm_zero]
      exact half_pos hε
    exact (hc.tendsto (x₀,y)).eventually (gt_mem_nhds h0)
  filter_upwards [h] with x hx
  rw [dist_eq_norm,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_)
    (half_lt_self hε)
  change ‖F x y-F x₀ y‖ ≤ ε/2
  by_cases hy : y ∈ K
  · exact (hx y hy).le
  · have h₁ : b y<ε/4 := hKs hy
    refine (norm_sub_le _ _).trans ?_
    linarith [hFb x y,hFb x₀ y]

theorem continuous_isometryEquiv_apply {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (U : X → V ≃ₗᵢ[ℂ] V) (hU : ∀ v,Continuous fun x => U x v) (ξ : X → V)
    (hξ : Continuous ξ) : Continuous fun x => U x (ξ x) := by
  have h := continuous_uncurry_of_norm (fun (x : X) (v : V) => U x v) (fun x a b => map_sub (U x) a b)
    (fun x a => (U x).norm_map a) hU
  exact h.comp (continuous_id.prodMk hξ)


theorem mem_normContinuous_of_continuous {G B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)
    (T : E.hilbert.adjointable) (h : Continuous fun g : G => E.translate g T) :
    T ∈ E.normContinuousEndomorphisms := h

theorem field_conj_apply {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (a b : C₀(Y,V) → C₀(Y,V)) (U : Y → V ≃ₗᵢ[ℂ] V)
    (ha : ∀ ξ y,a ξ y=U y (ξ y)) (hb : ∀ ξ y,b ξ y=(U y).symm (ξ y))
    (T T' : Y →ᵇ (V →L[ℂ] V)) (h : ∀ y v,U y (T y ((U y).symm v))=T' y v) (ξ : C₀(Y,V)) :
    a (Bost.KK.Suspension.field T (b ξ))=Bost.KK.Suspension.field T' ξ :=
  ZeroAtInftyContinuousMap.ext fun y => by
    rw [ha,Bost.KK.Suspension.field_apply,hb,h,Bost.KK.Suspension.field_apply]

universe u v

abbrev DiracBase := ULift.{u} (OpenTime × ℝ)

local instance diracOpenTimeLocallyCompact : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance diracBaseLocallyCompact : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance diracScalarCStar : Fact (Bost.Statement.IsCStar ℂ ℂ) :=
  ⟨Bost.Criterion.Haar.scalar_isCStar ℂ⟩

local instance diracBaseCStar : Fact (Bost.Statement.IsCStar ℂ C₀(DiracBase.{u},ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

local instance diracBaseSeparable : SeparableSpace C₀(DiracBase.{u},ℂ) := by
  have : SecondCountableTopology C₀(DiracBase.{u},ℂ) :=
    Bost.KK.Suspension.secondCountableTopology_c0
  infer_instance

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : Type v} [Group G] [TopologicalSpace G] (A : AffineData H G)
  (hlinear : ∀ x,Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

def diracCoefficient (G : Type v) [Group G] [TopologicalSpace G] : Bost.KK.Obj.{u} ℂ G :=
  Bost.KK.ScalarIndex.trivialCoeffObj (𝕜:=ℂ) (G:=G) C₀(DiracBase.{u},ℂ)

theorem diracCoefficient_trivial (g : G) (b : (diracCoefficient.{u,v} G).alg.carrier) :
    (diracCoefficient.{u,v} G).alg.action g b=b := rfl

def diracHilbert (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    HilbertModule.{0,u,u} ℂ C₀(DiracBase.{u},ℂ) :=
  Bost.KK.Suspension.c0Module (Bost.Criterion.Haar.scalar_isCStar ℂ)
    (Bost.Amenable.hmod (Fock H)) DiracBase.{u}

include hlinear hcocycle in
theorem continuous_diracMoveValue {X : Type*} [TopologicalSpace X] (g : X → G) (hg : Continuous g)
    (ξ : C₀(DiracBase.{u},Fock H)) :
    Continuous fun p : X × DiracBase.{u} =>
      fockRep A (openTime p.2.down.1) (g p.1) (ξ p.2) := by
  have ht : Continuous fun p : X × DiracBase.{u} => openTime p.2.down.1 :=
    continuous_openTime.comp (continuous_fst.comp (continuous_uliftDown.comp continuous_snd))
  refine continuous_isometryEquiv_apply
    (fun p : X × DiracBase.{u} => fockRep A (openTime p.2.down.1) (g p.1)) (fun w => ?_)
    (fun p : X × DiracBase.{u} => ξ p.2) (ξ.continuous.comp continuous_snd)
  exact continuous_fockRep A hlinear hcocycle
    (fun p : X × DiracBase.{u} => openTime p.2.down.1) (fun p => g p.1) ht (hg.comp continuous_fst) w

def diracMove (g : G) (ξ : C₀(DiracBase.{u},Fock H)) : C₀(DiracBase.{u},Fock H) :=
  ⟨⟨fun y => fockRep A (openTime y.down.1) g (ξ y),
    continuous_isometryEquiv_apply (fun y : DiracBase.{u} => fockRep A (openTime y.down.1) g)
      (fun w => continuous_fockRep A hlinear hcocycle
        (fun y : DiracBase.{u} => openTime y.down.1) (fun _ => g)
        (continuous_openTime.comp (continuous_fst.comp continuous_uliftDown)) continuous_const w)
      (fun y => ξ y) ξ.continuous⟩,by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty ξ)).congr fun y => ?_)
    exact ((fockRep A (openTime y.down.1) g).norm_map _).symm⟩

theorem diracMove_apply (g : G) (ξ : C₀(DiracBase.{u},Fock H)) (y : DiracBase.{u}) :
    diracMove A hlinear hcocycle g ξ y=fockRep A (openTime y.down.1) g (ξ y) := rfl

theorem diracMove_mul (g h : G) (ξ : C₀(DiracBase.{u},Fock H)) :
    diracMove A hlinear hcocycle (g*h) ξ=
      diracMove A hlinear hcocycle g (diracMove A hlinear hcocycle h ξ) :=
  ZeroAtInftyContinuousMap.ext fun y => by
    rw [diracMove_apply,diracMove_apply,diracMove_apply,map_mul]
    rfl

theorem diracMove_one (ξ : C₀(DiracBase.{u},Fock H)) : diracMove A hlinear hcocycle 1 ξ=ξ :=
  ZeroAtInftyContinuousMap.ext fun y => by
    rw [diracMove_apply,map_one]
    rfl

theorem norm_diracMove (g : G) (ξ : C₀(DiracBase.{u},Fock H)) :
    ‖diracMove A hlinear hcocycle g ξ‖=‖ξ‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y =>
      ((fockRep A (openTime y.down.1) g).norm_map _).trans_le (ξ.toBCF.norm_coe_le_norm y)
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y =>
      ((fockRep A (openTime y.down.1) g).norm_map _).symm.trans_le
        ((diracMove A hlinear hcocycle g ξ).toBCF.norm_coe_le_norm y)

def diracAct (g : G) : C₀(DiracBase.{u},Fock H) ≃ₗᵢ[ℂ] C₀(DiracBase.{u},Fock H) where
  toFun := diracMove A hlinear hcocycle g
  invFun := diracMove A hlinear hcocycle g⁻¹
  left_inv ξ := by
    rw [← diracMove_mul,inv_mul_cancel,diracMove_one]
  right_inv ξ := by
    rw [← diracMove_mul,mul_inv_cancel,diracMove_one]
  map_add' ξ η := ZeroAtInftyContinuousMap.ext fun y => map_add (fockRep A (openTime y.down.1) g) _ _
  map_smul' c ξ := ZeroAtInftyContinuousMap.ext fun y =>
    map_smul (fockRep A (openTime y.down.1) g) c (ξ y)
  norm_map' ξ := norm_diracMove A hlinear hcocycle g ξ

def diracModule :
    EquivariantHilbertModule.{u} (diracCoefficient.{u,v} G).alg.action where
  hilbert := diracHilbert H
  act g := diracAct A hlinear hcocycle g
  act_one ξ := diracMove_one A hlinear hcocycle ξ
  act_mul g h ξ := diracMove_mul A hlinear hcocycle g h ξ
  act_right g (ξ : C₀(DiracBase.{u},Fock H)) (b : C₀(DiracBase.{u},ℂ)) :=
    ZeroAtInftyContinuousMap.ext fun y => map_smul (fockRep A (openTime y.down.1) g) (b y) (ξ y)
  act_inner g (ξ : C₀(DiracBase.{u},Fock H)) (η : C₀(DiracBase.{u},Fock H)) :=
    ZeroAtInftyContinuousMap.ext fun y =>
      (fockRep A (openTime y.down.1) g).inner_map_map (ξ y) (η y)

instance diracModule_stronglyContinuous :
    (diracModule A hlinear hcocycle).StronglyContinuous where
  continuous_orbit (ξ : C₀(DiracBase.{u},Fock H)) := by
    change Continuous fun g => diracMove A hlinear hcocycle g ξ
    refine continuous_c0_of_uniform _
      (continuous_diracMoveValue A hlinear hcocycle id continuous_id ξ) (fun y => ‖ξ y‖)
      (by simpa only [norm_zero] using (zero_at_infty ξ).norm) fun g y => ?_
    exact ((fockRep A (openTime y.down.1) g).norm_map _).le

instance diracModule_separable [SeparableSpace H] [CompleteSpace H] :
    SeparableSpace (diracModule A hlinear hcocycle).hilbert.V := by
  change SeparableSpace C₀(DiracBase.{u},Fock H)
  have : SecondCountableTopology (Fock H) := UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopology C₀(DiracBase.{u},Fock H) :=
    Bost.KK.Suspension.secondCountableTopology_c0
  infer_instance

def operatorPath (z : Time →ᵇ CompactFiber H) : DiracBase.{u} →ᵇ (Fock H →L[ℂ] Fock H) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => (z (openTime y.down.1) y.down.2).val) (by
      have hi : Isometry (fun w : CompactFiber H => w.toBCF) := Isometry.of_dist_eq fun _ _ => rfl
      have ht : Continuous fun y : DiracBase.{u} => (z (openTime y.down.1)).toBCF :=
        hi.continuous.comp
          (z.continuous.comp (continuous_openTime.comp (continuous_fst.comp continuous_uliftDown)))
      exact continuous_subtype_val.comp (ht.eval (continuous_snd.comp continuous_uliftDown)))
    ‖z‖ fun y => ((z (openTime y.down.1)).toBCF.norm_coe_le_norm y.down.2).trans
      (z.norm_coe_le_norm _)

theorem operatorPath_apply (z : Time →ᵇ CompactFiber H) (y : DiracBase.{u}) :
    operatorPath z y=(z (openTime y.down.1) y.down.2).val := rfl

variable [CompleteSpace H]

variable {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {F : I → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (σ : ∀ i,F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s,IsCompactOperator ((σ i x).2 t s)) (hσ : IsBasicFamily σ)

def extensionOperator (f : DiracExtension σ hc hσ) : (diracHilbert.{u} H).adjointable :=
  ⟨Bost.KK.Suspension.field (operatorPath f.val.2),
    Bost.KK.Suspension.field (operatorPath (star f).val.2),
    Bost.KK.Suspension.isAdjoint_field (Bost.Criterion.Haar.scalar_isCStar ℂ) fun y => by
      have he : operatorPath.{u} (star f).val.2 y=adjoint (operatorPath f.val.2 y) := rfl
      rw [he]
      exact Bost.Amenable.isAdjoint_adjoint _⟩

omit [CompleteSpace H] in
theorem extensionOperator_val (f : DiracExtension σ hc hσ) :
    (extensionOperator σ hc hσ f).val=Bost.KK.Suspension.field (operatorPath f.val.2) := rfl

omit [CompleteSpace H] in
theorem norm_extensionOperator_le (f : DiracExtension σ hc hσ) :
    ‖(extensionOperator σ hc hσ f).val‖ ≤ ‖f‖ := by
  refine (Bost.KK.Suspension.norm_field_le _).trans
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y => ?_)
  exact (((f.val.2 (openTime y.down.1)).toBCF.norm_coe_le_norm y.down.2).trans
    (f.val.2.norm_coe_le_norm _)).trans (norm_snd_le f.val)

variable (equivariant : ∀ g i x,∃ j y,
  hilbertAlgebraAction A g (diracSections σ hc i x).1=(diracSections σ hc j y).1 ∧
  Tendsto (fun t => ‖fiberAction A t g ((diracSections σ hc i x).2 t)-
    (diracSections σ hc j y).2 t‖) zeroFilter (𝓝 0))

omit [CompleteSpace H] in
theorem translate_extensionOperator (g : G) (f : DiracExtension σ hc hσ) :
    (diracModule A hlinear hcocycle).translate g (extensionOperator σ hc hσ f)=
      extensionOperator σ hc hσ
        (diracExtensionAction A hlinear hcocycle σ hc hσ equivariant g f) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun (ξ : C₀(DiracBase.{u},Fock H)) => ?_)
  refine field_conj_apply (diracMove A hlinear hcocycle g) (diracMove A hlinear hcocycle g⁻¹)
    (fun y : DiracBase.{u} => fockRep A (openTime y.down.1) g) (fun _ _ => rfl) (fun η y => ?_)
    (operatorPath f.val.2)
    (operatorPath (diracExtensionAction A hlinear hcocycle σ hc hσ equivariant g f).val.2)
    (fun _ _ => rfl) ξ
  change fockRep A (openTime y.down.1) g⁻¹ (η y)=(fockRep A (openTime y.down.1) g).symm (η y)
  rw [map_inv]
  rfl

include equivariant in
theorem extensionOperator_normContinuous [SeparableSpace H] [IsTopologicalGroup G] [BaireSpace G]
    (f : DiracExtension σ hc hσ) : extensionOperator σ hc hσ f ∈
      (diracModule A hlinear hcocycle).normContinuousEndomorphisms := by
  refine mem_normContinuous_of_continuous _ _ ?_
  simp only [translate_extensionOperator A hlinear hcocycle σ hc hσ equivariant]
  have : (diracExtensionAction A hlinear hcocycle σ hc hσ equivariant).StronglyContinuous :=
    diracExtensionAction_stronglyContinuous A hlinear hcocycle σ hc hσ equivariant
  have h : LipschitzWith 1 (fun w : DiracExtension σ hc hσ => extensionOperator σ hc hσ w) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one,one_mul,dist_eq_norm a b]
      change dist (extensionOperator σ hc hσ a).val (extensionOperator σ hc hσ b).val ≤ ‖a-b‖
      rw [dist_eq_norm,show (extensionOperator σ hc hσ a).val-(extensionOperator σ hc hσ b).val=
        (extensionOperator σ hc hσ (a-b)).val from ContinuousLinearMap.ext fun _ =>
          ZeroAtInftyContinuousMap.ext fun _ => rfl]
      exact norm_extensionOperator_le σ hc hσ (a-b)
  exact h.continuous.comp (IsometricAction.StronglyContinuous.continuous_orbit
    (α:=diracExtensionAction A hlinear hcocycle σ hc hσ equivariant) f)

def extensionRepresentation [SeparableSpace H] [IsTopologicalGroup G] [BaireSpace G] :
    DiracExtension σ hc hσ →⋆ₙₐ[ℂ]
      (diracModule A hlinear hcocycle).NormContinuousEndomorphismAlgebra where
  toFun f := (⟨extensionOperator σ hc hσ f,
    extensionOperator_normContinuous A hlinear hcocycle σ hc hσ equivariant f⟩ :
      (diracModule A hlinear hcocycle).normContinuousEndomorphisms)
  map_zero' := Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl))
  map_add' _ _ := Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl))
  map_mul' _ _ := Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl))
  map_smul' _ _ := Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl))
  map_star' f := Subtype.ext (Subtype.ext
    (((diracHilbert.{u} H).isAdjoint_star (extensionOperator σ hc hσ f)).unique
      (show (diracHilbert.{u} H).IsAdjoint (extensionOperator σ hc hσ f).val
          (extensionOperator σ hc hσ (star f)).val from
        Bost.KK.Suspension.isAdjoint_field (Bost.Criterion.Haar.scalar_isCStar ℂ) fun y => by
          have he : operatorPath.{u} (star f).val.2 y=adjoint (operatorPath f.val.2 y) := rfl
          rw [he]
          exact Bost.Amenable.isAdjoint_adjoint _)).symm)

theorem extensionRepresentation_val [SeparableSpace H] [IsTopologicalGroup G] [BaireSpace G]
    (f : DiracExtension σ hc hσ) :
    (diracModule A hlinear hcocycle).normContinuousEndomorphism
      (extensionRepresentation A hlinear hcocycle σ hc hσ equivariant f)=
        extensionOperator σ hc hσ f := rfl

theorem extensionRepresentation_equivariant [SeparableSpace H] [IsTopologicalGroup G]
    [BaireSpace G] (g : G) (f : DiracExtension σ hc hσ) :
    extensionRepresentation A hlinear hcocycle σ hc hσ equivariant
        (diracExtensionAction A hlinear hcocycle σ hc hσ equivariant g f)=
      (diracModule A hlinear hcocycle).normContinuousEndomorphismAction g
        (extensionRepresentation A hlinear hcocycle σ hc hσ equivariant f) :=
  Subtype.ext (translate_extensionOperator A hlinear hcocycle σ hc hσ equivariant g f).symm

theorem extensionRepresentation_compact [SeparableSpace H] [IsTopologicalGroup G] [BaireSpace G]
    (f : DiracExtension σ hc hσ) (hf : diracQuotient σ hc hσ f=0) :
    extensionRepresentation A hlinear hcocycle σ hc hσ equivariant f ∈
      ProperExtension.compactPart (diracModule A hlinear hcocycle) := by
  refine (ProperExtension.mem_compactPart _ _).mpr ?_
  change Bost.KK.Suspension.field (𝕜:=ℂ) (operatorPath.{u} f.val.2) ∈
    (diracHilbert.{u} H).compactOperators
  have hn := (evaluateZero_eq_zero_iff (diracSections σ hc)
    (isBasicFamily_diracSections σ hc hσ) f).mp hf
  let w := nullToSuspension (A:=HilbertAlgebra H) (C:=CompactFiber H) ⟨f.val,hn⟩
  let w₂ := Bost.KK.BottCube.uncurryC0 w
  let e : DiracBase.{u} ≃ₜ OpenTime × ℝ := Homeomorph.ulift
  have h₀ : Tendsto (fun y : DiracBase.{u} => operatorPath f.val.2 y) (cocompact _) (𝓝 0) := by
    have h := (continuous_subtype_val.tendsto (0 : compactOps (Fock H))).comp
      ((zero_at_infty w₂).comp e.isClosedEmbedding.tendsto_cocompact)
    exact h
  let T : C₀(DiracBase.{u},Fock H →L[ℂ] Fock H) :=
    ⟨⟨fun y => operatorPath f.val.2 y,(operatorPath f.val.2).continuous⟩,h₀⟩
  have hT : Bost.KK.Suspension.field (𝕜:=ℂ) (operatorPath.{u} f.val.2)=
      Bost.KK.Suspension.field (Bost.KK.Suspension.toBCFCLM (𝕜:=ℂ) T) :=
    ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  rw [hT]
  change Bost.KK.Suspension.field (Bost.KK.Suspension.toBCFCLM (𝕜:=ℂ) T) ∈
    (Bost.KK.Suspension.c0Module (Bost.Criterion.Haar.scalar_isCStar ℂ)
      (Bost.Amenable.hmod (Fock H)) DiracBase.{u}).compactOperators
  rw [Bost.KK.Suspension.compact_eq_mixed]
  refine Bost.KK.Suspension.field_mem_mixedCompact (Bost.Criterion.Haar.scalar_isCStar ℂ)
    (M:=Bost.Amenable.hmod (Fock H)) (Y:=DiracBase.{u}) (Bost.Amenable.hmod (Fock H)) T
    fun y => ?_
  rw [← Bost.KK.Suspension.compact_eq_mixed]
  exact mem_compactOperators_hmod _ (f.val.2 (openTime y.down.1) y.down.2).property

end Bost.Amenable.HigsonKasparov
