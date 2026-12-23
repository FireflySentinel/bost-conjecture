module

public import Bost.Amenable.HigsonKasparovDiracComposite
public import Bost.Amenable.HigsonKasparovAffineHomotopy
public import Bost.Amenable.Asymptotic.FamilyAction
public import Bost.Amenable.Asymptotic.FiberRestriction

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time)

universe u v w

section Transport

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : Type v} [Group G] {Γ : Type w} [Group Γ] (D : AffineData H Γ) (S : AffineData H G)
  {p : Γ} {g : G}

theorem fockRep_congr (hl : D.linear p = S.linear g) (hc : D.cocycle p = S.cocycle g)
    (t : Time) : fockRep D t p = fockRep S t g := by
  refine LinearIsometryEquiv.ext fun ξ => ?_
  rw [fockRep_apply, fockRep_apply, hl, hc]

private theorem hilbertStageInclude_cast {P Q : FiniteAffineStage H} (e : P = Q)
    (f : finiteAffineAlg P) :
    hilbertStageInclude H P f = hilbertStageInclude H Q (e ▸ f) := by
  subst Q
  rfl

private theorem finiteAffineIsoAlgEquiv_cast_eq {P Q R : FiniteAffineStage H}
    (a : P.val ≃ᵃⁱ[ℝ] R.val) (c : P.val ≃ᵃⁱ[ℝ] Q.val) (e : R = Q)
    (hr : ∀ x, (a x : H) = (c x : H)) (f : finiteAffineAlg P) :
    (e ▸ finiteAffineIsoAlgEquiv a f : finiteAffineAlg Q) = finiteAffineIsoAlgEquiv c f := by
  subst Q
  have ha : a = c := AffineIsometryEquiv.ext fun x => Subtype.ext (hr x)
  exact DFunLike.congr_fun (congrArg finiteAffineIsoAlgEquiv ha) f

theorem hilbertAlgebraAction_congr (hl : D.linear p = S.linear g)
    (hc : D.cocycle p = S.cocycle g) (x : HilbertAlgebra H) :
    hilbertAlgebraAction D p x = hilbertAlgebraAction S g x := by
  have ha : affineIsometry D p = affineIsometry S g := by
    apply AffineIsometryEquiv.ext
    intro v
    rw [affineIsometry_apply, affineIsometry_apply, hl, hc]
  have h : (fun x => hilbertAlgebraAction D p x) = fun x => hilbertAlgebraAction S g x :=
    Continuous.ext_on (dense_hilbertStageIncludes H) ((hilbertAlgebraAction D).continuous p)
      ((hilbertAlgebraAction S).continuous g) fun y hy => by
        obtain ⟨P, ⟨f, rfl⟩⟩ := Set.mem_iUnion.mp hy
        rw [hilbertAlgebraAction_stage, hilbertAlgebraAction_stage]
        have e : finiteAffineMove D p P = finiteAffineMove S g P := by
          apply Subtype.ext
          change P.val.map (affineIsometry D p).toAffineEquiv.toAffineMap =
            P.val.map (affineIsometry S g).toAffineEquiv.toAffineMap
          rw [ha]
        have hf : (e ▸ finiteAffineMoveAlgEquiv D p P f) = finiteAffineMoveAlgEquiv S g P f :=
          finiteAffineIsoAlgEquiv_cast_eq (finiteAffineMoveRestrict D p P) (finiteAffineMoveRestrict S g P) e
            (fun v => by rw [finiteAffineMoveRestrict_apply, finiteAffineMoveRestrict_apply, ha]) f
        exact (hilbertStageInclude_cast e (finiteAffineMoveAlgEquiv D p P f)).trans
          (congrArg (hilbertStageInclude H _) hf)
  exact congrFun h x

end Transport

def pullbackAction {G : Type v} [Group G] {Γ : Type w} [Group Γ] {E : Type*}
    [NonUnitalNormedRing E] [NormedSpace ℂ E] (α : Bost.IsometricAction ℂ Γ E) (φ : G →* Γ) :
    Bost.IsometricAction ℂ G E where
  toMonoidHom := α.toMonoidHom.comp φ
  norm_toMonoidHom g := α.norm_toMonoidHom (φ g)
  smul_toMonoidHom g := α.smul_toMonoidHom (φ g)

def pullbackFamilyAction {G : Type v} [Group G] [TopologicalSpace G] {Γ : Type w} [Group Γ]
    [TopologicalSpace Γ] {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E]
    (α : Bost.IsometricAction ℂ Γ E) (hα : α.StronglyContinuous) (μ : I → G →* Γ)
    (hμ : Continuous fun q : I × G => μ q.1 q.2) : Bost.IsometricAction ℂ G C(I, E) :=
  familyAction (fun s => pullbackAction α (μ s)) (by
    have h : Continuous (Function.uncurry fun p z => α p z) :=
      Bost.Analytic.continuous_uncurry_isometric (fun p z => α p z) α.isometry
        fun z => hα.continuous_orbit z
    exact h.comp ((hμ.comp continuous_fst).prodMk continuous_snd))

theorem pullbackFamilyAction_apply {G : Type v} [Group G] [TopologicalSpace G] {Γ : Type w}
    [Group Γ] [TopologicalSpace Γ] {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E]
    (α : Bost.IsometricAction ℂ Γ E) (hα : α.StronglyContinuous) (μ : I → G →* Γ)
    (hμ : Continuous fun q : I × G => μ q.1 q.2) (g : G) (f : C(I, E)) (s : I) :
    pullbackFamilyAction α hα μ hμ g f s = α (μ s g) (f s) := rfl

local instance diracPathTimeLocallyCompact : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance diracPathBaseLocallyCompact : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance diracPathScalarCStar : Fact (IsCStar ℂ ℂ) :=
  ⟨Bost.Criterion.Haar.scalar_isCStar ℂ⟩

local instance diracPathBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : Type v} [Group G] [TopologicalSpace G] {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
  (D : AffineData H Γ) (hDl : ∀ x, Continuous fun p => D.linear p x)
  (hDc : Continuous D.cocycle) (μ : I → G →* Γ)
  (hμ : Continuous fun q : I × G => μ q.1 q.2)

abbrev diracPathHilbert (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    HilbertModule ℂ C(I, C₀(DiracBase.{u}, ℂ)) :=
  Bost.KK.Group.sectionModule (diracHilbert.{u} H) (J := I)

include hDl hDc hμ in
theorem continuous_diracPathMove {X : Type*} [TopologicalSpace X] (s : X → I) (g : X → G)
    (hs : Continuous s) (hg : Continuous g) (ξ : X → C₀(DiracBase.{u}, Fock H))
    (hξ : Continuous ξ) :
    Continuous fun x => diracAct D hDl hDc (μ (s x) (g x)) (ξ x) :=
  continuous_isometryEquiv_apply (fun x => diracAct D hDl hDc (μ (s x) (g x)))
    (fun v => ((diracModule_stronglyContinuous D hDl hDc).continuous_orbit v).comp
      (hμ.comp (hs.prodMk hg))) ξ hξ

def diracPathVector (g : G) (x : C(I, C₀(DiracBase.{u}, Fock H))) :
    C(I, C₀(DiracBase.{u}, Fock H)) :=
  ⟨fun s => diracAct D hDl hDc (μ s g) (x s),
    continuous_diracPathMove D hDl hDc μ hμ id (fun _ => g) continuous_id continuous_const
      (fun s => x s) x.continuous⟩

theorem diracPathVector_mul (g h : G) (x : C(I, C₀(DiracBase.{u}, Fock H))) :
    diracPathVector D hDl hDc μ hμ (g * h) x =
      diracPathVector D hDl hDc μ hμ g (diracPathVector D hDl hDc μ hμ h x) :=
  ContinuousMap.ext fun s => by
    change diracMove D hDl hDc (μ s (g * h)) (x s) =
      diracMove D hDl hDc (μ s g) (diracMove D hDl hDc (μ s h) (x s))
    rw [map_mul, diracMove_mul]

theorem diracPathVector_one (x : C(I, C₀(DiracBase.{u}, Fock H))) :
    diracPathVector D hDl hDc μ hμ 1 x = x :=
  ContinuousMap.ext fun s => by
    change diracMove D hDl hDc (μ s 1) (x s) = x s
    rw [map_one, diracMove_one]

def diracPathAct (g : G) :
    C(I, C₀(DiracBase.{u}, Fock H)) ≃ₗᵢ[ℂ] C(I, C₀(DiracBase.{u}, Fock H)) where
  toFun := diracPathVector D hDl hDc μ hμ g
  invFun := diracPathVector D hDl hDc μ hμ g⁻¹
  left_inv x := by
    rw [← diracPathVector_mul, inv_mul_cancel, diracPathVector_one]
  right_inv x := by
    rw [← diracPathVector_mul, mul_inv_cancel, diracPathVector_one]
  map_add' x y := ContinuousMap.ext fun s => map_add (diracAct D hDl hDc (μ s g)) (x s) (y s)
  map_smul' c x := ContinuousMap.ext fun s => map_smul (diracAct D hDl hDc (μ s g)) c (x s)
  norm_map' x := by
    change ‖diracPathVector D hDl hDc μ hμ g x‖ = ‖x‖
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun s =>
        ((diracAct D hDl hDc (μ s g)).norm_map (x s)).trans_le (x.norm_coe_le_norm s)
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s =>
        ((diracAct D hDl hDc (μ s g)).norm_map (x s)).symm.trans_le
          ((diracPathVector D hDl hDc μ hμ g x).norm_coe_le_norm s)

def diracPathModule :
    EquivariantHilbertModule.{u} (diracCoefficient.{u,v} G).path.alg.action where
  hilbert := diracPathHilbert.{u} H
  act g := diracPathAct D hDl hDc μ hμ g
  act_one x := diracPathVector_one D hDl hDc μ hμ x
  act_mul g h x := diracPathVector_mul D hDl hDc μ hμ g h x
  act_right g (x : C(I, C₀(DiracBase.{u}, Fock H))) (b : C(I, C₀(DiracBase.{u}, ℂ))) :=
    ContinuousMap.ext fun s =>
      (diracModule D hDl hDc).act_right (μ s g) (x s) (b s)
  act_inner g (x : C(I, C₀(DiracBase.{u}, Fock H))) (y : C(I, C₀(DiracBase.{u}, Fock H))) :=
    ContinuousMap.ext fun s =>
      (diracModule D hDl hDc).act_inner (μ s g) (x s) (y s)

instance diracPathModule_stronglyContinuous :
    (diracPathModule D hDl hDc μ hμ).StronglyContinuous where
  continuous_orbit (x : C(I, C₀(DiracBase.{u}, Fock H))) := by
    let f : C(G × I, C₀(DiracBase.{u}, Fock H)) := ⟨fun z => diracAct D hDl hDc (μ z.2 z.1) (x z.2),
      continuous_diracPathMove D hDl hDc μ hμ Prod.snd Prod.fst continuous_snd continuous_fst
        (fun z => x z.2) (x.continuous.comp continuous_snd)⟩
    exact f.curry.continuous

instance diracPathModule_separable [SeparableSpace H] [CompleteSpace H] :
    SeparableSpace (diracPathModule D hDl hDc μ hμ).hilbert.V := by
  change SeparableSpace C(I, C₀(DiracBase.{u}, Fock H))
  have : SecondCountableTopology (Fock H) := UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopology C₀(DiracBase.{u}, Fock H) :=
    Bost.KK.Suspension.secondCountableTopology_c0
  infer_instance

variable [SeparableSpace H] [CompleteSpace H]

def diracPathObj : HilbertObj (diracCoefficient.{u,v} G).path where
  module := diracPathModule D hDl hDc μ hμ
  continuous := diracPathModule_stronglyContinuous D hDl hDc μ hμ
  separable := diracPathModule_separable D hDl hDc μ hμ

def diracPathFiber (s : I) (S : AffineData H G) (hSl : ∀ x, Continuous fun g => S.linear g x)
    (hSc : Continuous S.cocycle) (hl : ∀ g, D.linear (μ s g) = S.linear g)
    (hc : ∀ g, D.cocycle (μ s g) = S.cocycle g) :
    ModuleFiber (diracPathObj D hDl hDc μ hμ) s (diracBottTarget S hSl hSc) where
  map := ContinuousMap.evalCLM ℂ (M := C₀(DiracBase.{u}, Fock H)) s
  dense := Function.Surjective.denseRange fun y => ⟨ContinuousMap.const I y, rfl⟩
  right _ _ := rfl
  inner _ _ := rfl
  action g (x : C(I, C₀(DiracBase.{u}, Fock H))) :=
    ZeroAtInftyContinuousMap.ext fun y => by
      change fockRep D (openTime y.down.1) (μ s g) (x s y) =
        fockRep S (openTime y.down.1) g (x s y)
      rw [fockRep_congr D S (hl g) (hc g)]

end Bost.Amenable.HigsonKasparov
