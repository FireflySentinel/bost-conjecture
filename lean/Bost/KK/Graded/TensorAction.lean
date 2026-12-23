module

public import Bost.KK.Graded.TensorModule
public import Bost.KK.External.PreHilbert
public import Bost.LocallyCompact.KasparovCycle

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCorrespondence

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCorrespondence β γ)
  (M : HilbertModule 𝕜 B)


local notation "P" => c.rawTensorPreHilbert M
local notation "H" => c.tensorHilbert M
local notation "T" => c.generalTensorCreation M
local notation "N" => c.E.hilbert

theorem tensor_ext {S R : (H).V →L[𝕜] (H).V} (h : ∀ x y, S (T x y)=R (T x y)) : S=R := by
  apply ContinuousLinearMap.ext
  intro z
  have hc : IsClosed {x | S x=R x} := isClosed_eq S.continuous R.continuous
  have hp : (Submodule.span 𝕜 (Set.range fun p : M.V × (N).V => T p.1 p.2) : Set (H).V) ⊆ {x | S x=R x} := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨⟨x,y⟩,rfl⟩ := hu; exact h x y
    | zero => simp
    | add u v hu hv ihu ihv =>
      change S u=R u at ihu
      change S v=R v at ihv
      change S (u+v)=R (u+v)
      rw [map_add,map_add,ihu,ihv]
    | smul r u hu ihu =>
      change S u=R u at ihu
      change S (r • u)=R (r • u)
      rw [map_smul,map_smul,ihu]
  exact closure_minimal hp hc (generalTensorCreation_dense c M z)

def rawTensorMap (f : M.V →ₗ[𝕜] M.V) (g : (N).V →ₗ[𝕜] (N).V) : c.rawTensor M →ₗ[𝕜] c.rawTensor M :=
  TensorProduct.map f g

omit [StarModule 𝕜 B] [StarModule 𝕜 C] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem rawTensorMap_tmul (f : M.V →ₗ[𝕜] M.V) (g : (N).V →ₗ[𝕜] (N).V) (x : M.V) (y : (N).V) :
    c.rawTensorMap M f g (c.rawInternalTmul M x y)=c.rawInternalTmul M (f x) (g y) := rfl

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem rawTensorMap_pair (f : M.V →ₗ[𝕜] M.V) (g : (N).V →ₗ[𝕜] (N).V) (φ : C →+ C)
    (h : ∀ x x' y y', (N).inner (g y) (c.representation (M.inner (f x) (f x')) (g y'))=
      φ ((N).inner y (c.representation (M.inner x x') y'))) (p q : c.rawTensor M) :
    c.rawInternalPairing M (c.rawTensorMap M f g p) (c.rawTensorMap M f g q)=φ (c.rawInternalPairing M p q) := by
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    induction q using TensorProduct.inductionOn with
    | tmul x' y' =>
      change c.rawInternalPairing M (c.rawTensorMap M f g (c.rawInternalTmul M x y))
        (c.rawTensorMap M f g (c.rawInternalTmul M x' y')) = φ (c.rawInternalPairing M (c.rawInternalTmul M x y) (c.rawInternalTmul M x' y'))
      rw [rawTensorMap_tmul,rawTensorMap_tmul,rawInternalPairing_tmul_left,rawInternalPairing_tmul_left,
        rawInternalPairingOn_tmul,rawInternalPairingOn_tmul]
      exact h _ _ _ _
    | add a b ha hb => rw [map_add,rawInternalPairing_add_right,rawInternalPairing_add_right,map_add,ha,hb]
  | add a b ha hb => rw [map_add,rawInternalPairing_add_left,rawInternalPairing_add_left,map_add,ha,hb]

theorem rawTensorMap_bound (f : M.V →ₗ[𝕜] M.V) (g : (N).V →ₗ[𝕜] (N).V) (φ : C →+ C)
    (h : ∀ p q, c.rawInternalPairing M (c.rawTensorMap M f g p) (c.rawTensorMap M f g q)=φ (c.rawInternalPairing M p q))
    (hn : ∀ b, ‖φ b‖=‖b‖) (p : c.rawTensor M) :
    ‖(P).pair (c.rawTensorMap M f g p) (c.rawTensorMap M f g p)‖ ≤ (1:ℝ)^2*‖(P).pair p p‖ := by
  change ‖c.rawInternalPairing M (c.rawTensorMap M f g p) (c.rawTensorMap M f g p)‖ ≤ _
  rw [h,hn,one_pow,one_mul]
  rfl

def tensorIsometricMap (f : M.V →ₗ[𝕜] M.V) (g : (N).V →ₗ[𝕜] (N).V) (φ : C →+ C)
    (h : ∀ p q, c.rawInternalPairing M (c.rawTensorMap M f g p) (c.rawTensorMap M f g q)=φ (c.rawInternalPairing M p q))
    (hn : ∀ b, ‖φ b‖=‖b‖) : (H).V →L[𝕜] (H).V :=
  (P).extend (P) (c.rawTensorMap M f g) 1 zero_le_one (c.rawTensorMap_bound M f g φ h hn)

theorem tensorIsometricMap_creation (f : M.V →ₗ[𝕜] M.V) (g : (N).V →ₗ[𝕜] (N).V) (φ : C →+ C)
    (h : ∀ p q, c.rawInternalPairing M (c.rawTensorMap M f g p) (c.rawTensorMap M f g q)=φ (c.rawInternalPairing M p q))
    (hn : ∀ b, ‖φ b‖=‖b‖) (x : M.V) (y : (N).V) :
    c.tensorIsometricMap M f g φ h hn (T x y)=T (f x) (g y) := by
  exact ((P).extend_embed (P) _ _ _ _ _).trans (congrArg (P).embed (c.rawTensorMap_tmul M f g x y))

theorem tensorIsometricMap_inner (f : M.V →ₗ[𝕜] M.V) (g : (N).V →ₗ[𝕜] (N).V) (φ : C →+ C)
    (h : ∀ p q, c.rawInternalPairing M (c.rawTensorMap M f g p) (c.rawTensorMap M f g q)=φ (c.rawInternalPairing M p q))
    (hn : ∀ b, ‖φ b‖=‖b‖) (p q : (H).V) :
    (H).inner (c.tensorIsometricMap M f g φ h hn p) (c.tensorIsometricMap M f g φ h hn q)=φ ((H).inner p q) := by
  let S := c.tensorIsometricMap M f g φ h hn
  have hφ : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hn).continuous
  have hL : Continuous fun z : (H).V × (H).V => (H).inner (S z.1) (S z.2) :=
    (H).continuous_pairing.comp ((S.continuous.comp continuous_fst).prodMk (S.continuous.comp continuous_snd))
  have hR : Continuous fun z : (H).V × (H).V => φ ((H).inner z.1 z.2) := hφ.comp (H).continuous_pairing
  refine (P).denseRange_embed.induction_on₂ (isClosed_eq hL hR) (fun u v => ?_) p q
  calc (H).inner (S ((P).embed u)) (S ((P).embed v)) =
      (H).inner ((P).embed (c.rawTensorMap M f g u)) ((P).embed (c.rawTensorMap M f g v)) := by
        rw [show S ((P).embed u)=(P).embed (c.rawTensorMap M f g u) from (P).extend_embed (P) _ _ _ _ _,
          show S ((P).embed v)=(P).embed (c.rawTensorMap M f g v) from (P).extend_embed (P) _ _ _ _ _]
    _ = φ ((H).inner ((P).embed u) ((P).embed v)) :=
      ((P).inner_embed _ _).trans ((h u v).trans (congrArg φ ((P).inner_embed u v).symm))

theorem tensorIsometricMap_norm (f : M.V →ₗ[𝕜] M.V) (g : (N).V →ₗ[𝕜] (N).V) (φ : C →+ C)
    (h : ∀ p q, c.rawInternalPairing M (c.rawTensorMap M f g p) (c.rawTensorMap M f g q)=φ (c.rawInternalPairing M p q))
    (hn : ∀ b, ‖φ b‖=‖b‖) (p : (H).V) : ‖c.tensorIsometricMap M f g φ h hn p‖=‖p‖ := by
  have he : ‖c.tensorIsometricMap M f g φ h hn p‖^2=‖p‖^2 := by
    rw [← (H).inner_norm, c.tensorIsometricMap_inner M f g φ h hn,hn,(H).inner_norm]
  nlinarith [norm_nonneg (c.tensorIsometricMap M f g φ h hn p),norm_nonneg p]

variable (E : EquivariantHilbertModule β)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [StarModule 𝕜 C] in
theorem tensorAct_pair (a : G) (x x' : E.hilbert.V) (y y' : (N).V) :
    (N).inner (c.E.act a y) (c.representation (E.hilbert.inner (E.act a x) (E.act a x')) (c.E.act a y'))=
      γ a ((N).inner y (c.representation (E.hilbert.inner x x') y')) := by
  rw [E.act_inner,← c.representation_equivariant]
  change (N).inner (c.E.act a y) (c.E.act a (c.representation (E.hilbert.inner x x') (c.E.act a⁻¹ (c.E.act a y')))) = _
  rw [show c.E.act a⁻¹ (c.E.act a y')=y' from by simpa only [inv_inv] using c.E.act_inv a⁻¹ y',c.E.act_inner]

def tensorCoefficientMap (γ : IsometricAction 𝕜 G C) (a : G) : C →+ C where
  toFun := γ a
  map_zero' := map_zero (γ a)
  map_add' := map_add (γ a)

def tensorActCLM (a : G) : (c.tensorHilbert E.hilbert).V →L[𝕜] (c.tensorHilbert E.hilbert).V :=
  c.tensorIsometricMap E.hilbert (E.act a).toLinearEquiv.toLinearMap (c.E.act a).toLinearEquiv.toLinearMap
    (tensorCoefficientMap γ a) (c.rawTensorMap_pair E.hilbert _ _ (tensorCoefficientMap γ a)
      (tensorAct_pair c E a)) (γ.norm_apply a)

theorem tensorActCLM_creation (a : G) (x : E.hilbert.V) (y : (N).V) :
    c.tensorActCLM E a (c.generalTensorCreation E.hilbert x y)=c.generalTensorCreation E.hilbert (E.act a x) (c.E.act a y) :=
  c.tensorIsometricMap_creation E.hilbert _ _ _ _ _ x y

theorem tensorActCLM_inner (a : G) (p q : (c.tensorHilbert E.hilbert).V) :
    (c.tensorHilbert E.hilbert).inner (c.tensorActCLM E a p) (c.tensorActCLM E a q)=γ a ((c.tensorHilbert E.hilbert).inner p q) :=
  c.tensorIsometricMap_inner E.hilbert _ _ _ _ _ p q

theorem tensorActCLM_norm (a : G) (p : (c.tensorHilbert E.hilbert).V) : ‖c.tensorActCLM E a p‖=‖p‖ :=
  c.tensorIsometricMap_norm E.hilbert _ _ _ _ _ p

theorem tensorActCLM_one : c.tensorActCLM E 1 = 1 := by
  apply c.tensor_ext E.hilbert
  intro x y
  rw [tensorActCLM_creation,E.act_one,c.E.act_one]
  rfl

theorem tensorActCLM_mul (a b : G) : c.tensorActCLM E (a*b) = (c.tensorActCLM E a).comp (c.tensorActCLM E b) := by
  apply c.tensor_ext E.hilbert
  intro x y
  rw [tensorActCLM_creation,E.act_mul,c.E.act_mul,ContinuousLinearMap.comp_apply,tensorActCLM_creation,tensorActCLM_creation]

theorem tensorActCLM_right (a : G) (b : C) : (c.tensorActCLM E a).comp ((c.tensorHilbert E.hilbert).right b)=
    ((c.tensorHilbert E.hilbert).right (γ a b)).comp (c.tensorActCLM E a) := by
  apply c.tensor_ext E.hilbert
  intro x y
  rw [ContinuousLinearMap.comp_apply,← generalTensorCreation_right,tensorActCLM_creation,c.E.act_right,
    generalTensorCreation_right,ContinuousLinearMap.comp_apply,tensorActCLM_creation]

abbrev tensorEquivariant : EquivariantHilbertModule γ where
  hilbert := c.tensorHilbert E.hilbert
  act a :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (c.tensorActCLM E a).toLinearMap (c.tensorActCLM E a⁻¹).toLinearMap
        (by rw [← ContinuousLinearMap.toLinearMap_comp,← tensorActCLM_mul,mul_inv_cancel,tensorActCLM_one]; rfl)
        (by rw [← ContinuousLinearMap.toLinearMap_comp,← tensorActCLM_mul,inv_mul_cancel,tensorActCLM_one]; rfl)
      norm_map' := c.tensorActCLM_norm E a }
  act_one p := DFunLike.congr_fun (c.tensorActCLM_one E) p
  act_mul a b p := DFunLike.congr_fun (c.tensorActCLM_mul E a b) p
  act_right a p b := DFunLike.congr_fun (c.tensorActCLM_right E a b) p
  act_inner := c.tensorActCLM_inner E

theorem tensorEquivariant_creation (a : G) (x : E.hilbert.V) (y : (N).V) :
    (c.tensorEquivariant E).act a (c.generalTensorCreation E.hilbert x y)=c.generalTensorCreation E.hilbert (E.act a x) (c.E.act a y) :=
  c.tensorActCLM_creation E a x y

instance tensorEquivariant_stronglyContinuous [TopologicalSpace G] [E.StronglyContinuous] [c.E.StronglyContinuous] :
    (c.tensorEquivariant E).StronglyContinuous where
  continuous_orbit z := by
    refine Bost.KK.External.continuous_of_dense_isometric (fun a u => (c.tensorEquivariant E).act a u)
      (fun a => (c.tensorEquivariant E).act a |>.isometry) (c.generalTensorCreation_dense E.hilbert) (fun u hu => ?_) z
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨x,y⟩,rfl⟩ := hu
      have h₁ := EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) x
      have h₂ := EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := c.E) y
      exact ((c.generalTensorCreation E.hilbert).continuous.comp h₁).clm_apply h₂ |>.congr
        (fun a => (c.tensorEquivariant_creation E a x y).symm)
    | zero =>
      apply (continuous_const : Continuous fun _ : G => (0 : (c.tensorHilbert E.hilbert).V)).congr
      intro a
      exact (map_zero ((c.tensorEquivariant E).act a)).symm
    | add u v hu hv ihu ihv => exact (ihu.add ihv).congr (fun a => (map_add ((c.tensorEquivariant E).act a) u v).symm)
    | smul r u hu ihu => exact (ihu.const_smul r).congr (fun a => (map_smul ((c.tensorEquivariant E).act a) r u).symm)

end Bost.Analytic.KasparovCorrespondence
