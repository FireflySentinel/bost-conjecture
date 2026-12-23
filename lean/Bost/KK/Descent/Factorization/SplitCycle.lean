module

public import Bost.KK.Descent.Factorization.Kernel
public import Bost.KK.HomomorphismHomotopy

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap

set_option backward.isDefEq.respectTransparency false
open scoped unitInterval

namespace Bost.KK.Factorization

open Analytic Statement _root_.Bost.KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A X Y : Obj.{u} 𝕜 G} (p : EquivHom X Y) (f g : EquivHom A X)
  (hfg : ∀ a : A.alg.carrier, f.toHom a - g.toHom a ∈ Kernel.sub p)

namespace Kernel

include hfg in

def kernelCycle : A.Cycle X := by
  letI : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  let φ := (leftHom p).comp f.toHom
  let ψ := (leftHom p).comp g.toHom
  have hn (h : EquivHom A X) (a : A.alg.carrier) :
      ‖((leftHom p).comp h.toHom) a‖ ≤ ‖a‖ :=
    (leftHom_norm_le p (h.toHom a)).trans (h.norm_le a)
  have he (h : EquivHom A X) (t : G) (a : A.alg.carrier) :
      (equivariantModule p).translate t (((leftHom p).comp h.toHom) a) =
        ((leftHom p).comp h.toHom) (A.alg.action t a) := by
    change (equivariantModule p).translate t (leftHom p (h.toHom a)) = _
    rw [leftHom_equivariant,← h.equivariant]
    rfl
  have hK (a : A.alg.carrier) :
      (φ a).val-(ψ a).val ∈ (ambientModule p).compactOperators := by
    change (leftHom p (f.toHom a)).val-(leftHom p (g.toHom a)).val ∈ _
    change ((leftHom p (f.toHom a))-(leftHom p (g.toHom a))).val ∈ _
    rw [← map_sub]
    exact leftHom_compact p _ (hfg a)
  exact quasihomContinuous (equivariantModule p) (module_countablyGenerated p) φ ψ
    (hn f) (hn g) (he f) (he g) hK

def kernelSelfCycle : A.Cycle (Kernel.obj p) := by
  change ContinuousKasparovCycle A.alg.action (action p)
  letI : Fact (IsCStar 𝕜 (sub p)) := ⟨kernelIsCStar p⟩
  let E := selfEquivariantModule (action p)
  letI : E.StronglyContinuous :=
    ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := action p) x⟩
  let φ := (leftSelfHom p).comp f.toHom
  let ψ := (leftSelfHom p).comp g.toHom
  have hn (h : EquivHom A X) (a : A.alg.carrier) :
      ‖((leftSelfHom p).comp h.toHom) a‖ ≤ ‖a‖ :=
    (leftSelfHom_norm_le p (h.toHom a)).trans (h.norm_le a)
  have he (h : EquivHom A X) (t : G) (a : A.alg.carrier) :
      E.translate t (((leftSelfHom p).comp h.toHom) a) =
        ((leftSelfHom p).comp h.toHom) (A.alg.action t a) := by
    change (selfEquivariantModule (action p)).translate t (leftSelfHom p (h.toHom a)) =
      leftSelfHom p (h.toHom (A.alg.action t a))
    exact (leftSelfHom_equivariant p t (h.toHom a)).trans
      (congrArg (leftSelfHom p) (h.equivariant t a).symm)
  have hK (a : A.alg.carrier) :
      (φ a).val-(ψ a).val ∈ (selfModule p).compactOperators := by
    change ((leftSelfHom p (f.toHom a))-(leftSelfHom p (g.toHom a))).val ∈ _
    rw [← map_sub]
    exact leftSelfHom_compact p _ (hfg a)
  exact quasihomContinuous (β := action p) (B := sub p) E
    (self_countablyGenerated (B := sub p) (RealCStar.mem_closure_span_mul_star_rclike (kernelIsCStar p)))
    φ ψ (hn f) (hn g) (he f) (he g) hK

def constHom (X : Obj.{u} 𝕜 G) : EquivHom X X.path where
  toHom :=
    { toFun := fun a => ContinuousMap.const I a
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  equivariant _ _ := rfl

def pathKernel : EquivHom X.path Y := (X.ev 0).comp p

include hfg in
theorem pathKernel_diff (a : A.alg.carrier) :
    (f.comp (constHom X)).toHom a-(g.comp (constHom X)).toHom a ∈ sub (pathKernel p) := by
  change p.toHom (f.toHom a-g.toHom a)=0
  exact (mem_sub p _).mp (hfg a)

def kernelPathCycle : A.Cycle X.path :=
  kernelCycle (pathKernel p) (f.comp (constHom X)) (g.comp (constHom X))
    (pathKernel_diff p f g hfg)

def evalZero : sub (pathKernel p) →L[𝕜] sub p :=
  ((ContinuousMap.evalCLM 𝕜 (M := X.alg.carrier) 0).comp (linearSub (pathKernel p)).subtypeL).codRestrict
    (linearSub p) fun x => x.property

theorem evalZero_surj : Function.Surjective (evalZero p) := by
  intro x
  exact ⟨⟨ContinuousMap.const I x.val,x.property⟩,Subtype.ext rfl⟩

def evalOne : sub (pathKernel p) →L[𝕜] X.alg.carrier :=
  (ContinuousMap.evalCLM 𝕜 (M := X.alg.carrier) 1).comp (linearSub (pathKernel p)).subtypeL

theorem evalOne_surj : Function.Surjective (evalOne p) := by
  intro x
  let F : C(I,X.alg.carrier) := ⟨fun t => (t.val : 𝕜) • x,
    (RCLike.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩
  have hF : F ∈ sub (pathKernel p) := by
    change p.toHom (((0:ℝ):𝕜) • x)=0
    rw [RCLike.ofReal_zero,zero_smul,map_zero]
  refine ⟨⟨F,hF⟩,?_⟩
  change (((1:ℝ):𝕜) • x)=x
  rw [RCLike.ofReal_one,one_smul]

instance fullStarRing (X : Obj.{u} 𝕜 G) : StarRing
    ↥((selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)).adjointable) :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (selfHilbertModule (𝕜 := 𝕜))

def fullLeftHom (X : Obj.{u} 𝕜 G) : X.alg.carrier →⋆ₙₐ[𝕜]
    ↥((selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)).adjointable) where
  toFun b := ⟨selfLeft b,selfLeft (star b),selfLeft_isAdjoint b⟩
  map_zero' := Subtype.ext (map_zero selfLeft)
  map_add' a b := Subtype.ext (map_add selfLeft a b)
  map_smul' r a := Subtype.ext (map_smul selfLeft r a)
  map_mul' a b := Subtype.ext (map_mul selfLeft a b)
  map_star' a :=
    Subtype.ext (((selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)).isAdjoint_star
      ⟨selfLeft a,selfLeft (star a),selfLeft_isAdjoint a⟩).unique (selfLeft_isAdjoint a)).symm

theorem fullLeft_norm (b : X.alg.carrier) : ‖fullLeftHom X b‖ ≤ ‖b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun _ => norm_mul_le _ _

theorem fullLeft_equivariant (t : G) (b : X.alg.carrier) :
    (selfEquivariantModule X.alg.action).translate t (fullLeftHom X b) =
      fullLeftHom X (X.alg.action t b) :=
  Subtype.ext (ContinuousLinearMap.ext fun x => by
    change X.alg.action t (b*X.alg.action t⁻¹ x)=X.alg.action t b*x
    rw [map_mul,← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply])

theorem fullLeft_compact (b : X.alg.carrier) :
    (fullLeftHom X b).val ∈ (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)).compactOperators :=
  selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)

def fullCycle (f g : EquivHom A X) : A.Cycle X := by
  letI : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  let E := selfEquivariantModule X.alg.action
  letI : E.StronglyContinuous := ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) x⟩
  let φ := (fullLeftHom X).comp f.toHom
  let ψ := (fullLeftHom X).comp g.toHom
  have hn (h : EquivHom A X) (a : A.alg.carrier) :
      ‖((fullLeftHom X).comp h.toHom) a‖ ≤ ‖a‖ :=
    (fullLeft_norm (h.toHom a)).trans (h.norm_le a)
  have he (h : EquivHom A X) (t : G) (a : A.alg.carrier) :
      E.translate t (((fullLeftHom X).comp h.toHom) a) = ((fullLeftHom X).comp h.toHom) (A.alg.action t a) := by
    change (selfEquivariantModule X.alg.action).translate t (fullLeftHom X (h.toHom a)) = _
    rw [fullLeft_equivariant,← h.equivariant]
    rfl
  have hK (a : A.alg.carrier) : (φ a).val-(ψ a).val ∈ E.hilbert.compactOperators :=
    E.hilbert.compactOperators.sub_mem (fullLeft_compact (f.toHom a)) (fullLeft_compact (g.toHom a))
  exact quasihomContinuous E
    (self_countablyGenerated (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1))
    φ ψ (hn f) (hn g) (he f) (he g) hK

section DoubleMap

variable {B C : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C]
  [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {M : HilbertModule 𝕜 B} {N : HilbertModule 𝕜 C}

def doubleMap (U : M.V →L[𝕜] N.V) : (sumModule M M).V →L[𝕜] (sumModule N N).V :=
  (prodToSum N N).comp ((U.prodMap U).comp (sumToProd M M))

theorem doubleMap_surj (U : M.V →L[𝕜] N.V) (hU : Function.Surjective U) :
    Function.Surjective (doubleMap U) := by
  intro z
  obtain ⟨x,hx⟩ := hU z.1
  obtain ⟨y,hy⟩ := hU z.2
  exact ⟨sumMk M M x y,SumSpace.ext hx hy⟩

end DoubleMap

def evalZeroFiber :
    KasparovFiberEvaluation (kernelPathCycle p f g hfg).toKasparovCycle 0
      (kernelCycle p f g hfg).toKasparovCycle := by
  letI : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  letI : Fact (IsCStar 𝕜 X.path.alg.carrier) := ⟨X.path.admissible.2.1⟩
  let U : (ambientModule (pathKernel p)).V →L[𝕜] (ambientModule p).V := evalZero p
  refine
    { map := doubleMap U
      dense := (doubleMap_surj U (evalZero_surj p)).denseRange
      right := fun _ _ => SumSpace.ext rfl rfl
      inner := fun _ _ => rfl
      action := fun _ _ => SumSpace.ext rfl rfl
      grading := fun _ => SumSpace.ext rfl rfl
      representation := fun _ _ => SumSpace.ext rfl rfl
      operator := fun _ => SumSpace.ext rfl rfl }

def evalOneFiber :
    KasparovFiberEvaluation (kernelPathCycle p f g hfg).toKasparovCycle 1
      (fullCycle f g).toKasparovCycle := by
  letI : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  letI : Fact (IsCStar 𝕜 X.path.alg.carrier) := ⟨X.path.admissible.2.1⟩
  let U : (ambientModule (pathKernel p)).V →L[𝕜] (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)).V := evalOne p
  refine
    { map := doubleMap U
      dense := (doubleMap_surj U (evalOne_surj p)).denseRange
      right := fun _ _ => SumSpace.ext rfl rfl
      inner := fun _ _ => rfl
      action := fun _ _ => SumSpace.ext rfl rfl
      grading := fun _ => SumSpace.ext rfl rfl
      representation := fun _ _ => SumSpace.ext rfl rfl
      operator := fun _ => SumSpace.ext rfl rfl }

def kernelHomotopy : ContinuousKasparovHomotopy (kernelCycle p f g hfg) (fullCycle f g) :=
  ⟨kernelPathCycle p f g hfg,evalZeroFiber p f g hfg,evalOneFiber p f g hfg⟩

end Kernel

end Bost.KK.Factorization
