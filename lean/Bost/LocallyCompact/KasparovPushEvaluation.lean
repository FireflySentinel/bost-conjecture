module

public import Bost.LocallyCompact.KasparovPushSpan
public import Bost.KK.Descent.Amplify
public import Bost.KK.Descent.PushWitness
public import Bost.KK.Fiber.EvalHom
public import Bost.LocallyCompact.KasparovPushIdeal

@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter
open scoped Classical

namespace Bost.Analytic.CoefficientIdeal

open KK Statement

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {B C : Type u}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C]
  [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (f : B →⋆ₙₐ[𝕜] C)


open scoped unitInterval

variable [Fact (IsCStar 𝕜 C)]

def alongPath : C(I,B) →⋆ₙₐ[𝕜] C(I,C) where
  toFun b := ⟨fun t => f (b t), (AddMonoidHomClass.continuous_of_bound f 1
    (fun x => by rw [one_mul]; exact RealCStar.norm_map_le Fact.out f x)).comp b.continuous⟩
  map_zero' := ContinuousMap.ext fun _ => map_zero f
  map_mul' _ _ := ContinuousMap.ext fun _ => map_mul f _ _
  map_add' _ _ := ContinuousMap.ext fun _ => map_add f _ _
  map_smul' _ _ := ContinuousMap.ext fun _ => map_smul f _ _
  map_star' _ := ContinuousMap.ext fun _ => map_star f _

namespace Evaluation

variable {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A}
  {x : KasparovCycle.{u} α β} {y : KasparovCycle.{u} α γ}
  {P : KasparovCycle.{u} α (sectionAction (J := I) β)}
  {Q : KasparovCycle.{u} α (sectionAction (J := I) γ)} {t : I}
  (e : KasparovFiberEvaluation P t x)
  (w : KasparovCycle.PushWitness x f y)
  (W : KasparovCycle.PushWitness P (alongPath f) Q)

local notation "M" => Q.E.hilbert
local notation "N" => y.E.hilbert
local notation "U₀" => (fun p : P.E.hilbert.V × C(I,C) => W.T (Prod.fst p) (Prod.snd p))
local notation "V₀" => (fun p : P.E.hilbert.V × C(I,C) => w.T (e.map (Prod.fst p)) ((Prod.snd p) t))

omit [CStarRing A] in
theorem on_inner (p q : P.E.hilbert.V × C(I,C)) :
    (N).inner ((V₀) p) ((V₀) q) =
      Fiber.evalCoefficientHom (𝕜 := 𝕜) t ((M).inner ((U₀) p) ((U₀) q)) := by
  dsimp only
  rw [w.inner,e.inner,W.inner]
  rfl

def eta : (M).V →L[𝕜] (N).V :=
  ModuleSpan.extend (M) (N) (U₀) (V₀)

omit [CStarRing A] in
theorem eta_apply (z : P.E.hilbert.V) (b : C(I,C)) :
    eta f e w W (W.T z b) = w.T (e.map z) (b t) :=
  ModuleSpan.extend_apply (M) (N) (U₀) (V₀) (Fiber.evalCoefficientHom t)
    W.dense (fun a => a.norm_coe_le_norm t) (on_inner f e w W) (z,b)

omit [CStarRing A] in
theorem eta_inner (z z' : (M).V) :
    (N).inner (eta f e w W z) (eta f e w W z') = (M).inner z z' t :=
  ModuleSpan.extend_inner (M) (N) (U₀) (V₀) (Fiber.evalCoefficientHom t)
    W.dense (fun a => a.norm_coe_le_norm t) (on_inner f e w W) z z'

omit [CStarRing A] in
theorem eta_dense : DenseRange (eta f e w W) := by
  let R := (eta f e w W).range.topologicalClosure
  have hR : IsClosed (R : Set (N).V) := Submodule.isClosed_topologicalClosure _
  intro z
  change z ∈ R
  apply Amplify.mem_of_dense w.dense R hR
  intro u b
  refine closure_minimal ?_ (hR.preimage (w.T.flip b).continuous) (e.dense u)
  rintro _ ⟨a,rfl⟩
  change w.T (e.map a) b ∈ R
  apply Submodule.le_topologicalClosure
  exact ⟨W.T a (ContinuousMap.const _ b), eta_apply f e w W a _⟩

omit [CStarRing A] in
theorem ext (L R : (M).V →L[𝕜] (N).V)
    (h : ∀ z b, L (W.T z b) = R (W.T z b)) (a : (M).V) : L a = R a := by
  apply sub_eq_zero.mp
  exact Amplify.mem_of_dense W.dense (L-R).ker (L-R).isClosed_ker
    (fun z b => sub_eq_zero.mpr (h z b)) a

def evaluation : KasparovFiberEvaluation Q t y where
  map := eta f e w W
  dense := eta_dense f e w W
  right a b := by
    refine ext f W ((eta f e w W).comp ((M).right b))
      (((N).right (b t)).comp (eta f e w W)) ?_ a
    intro z d
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← W.right,eta_apply,
      eta_apply,← w.right]
    rfl
  inner := eta_inner f e w W
  action g a := by
    refine ext f W ((eta f e w W).comp (Q.E.act g).toLinearIsometry.toContinuousLinearMap)
      ((y.E.act g).toLinearIsometry.toContinuousLinearMap.comp (eta f e w W)) ?_ a
    intro z b
    change eta f e w W (Q.E.act g (W.T z b)) = y.E.act g (eta f e w W (W.T z b))
    rw [W.act,eta_apply,eta_apply,w.act,e.action]
    rfl
  grading a := by
    refine ext f W ((eta f e w W).comp Q.grading.val)
      (y.grading.val.comp (eta f e w W)) ?_ a
    intro z b
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,W.grading,eta_apply,
      eta_apply,w.grading,e.grading]
  representation c a := by
    refine ext f W ((eta f e w W).comp (Q.representation c))
      ((y.representation c).comp (eta f e w W)) ?_ a
    intro z b
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,W.rep,eta_apply,
      eta_apply,w.rep,e.representation]
  operator a := by
    refine ext f W ((eta f e w W).comp Q.operator.val)
      (y.operator.val.comp (eta f e w W)) ?_ a
    intro z b
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,W.operator,eta_apply,
      eta_apply,w.operator,e.operator]

end Evaluation
end Bost.Analytic.CoefficientIdeal
