module

public import Bost.KK.Orbit.ProductFibers
public import Bost.KK.Orbit.ReconstructionData
public import Bost.KK.Orbit.CreationFromGenerators

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open ContinuousLinearMap CategoryTheory

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] ProductWith Obj.res Obj.pullback StarObj restrictedCycle

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) {X : Obj.{u} 𝕜 U} {Y : Obj.{u} 𝕜 G}
  (d e : (indObj U X).Cycle Y)

local instance orbitReconstructCoeff : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

local notation "c" => restrictedCycle U X Y d
local notation "M₀" => d.E.hilbert
local notation "N" => e.E.hilbert
local notation "R" => GAlgebra.carrier (Obj.alg (indObj U X))
local notation "A" => X.alg.carrier
local notation "B" => Y.alg.carrier
local notation "E" => fiberModules U c
local notation "H" => Coproduct.moduleSum E
local notation "IC" => indCycle U c
local notation "CC" => counitPullback U Y
local notation "s" => representatives U

variable {T : (indCycle U (restrictedCycle U X Y d)).E.hilbert.V →L[𝕜] (counitPullback U Y).E.hilbert.V →L[𝕜] e.E.hilbert.V}
  (hT : ProductWith (indCycle U (restrictedCycle U X Y d)).toKasparovCycle (counitPullback U Y).toKasparovCycle e.toKasparovCycle T)

local notation "gen" => fiberGen U c e T

def targetGen (a : R) (j : Cosets U × ((c).E.hilbert.V × B)) : (M₀).V :=
  d.representation (singleCoeff U j.1 (a j.1)) (d.E.act (s j.1) ((E j.1).right j.2.2 j.2.1))

include hT in
omit [T2Space G] in
theorem targetGen_inner (a b : R) (i j : Cosets U × ((c).E.hilbert.V × B)) :
    (M₀).inner (targetGen U d a i) (targetGen U d b j) =
      (N).inner (e.representation a (gen i)) (e.representation b (gen j)) := by
  rcases i with ⟨i,x,l⟩
  rcases j with ⟨j,y,m⟩
  rw [fiberGen_rep U c e hT a i x l,fiberGen_rep U c e hT b j y m,← fiberGen_inner U c e hT]
  by_cases h : i=j
  · subst j
    change (M₀).inner (d.representation (singleCoeff U i (a i)) (d.E.act (s i) ((E i).right l x)))
      (d.representation (singleCoeff U i (b i)) (d.E.act (s i) ((E i).right m y))) =
      (H).inner (Coproduct.inj E i ((E i).right l ((c).representation (a i) x)))
        (Coproduct.inj E i ((E i).right m ((c).representation (b i) y)))
    rw [← representation_translation U d,← representation_translation U d,d.E.act_inner,Coproduct.inj_inner,
      twisted_rep_right U c,twisted_rep_right U c,twistedModule_inner]
    rfl
  · change (M₀).inner (d.representation (singleCoeff U i (a i)) (d.E.act (s i) ((E i).right l x)))
      (d.representation (singleCoeff U j (b j)) (d.E.act (s j) ((E j).right m y))) =
      (H).inner (Coproduct.inj E i _) (Coproduct.inj E j _)
    let u := singleCoeff U i (a i)
    let v := singleCoeff U j (b j)
    have hz : star u * v = 0 := by
      change star (singleCoeff U i (a i)) * singleCoeff U j (b j) = 0
      rw [singleCoeff_star U,singleCoeff_orthogonal U i j h]
    have hrep : d.representation (star u) * d.representation v = 0 := by
      rw [← map_mul,hz,map_zero]
    calc
      _ = (M₀).inner (d.E.act (s i) ((E i).right l x)) ((d.representation (star u) * d.representation v) (d.E.act (s j) ((E j).right m y))) :=
        d.representation_star u _ _
      _ = 0 := by rw [hrep,zero_apply,(M₀).inner_zero_right]
      _ = _ := (Coproduct.inj_inner_ne E h _ _).symm


def reconstructAt (a : R) : (N).V →L[𝕜] (M₀).V := creationExtension (gen) (targetGen U d a)

include hT in
omit [T2Space G] in
theorem reconstructAt_gen (a : R) (j : Cosets U × ((c).E.hilbert.V × B)) : reconstructAt U d e (T := T) a (gen j) = targetGen U d a j :=
  creationExtension_gen _ _ (fiberGen_dense U c e hT) (e.representation a) (targetGen_inner U d e hT a a) j

include hT in
omit [T2Space G] in
theorem reconstructAt_norm (a : R) : ‖reconstructAt U d e (T := T) a‖ ≤ ‖a‖ :=
  (creationExtension_norm _ _ (fiberGen_dense U c e hT) (e.representation a) (targetGen_inner U d e hT a a)).trans
    (e.representation_bound a)

def reconstruct : R →L[𝕜] ((N).V →L[𝕜] (M₀).V) :=
  LinearMap.mkContinuous ({
    toFun := reconstructAt U d e (T := T)
    map_add' a b := by
      apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
      intro x hx
      rcases hx with ⟨j,rfl⟩
      rw [add_apply,reconstructAt_gen U d e hT,reconstructAt_gen U d e hT,reconstructAt_gen U d e hT]
      change d.representation (singleCoeff U j.1 ((a+b) j.1)) _ = _
      have h : singleCoeff U (X := X) j.1 ((a+b) j.1) =
          singleCoeff U j.1 (a j.1) + singleCoeff U j.1 (b j.1) := by
        ext i; by_cases he : i=j.1 <;> simp [singleCoeff,HilbertModule.singletonSection,he]
      rw [h,map_add,add_apply]; rfl
    map_smul' r a := by
      apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
      rintro _ ⟨j,rfl⟩
      change reconstructAt U d e (T := T) (r • a) (gen j) = r • reconstructAt U d e (T := T) a (gen j)
      rw [reconstructAt_gen U d e hT,reconstructAt_gen U d e hT]
      have h : singleCoeff U (X := X) j.1 ((r • a) j.1) = r • singleCoeff U j.1 (a j.1) := by
        ext i; by_cases he : i=j.1 <;> simp [singleCoeff,HilbertModule.singletonSection,he]
      unfold targetGen
      rw [h,map_smul,smul_apply]
  } : R →ₗ[𝕜] ((N).V →L[𝕜] (M₀).V)) 1 (fun a => by rw [one_mul]; exact reconstructAt_norm U d e hT a)

omit [T2Space G] in
theorem reconstruct_gen (a : R) (i : Cosets U × ((c).E.hilbert.V × B)) : reconstruct U d e hT a (gen i) = targetGen U d a i :=
  reconstructAt_gen U d e hT a i

omit [T2Space G] in
theorem reconstruct_inner (a b : R) (x y : (N).V) :
    (M₀).inner (reconstruct U d e hT a x) (reconstruct U d e hT b y) =
      (N).inner x (e.representation (star a*b) y) := by
  have hL : Continuous fun z : (N).V × (N).V =>
      (M₀).inner (reconstruct U d e hT a z.1) (reconstruct U d e hT b z.2) :=
    (M₀).continuous_pairing.comp ((reconstruct U d e hT a).continuous.prodMap (reconstruct U d e hT b).continuous)
  have hR : Continuous fun z : (N).V × (N).V => (N).inner (e.representation a z.1) (e.representation b z.2) :=
    (N).continuous_pairing.comp ((e.representation a).continuous.prodMap (e.representation b).continuous)
  rw [map_mul,mul_apply_eq_comp,← e.representation_star]
  refine (denseRange_combination (N) gen (fiberGen_dense U c e hT)).induction_on₂ (isClosed_eq hL hR) (fun u v => ?_) x y
  change (M₀).inner (reconstruct U d e hT a (Finsupp.linearCombination 𝕜 gen u)) (reconstruct U d e hT b (Finsupp.linearCombination 𝕜 gen v)) =
    (N).inner (e.representation a (Finsupp.linearCombination 𝕜 gen u)) (e.representation b (Finsupp.linearCombination 𝕜 gen v))
  have ha : reconstruct U d e hT a (Finsupp.linearCombination 𝕜 gen u) =
      Finsupp.linearCombination 𝕜 (targetGen U d a) u :=
    creationExtension_comb _ _ (fiberGen_dense U c e hT) (e.representation a) (targetGen_inner U d e hT a a) u
  have hb : reconstruct U d e hT b (Finsupp.linearCombination 𝕜 gen v) =
      Finsupp.linearCombination 𝕜 (targetGen U d b) v :=
    creationExtension_comb _ _ (fiberGen_dense U c e hT) (e.representation b) (targetGen_inner U d e hT b b) v
  rw [ha,hb]
  have hcomb (L : (N).V →L[𝕜] (N).V) (p : (Cosets U × ((c).E.hilbert.V × B)) →₀ 𝕜) :
      Finsupp.linearCombination 𝕜 (L ∘ gen) p = L (Finsupp.linearCombination 𝕜 gen p) := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | single j r => simp [Finsupp.linearCombination_single]
  calc
    _ = (N).inner (Finsupp.linearCombination 𝕜 (e.representation a ∘ gen) u)
          (Finsupp.linearCombination 𝕜 (e.representation b ∘ gen) v) :=
      mixed_combination_inner (N) (M₀) (e.representation a ∘ gen) (e.representation b ∘ gen)
        (targetGen U d a) (targetGen U d b) (targetGen_inner U d e hT a b) u v
    _ = _ := by rw [hcomb,hcomb]

omit [T2Space G] in
theorem reconstruct_rep (a b : R) (x : (N).V) :
    d.representation a (reconstruct U d e hT b x) = reconstruct U d e hT (a*b) x := by
  suffices he : (d.representation a).comp (reconstruct U d e hT b) = reconstruct U d e hT (a*b) from DFunLike.congr_fun he x
  apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
  rintro _ ⟨⟨i,x,b'⟩,rfl⟩
  rw [ContinuousLinearMap.comp_apply,reconstruct_gen,reconstruct_gen]
  change d.representation a (d.representation (singleCoeff U i (b i)) _) =
    d.representation (singleCoeff U i ((a*b) i)) _
  rw [← mul_apply_eq_comp,← map_mul,singleCoeff_mul U]
  rfl

omit [T2Space G] in
theorem reconstruct_grading (a : R) (x : (N).V) :
    d.grading.val (reconstruct U d e hT a x) = reconstruct U d e hT a (e.grading.val x) := by
  suffices h : d.grading.val.comp (reconstruct U d e hT a) = (reconstruct U d e hT a).comp e.grading.val from DFunLike.congr_fun h x
  apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
  rintro _ ⟨⟨i,x,b⟩,rfl⟩
  change d.grading.val (reconstruct U d e hT a (gen (i,x,b))) =
    reconstruct U d e hT a (e.grading.val (gen (i,x,b)))
  rw [reconstruct_gen U d e hT,fiberGen_grade U c e hT i x b,reconstruct_gen U d e hT]
  change d.grading.val (d.representation (singleCoeff U i (a i)) (d.E.act (s i) ((E i).right b x))) =
    d.representation (singleCoeff U i (a i)) (d.E.act (s i) ((E i).right b (d.grading.val x)))
  rw [show d.grading.val (d.representation (singleCoeff U i (a i)) (d.E.act (s i) ((E i).right b x))) =
    d.representation (singleCoeff U i (a i)) (d.grading.val (d.E.act (s i) ((E i).right b x))) from
      DFunLike.congr_fun (d.representation_even _) _]
  congr 1
  have he := congrArg (fun F : (M₀).adjointable => F.val (d.E.act (s i) ((E i).right b x))) (d.grading_equivariant (s i))
  change d.E.act (s i) (d.grading.val (d.E.act (s i)⁻¹ (d.E.act (s i) ((E i).right b x)))) = _ at he
  rw [← d.E.act_mul,inv_mul_cancel,d.E.act_one] at he
  rw [← he]
  congr 1
  exact ((M₀).isAdjoint_star d.grading).rightLinear x _

omit [T2Space G] in
theorem reconstruct_action (g : G) (a : R) (x : (N).V) :
    d.E.act g (reconstruct U d e hT a x) =
      reconstruct U d e hT (indAction U X g a) (e.E.act g x) := by
  suffices h : (d.E.act g).toLinearIsometry.toContinuousLinearMap.comp (reconstruct U d e hT a) =
      (reconstruct U d e hT (indAction U X g a)).comp (e.E.act g).toLinearIsometry.toContinuousLinearMap from DFunLike.congr_fun h x
  apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
  rintro _ ⟨⟨i,x,b⟩,rfl⟩
  change d.E.act g (reconstruct U d e hT a (gen (i,x,b))) =
    reconstruct U d e hT (indAction U X g a) (e.E.act g (gen (i,x,b)))
  rw [reconstruct_gen U d e hT,fiberGen_act U c e hT g i x b,reconstruct_gen U d e hT]
  change d.E.act g (d.representation (singleCoeff U i (a i)) (d.E.act (s i) ((E i).right b x))) =
    d.representation (singleCoeff U (g • i) ((indAction U X g a) (g • i)))
      (d.E.act (s (g • i)) ((E (g • i)).right (Y.alg.action g b) (d.E.act (orbitCocycle U g (g • i) : G) x)))
  rw [representation_act U d, indAction_singleCoeff U]
  have hc : (indAction U X g a) (g • i) = X.alg.action (orbitCocycle U g (g • i)) (a i) := by
    rw [indAction_apply,inv_smul_smul]; rfl
  rw [hc]
  congr 1
  change d.E.act g (d.E.act (s i) ((M₀).right (Y.alg.action (s i)⁻¹ b) x)) =
      d.E.act (s (g • i)) ((M₀).right (Y.alg.action (s (g • i))⁻¹ (Y.alg.action g b)) (d.E.act (orbitCocycle U g (g • i) : G) x))
  simp only [d.E.act_right,← d.E.act_mul]
  have hh := orbitCocycle_mul U g (g • i)
  rw [inv_smul_smul] at hh
  rw [hh]
  have hβ (k : G) (b : B) : Y.alg.action k (Y.alg.action k⁻¹ b) = b := by
    rw [← Y.alg.action.mul_apply,mul_inv_cancel,Y.alg.action.one_apply]
  rw [hβ,hβ]


end Bost.KK.Orbit
