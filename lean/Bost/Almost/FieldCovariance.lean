module

public import Bost.Almost.FieldOperators
public import Bost.Almost.ScalarCovariance
public import Bost.Lafforgue.Poincare.ActionCont

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue.BanachField

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (F : BanachField Z) {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    (A : ∀ z, WeightedAction (𝕜 := ℂ) L (F.Fiber z))
    (hEmb : ∀ (g : G) (c : F.Core), ∃ d : F.Core, ∀ z, (A z).action g (F.emb z c) = F.emb z d)

def fieldActionMap (g : G) : F.sections →L[ℂ] F.sections :=
  F.fieldOp (fun z => ((A z).action g).toContinuousLinearMap) (L.weight g) (Real.exp_pos _).le
    (fun z => ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le ((A z).growth g))
    (fun c z₀ ε hε => by
      obtain ⟨d,hd⟩ := hEmb g c
      exact ⟨d,Eventually.of_forall fun z => by
        change ‖(A z).action g (F.emb z c)-F.emb z d‖ < ε
        rw [hd z,sub_self,norm_zero]; exact hε⟩)

@[simp] theorem fieldActionMap_apply (g : G) (x : F.sections) (z : Z) :
    (F.fieldActionMap A hEmb g x).val z = (A z).action g (x.val z) := rfl

theorem fieldActionMap_growth (g : G) (x : F.sections) :
    ‖F.fieldActionMap A hEmb g x‖ ≤ L.weight g*‖x‖ :=
  F.norm_le_of_forall (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun z => ((A z).growth g (x.val z)).trans
    (mul_le_mul_of_nonneg_left (F.norm_apply_le x.val z) (Real.exp_pos _).le)

def fieldActionEquiv (g : G) : F.sections ≃L[ℂ] F.sections :=
  ContinuousLinearEquiv.equivOfInverse (F.fieldActionMap A hEmb g) (F.fieldActionMap A hEmb g⁻¹)
    (fun x => Subtype.ext (lp.ext (funext fun z => by
      change (A z).action g⁻¹ ((A z).action g (x.val z)) = x.val z
      simpa only [inv_inv] using act_act_inv (A z) g⁻¹ (x.val z))))
    (fun x => Subtype.ext (lp.ext (funext fun z => act_act_inv (A z) g (x.val z))))

@[simp] theorem fieldActionEquiv_apply (g : G) (x : F.sections) (z : Z) :
    (F.fieldActionEquiv A hEmb g x).val z = (A z).action g (x.val z) := rfl

def fieldActionHom : G →* (F.sections ≃L[ℂ] F.sections) where
  toFun := F.fieldActionEquiv A hEmb
  map_one' := ContinuousLinearEquiv.ext <| funext fun x => Subtype.ext (lp.ext (funext fun z => by
    change (A z).action 1 (x.val z) = x.val z
    rw [map_one]
    rfl))
  map_mul' g h := ContinuousLinearEquiv.ext <| funext fun x => Subtype.ext (lp.ext (funext fun z => by
    change (A z).action (g*h) (x.val z) = (A z).action g ((A z).action h (x.val z))
    rw [map_mul]
    rfl))

variable (hOrbit : ∀ (c : F.Core) (g₀ : G) (ε : ℝ), 0 < ε →
    ∀ᶠ g in 𝓝 g₀, ∀ z, ‖(A z).action g (F.emb z c)-(A z).action g₀ (F.emb z c)‖ ≤ ε)

include hOrbit in
private theorem continuous_fieldAction_gen (f : C(Z, ℂ)) (c : F.Core) :
    Continuous fun g => F.fieldActionMap A hEmb g ⟨F.gen f c,F.gen_mem f c⟩ := by
  apply continuous_iff_continuousAt.mpr
  intro g₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(‖f‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hOrbit c g₀ δ hδ] with g hg
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (F.norm_le_of_forall (show 0 ≤ ε/2 by positivity) fun z => ?_) (half_lt_self hε)
  change ‖(A z).action g (f z • F.emb z c)-(A z).action g₀ (f z • F.emb z c)‖ ≤ ε/2
  rw [map_smul,map_smul,← smul_sub,norm_smul]
  calc
    _ ≤ (‖f‖+1)*δ := mul_le_mul ((f.norm_coe_le_norm z).trans (le_add_of_nonneg_right zero_le_one))
      (hg z) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [δ]; field_simp

include hOrbit in
theorem continuous_fieldAction (x : F.sections) : Continuous fun g => F.fieldActionMap A hEmb g x := by
  let S : Submodule ℂ F.Bounded := Submodule.span ℂ (Set.range fun p : C(Z,ℂ) × F.Core => F.gen p.1 p.2)
  have hS : S ≤ F.sections := Submodule.le_topologicalClosure S
  have hd : Dense {y : F.sections | y.val ∈ S} := by
    rw [dense_iff_closure_eq]
    apply eq_univ_of_forall
    intro y
    have he : ((↑) : F.sections → F.Bounded) '' {y : F.sections | y.val ∈ S} = S := by
      ext w
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      · intro hw
        exact ⟨⟨w,hS hw⟩,hw,rfl⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    change y.val ∈ closure (((↑) : F.sections → F.Bounded) '' {x : F.sections | x.val ∈ S})
    rw [he]
    exact y.property
  refine pt_continuous_of_dense (fun g y => F.fieldActionMap A hEmb g y) (fun g x y => map_sub _ x y) _ hd ?_ ?_ x
  · intro y hy
    have hspan (w : F.Bounded) (hw : w ∈ S) :
        Continuous fun g => F.fieldActionMap A hEmb g ⟨w,hS hw⟩ := by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨⟨f,c⟩,rfl⟩ := hw
        exact F.continuous_fieldAction_gen A hEmb hOrbit f c
      | zero => simpa only [show (⟨0,hS (S.zero_mem)⟩ : F.sections) = 0 from rfl,map_zero] using
          (continuous_const : Continuous fun _ : G => (0 : F.sections))
      | add x y hx hy hxc hyc => exact (hxc.add hyc).congr fun g => (map_add _ (⟨x,hS hx⟩ : F.sections) ⟨y,hS hy⟩).symm
      | smul a x hx hxc => exact (hxc.const_smul a).congr fun g => (map_smul _ a (⟨x,hS hx⟩ : F.sections)).symm
    intro g₀ ε hε
    have h := Metric.tendsto_nhds.mp ((hspan y.val hy).tendsto g₀) ε hε
    simpa only [dist_eq_norm] using h
  · intro g₀
    have hc := Real.continuous_exp.comp L.continuous_toFun
    refine ⟨L.weight g₀+1,by unfold ContinuousLength.weight; positivity,?_⟩
    filter_upwards [(hc.tendsto g₀).eventually_lt_const (lt_add_one _)] with g hg y
    exact (F.fieldActionMap_growth A hEmb g y).trans (mul_le_mul_of_nonneg_right hg.le (norm_nonneg _))

def fieldWeightedAction : WeightedAction (𝕜 := ℂ) L F.sections where
  action := F.fieldActionHom A hEmb
  continuous_orbit := F.continuous_fieldAction A hEmb hOrbit
  growth := F.fieldActionMap_growth A hEmb

end Bost.Lafforgue.BanachField

namespace Bost.Lafforgue

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [hZ : T2Space Z]
    {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}

structure BanachField.ActionData (F : BanachField Z) (L : ContinuousLength G) where
  fiber (z : Z) : WeightedAction (𝕜 := ℂ) L (F.Fiber z)
  core (g : G) (c : F.Core) : ∃ d : F.Core, ∀ z, (fiber z).action g (F.emb z c) = F.emb z d
  orbit (c : F.Core) (g₀ : G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 g₀, ∀ z, ‖(fiber z).action g (F.emb z c)-(fiber z).action g₀ (F.emb z c)‖ ≤ ε

abbrev BanachField.ActionData.onSections {F : BanachField Z} (A : F.ActionData L) :=
  F.fieldWeightedAction A.fiber A.core A.orbit

namespace FieldPair

variable (P : FieldPair Z)

structure ActionData (L : ContinuousLength G) where
  left : P.L.ActionData L
  right : P.R.ActionData L
  pairing (z : Z) (g : G) (y : P.L.Fiber z) (x : P.R.Fiber z) :
    P.pair z ((left.fiber z).action g y) ((right.fiber z).action g x) = P.pair z y x

variable (A : P.ActionData L)

local notation "α" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)

abbrev ActionData.fiberGroup (z : Z) : WeightedBanachPairAction L (P.fiberPair z) (α).toMonoidHom where
  leftAction := A.left.fiber z
  rightAction := A.right.fiber z
  left_compatible g b x := map_smul ((A.left.fiber z).action g) b x
  right_compatible g b x := map_smul ((A.right.fiber z).action g) b x
  pairing_compatible := A.pairing z

abbrev ActionData.sectionGroup : WeightedBanachPairAction L P.toBanachPair (sectionAction (J := Z) α).toMonoidHom where
  leftAction := A.left.onSections
  rightAction := A.right.onSections
  left_compatible g b y := Subtype.ext <| lp.ext <| funext fun z =>
    map_smul ((A.left.fiber z).action g) (b z) (y.val z)
  right_compatible g b x := Subtype.ext <| lp.ext <| funext fun z =>
    map_smul ((A.right.fiber z).action g) (b z) (x.val z)
  pairing_compatible g y x := ContinuousMap.ext fun z => A.pairing z g (y.val z) (x.val z)

abbrev ActionData.fiberCovariance (z : Z) := scalarSourceCovariance α (P.fiberPair z) (A.fiberGroup P z)

abbrev ActionData.sectionCovariance := scalarSourceCovariance (sectionAction (J := Z) α)
  P.toBanachPair (A.sectionGroup P)

structure Evaluates (T : P.toBanachPair.Operator) (U : ∀ z, (P.fiberPair z).Operator) : Prop where
  left (y : P.L.sections) (z : Z) : P.L.evalSec z (T.1 y) = (U z).1 (P.L.evalSec z y)
  right (x : P.R.sections) (z : Z) : P.R.evalSec z (T.2 x) = (U z).2 (P.R.evalSec z x)

namespace Evaluates

variable {P}
omit [T2Space Z]

protected theorem id : P.Evaluates (operatorId P.toBanachPair) (fun z => operatorId (P.fiberPair z)) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

protected theorem neg {T U} (h : P.Evaluates T U) : P.Evaluates (-T) (fun z => -U z) :=
  ⟨fun y z => (map_neg (P.L.evalSec z) (T.1 y)).trans (congrArg Neg.neg (h.left y z)),
   fun x z => (map_neg (P.R.evalSec z) (T.2 x)).trans (congrArg Neg.neg (h.right x z))⟩

protected theorem add {T S U V} (h : P.Evaluates T U) (k : P.Evaluates S V) :
    P.Evaluates (T+S) (fun z => U z+V z) :=
  ⟨fun y z => (map_add (P.L.evalSec z) (T.1 y) (S.1 y)).trans (congrArg₂ Add.add (h.left y z) (k.left y z)),
   fun x z => (map_add (P.R.evalSec z) (T.2 x) (S.2 x)).trans (congrArg₂ Add.add (h.right x z) (k.right x z))⟩

protected theorem sub {T S U V} (h : P.Evaluates T U) (k : P.Evaluates S V) :
    P.Evaluates (T-S) (fun z => U z-V z) :=
  ⟨fun y z => (map_sub (P.L.evalSec z) (T.1 y) (S.1 y)).trans (congrArg₂ Sub.sub (h.left y z) (k.left y z)),
   fun x z => (map_sub (P.R.evalSec z) (T.2 x) (S.2 x)).trans (congrArg₂ Sub.sub (h.right x z) (k.right x z))⟩

protected theorem comp {T S U V} (h : P.Evaluates T U) (k : P.Evaluates S V) :
    P.Evaluates (composeOperator T S) (fun z => composeOperator (U z) (V z)) := by
  constructor
  · intro y z
    exact (k.left (T.1 y) z).trans (congrArg (V z).1 (h.left y z))
  · intro x z
    exact (h.right (S.2 x) z).trans (congrArg (U z).2 (k.right x z))

include hZ in
protected theorem translate {T U} (h : P.Evaluates T U) (A : P.ActionData L) (g : G) :
    P.Evaluates ((A.sectionGroup P).translate g T) (fun z => (A.fiberGroup P z).translate g (U z)) := by
  constructor
  · intro y z
    exact congrArg ((A.left.fiber z).action g) (h.left (A.left.onSections.action g⁻¹ y) z)
  · intro x z
    exact congrArg ((A.right.fiber z).action g) (h.right (A.right.onSections.action g⁻¹ x) z)

protected theorem rankOne (x : P.R.sections) (y : P.L.sections) :
    P.Evaluates (P.toBanachPair.rankOne x y) (fun z => (P.fiberPair z).rankOne (x.val z) (y.val z)) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

protected theorem sum {ι : Type*} (s : Finset ι) {T : ι → P.toBanachPair.Operator}
    {U : ι → ∀ z, (P.fiberPair z).Operator} (h : ∀ i ∈ s, P.Evaluates (T i) (U i)) :
    P.Evaluates (∑ i ∈ s,T i) (fun z => ∑ i ∈ s,U i z) := by
  constructor
  · intro y z
    have he := map_sum (P.L.evalSec z) (fun i => ((T i).1 y : P.L.sections)) s
    have h₁ := congrArg (P.L.evalSec z) (sum_apply (f := fun i => (T i).1) (s := s) (x := y))
    rw [Prod.fst_sum,Prod.fst_sum]
    exact h₁.trans (he.trans ((Finset.sum_congr rfl fun i hi => (h i hi).left y z).trans
      (sum_apply (f := fun i => (U i z).1) (s := s) (x := P.L.evalSec z y)).symm))
  · intro x z
    have he := map_sum (P.R.evalSec z) (fun i => ((T i).2 x : P.R.sections)) s
    have h₁ := congrArg (P.R.evalSec z) (sum_apply (f := fun i => (T i).2) (s := s) (x := x))
    rw [Prod.snd_sum,Prod.snd_sum]
    exact h₁.trans (he.trans ((Finset.sum_congr rfl fun i hi => (h i hi).right x z).trans
      (sum_apply (f := fun i => (U i z).2) (s := s) (x := P.R.evalSec z x)).symm))

protected theorem eq {T S U V} (h : P.Evaluates T U) (k : P.Evaluates S V) (he : ∀ z, U z = V z) : T = S := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro y
    exact Subtype.ext (lp.ext (funext fun z => (h.left y z).trans
      ((congrArg (fun v : (P.fiberPair z).Operator => v.1 (P.L.evalSec z y)) (he z)).trans (k.left y z).symm)))
  · intro x
    exact Subtype.ext (lp.ext (funext fun z => (h.right x z).trans
      ((congrArg (fun v : (P.fiberPair z).Operator => v.2 (P.R.evalSec z x)) (he z)).trans (k.right x z).symm)))

theorem norm_le {T U} (h : P.Evaluates T U) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖U z‖ ≤ C) : ‖T‖ ≤ C := by
  rw [Prod.norm_def,max_le_iff]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro y
    apply P.L.norm_le_of_forall (by positivity)
    intro z
    exact (congrArg norm (h.left y z)).le.trans (((U z).1.le_opNorm _).trans
      (mul_le_mul ((_root_.norm_fst_le _).trans (hb z)) (P.L.norm_apply_le y.val z) (norm_nonneg _) hC))
  · apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro x
    apply P.R.norm_le_of_forall (by positivity)
    intro z
    exact (congrArg norm (h.right x z)).le.trans (((U z).2.le_opNorm _).trans
      (mul_le_mul ((_root_.norm_snd_le _).trans (hb z)) (P.R.norm_apply_le x.val z) (norm_nonneg _) hC))

theorem moduleOperator {T U} (h : P.Evaluates T U) (hM : ∀ z, (P.fiberPair z).IsModuleOperator (U z)) :
    P.toBanachPair.IsModuleOperator T where
  left_linear b y := Subtype.ext <| lp.ext <| funext fun z => by
    change P.L.evalSec z (T.1 (P.L.secMul b y)) = b z • P.L.evalSec z (T.1 y)
    exact (h.left (P.L.secMul b y) z).trans ((map_smul (U z).1 (b z) (P.L.evalSec z y)).trans
      (congrArg (b z • ·) (h.left y z).symm))
  right_linear b x := Subtype.ext <| lp.ext <| funext fun z => by
    change P.R.evalSec z (T.2 (P.R.secMul b x)) = b z • P.R.evalSec z (T.2 x)
    exact (h.right (P.R.secMul b x) z).trans ((map_smul (U z).2 (b z) (P.R.evalSec z x)).trans
      (congrArg (b z • ·) (h.right x z).symm))
  pairing y x := ContinuousMap.ext fun z => by
    exact (congrArg (fun u => P.pair z u (P.R.evalSec z x)) (h.left y z)).trans
      (((hM z).pairing (P.L.evalSec z y) (P.R.evalSec z x)).trans
        (congrArg (P.pair z (P.L.evalSec z y)) (h.right x z).symm))

end Evaluates

end FieldPair

end Bost.Lafforgue
