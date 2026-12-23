module

public import Bost.Amenable.ProperCutoff
public import Bost.Analytic.C0OpenClosed
public import Bost.Analytic.CutoffProjection
public import Bost.Criterion.Haar.StageObject
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped Classical ZeroAtInfty Pointwise

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Analytic Statement KK LocallyCompact Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
    (P : ProperSupportedObject.{u,v} G) (R : SubMulAction G P.space)

def localSupport : NonUnitalStarSubalgebra ℂ P.obj.alg.carrier where
  carrier := {a | ∃ f : C₀(P.space,ℂ), (∀ x ∉ R, f x = 0) ∧ P.centerHom f * a = a}
  zero_mem' := ⟨0, fun _ _ => rfl, mul_zero _⟩
  add_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    refine ⟨f + g - f*g, fun x hx => by simp [hf x hx,hg x hx], ?_⟩
    have h : P.centerHom f * P.centerHom g * a = P.centerHom g * a := by
      rw [(P.central f (P.centerHom g)).eq,mul_assoc,ha]
    rw [map_sub,map_add,map_mul,mul_add,sub_mul,sub_mul,add_mul,add_mul,h,
      mul_assoc,hb,ha,add_sub_cancel_right,add_sub_cancel_left]

  mul_mem' := by
    rintro a b ⟨f,hf,ha⟩ _
    exact ⟨f,hf,by rw [← mul_assoc,ha]⟩
  smul_mem' := by
    rintro c a ⟨f,hf,ha⟩
    exact ⟨f,hf,by rw [mul_smul_comm,ha]⟩
  star_mem' := by
    rintro a ⟨f,hf,ha⟩
    exact ⟨star f, fun x hx => by simp [hf x hx], by
      rw [(P.central (star f) (star a)).eq, map_star, ← star_mul,ha]⟩

abbrev supportIdeal : NonUnitalStarSubalgebra ℂ P.obj.alg.carrier :=
  (P.localSupport R).topologicalClosure

theorem localSupport_le : P.localSupport R ≤ P.supportIdeal R :=
  fun _ hx => subset_closure hx

theorem supportIdeal_mono {U V : SubMulAction G P.space} (h : U ≤ V) :
    P.supportIdeal U ≤ P.supportIdeal V := by
  refine closure_mono (s := (P.localSupport U : Set P.obj.alg.carrier))
    (t := (P.localSupport V : Set P.obj.alg.carrier)) ?_
  rintro a ⟨f,hf,ha⟩
  exact ⟨f,fun x hx => hf x fun hx' => hx (h hx'),ha⟩

theorem continuous_subaction : ContinuousSMul G R := by
  refine ⟨?_⟩
  exact (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem proper_subaction : ProperSMul G R := by
  apply properSMul_iff_continuousSMul_ultrafilter_tendsto.mpr
  refine ⟨P.continuous_subaction R,?_⟩
  intro U x y h
  let i : G × R → G × P.space := fun p => (p.1,p.2.val)
  let j : R × R → P.space × P.space := fun p => (p.1.val,p.2.val)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have ht : Tendsto (fun gx : G × P.space => (gx.1 • gx.2,gx.2))
      (U.map i) (𝓝 (x.val,y.val)) := by
    rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff]
    exact (hj.tendsto (x,y)).comp h
  obtain ⟨g,hg,hU⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp P.properAction).2
    (U.map i) x.val y.val ht
  refine ⟨g,Subtype.ext hg,?_⟩
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff] at hU
  exact hU

theorem localSupport_invariant (g : G) :
    MapsTo (P.obj.alg.action g) (P.localSupport R) (P.localSupport R) := by
  rintro a ⟨f,hf,ha⟩
  let f' : C₀(P.space,ℂ) := zeroAtInftyAction (𝕜 := ℂ) g f
  refine ⟨f',fun x hx => hf (g⁻¹ • x) fun h => hx (by simpa using R.smul_mem' g h),?_⟩
  rw [← P.equivariant g f f' (fun x => rfl), ← map_mul, ha]

local instance : Fact (IsCStar ℂ P.obj.alg.carrier) := ⟨P.obj.admissible.2.1⟩



theorem centerHom_mem (hR : IsOpen (R : Set P.space)) (f : C₀(P.space,ℂ))
    (hf : ∀ x ∉ R, f x = 0) : P.centerHom f ∈ P.supportIdeal R := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let K := {x | ε / 4 ≤ ‖f x‖}
  have hK : IsCompact K := isCompact_c0_superlevel f (by positivity)
  have hKR : K ⊆ R := by
    intro x hx
    by_contra hn
    have he : ε / 4 ≤ ‖f x‖ := hx
    rw [hf x hn, norm_zero] at he
    linarith
  obtain ⟨g,hg,hcg,htg,hn⟩ := P.cutoff R hK hR hKR
  obtain ⟨p,hp,_,htp,_⟩ := P.cutoff R hcg hR htg
  refine ⟨P.centerHom (g*f), ?_, ?_⟩
  · refine ⟨p,fun x hx => by
      by_contra h
      exact hx (htp (subset_closure h)),?_⟩
    rw [← map_mul]
    apply congrArg P.centerHom
    apply ZeroAtInftyContinuousMap.ext
    intro x
    by_cases h : g x = 0
    · simp [h]
    · simp [hp x (subset_closure h)]
  · rw [dist_eq_norm, ← map_sub]
    refine lt_of_le_of_lt (NonUnitalStarAlgHom.norm_apply_le P.centerHom _) ?_
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖f x - g x * f x‖ ≤ ε / 2
    by_cases hx : x ∈ K
    · rw [hg x hx,one_mul,sub_self,norm_zero]
      positivity
    · have hx' := lt_of_not_ge (show ¬ ε / 4 ≤ ‖f x‖ from hx)
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_right (hn x) (norm_nonneg (f x))
      linarith

variable [SecondCountableTopology G]

def supportStage : SeparableCoefficientStage P.obj.alg.action where
  algebra := P.supportIdeal R
  closed := isClosed_closure
  separable := IsSeparable.of_separableSpace _
  invariant g := (P.localSupport_invariant R g).closure (P.obj.alg.action.continuous g)

def supportObject : Obj.{u} ℂ G :=
  Stages.obj (A := P.obj.alg) (P.supportStage R)

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
