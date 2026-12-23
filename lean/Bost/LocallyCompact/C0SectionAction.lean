module

public import Bost.LocallyCompact.C0Action
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open Filter Topology
open scoped ZeroAtInfty

namespace Bost.LocallyCompact

section CoefficientHom

variable {X A B : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

def sectionHom (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) : C₀(X,A) →⋆ₙₐ[ℂ] C₀(X,B) where
  toFun u :=
    ⟨⟨fun x => f (u x), hf.comp u.continuous⟩,
      (show Tendsto f (𝓝 0) (𝓝 0) by simpa only [map_zero] using hf.tendsto (0 : A)).comp u.zero_at_infty'⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero f
  map_add' u v := ZeroAtInftyContinuousMap.ext fun x => map_add f (u x) (v x)
  map_mul' u v := ZeroAtInftyContinuousMap.ext fun x => map_mul f (u x) (v x)
  map_smul' r u := ZeroAtInftyContinuousMap.ext fun x => map_smul f r (u x)
  map_star' u := ZeroAtInftyContinuousMap.ext fun x => map_star f (u x)

end CoefficientHom

theorem continuous_of_jointlyContinuous_uniform_tail {T X B : Type*}
    [TopologicalSpace T] [TopologicalSpace X] [NormedAddCommGroup B]
    (f : T → C₀(X,B)) (hf : Continuous fun p : T × X => f p.1 p.2)
    (hTail : ∀ t ε, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ s in 𝓝 t, ∀ x ∉ K, ‖f s x-f t x‖ ≤ ε) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK,ht⟩ := hTail t (ε/2) (half_pos hε)
  have hc : Continuous fun p : T × X => ‖f p.1 p.2-f t p.2‖ :=
    (hf.sub ((f t).continuous.comp continuous_snd)).norm
  have hh : ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ‖f s x-f t x‖ < ε/2 := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have he := hc.tendsto (t,x)
    simp only [sub_self,norm_zero] at he
    exact he.eventually_lt_const (half_pos hε)
  filter_upwards [ht,hh] with s hs hs'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x => ?_) (half_lt_self hε)
  by_cases h : x ∈ K
  · exact (hs' x h).le
  · exact hs x h

variable {G X B : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NonUnitalCStarAlgebra B]

structure SectionTransport (G X B : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [NonUnitalCStarAlgebra B] where
  transport : G → X → B →⋆ₙₐ[ℂ] B
  transport_one (x : X) (b : B) : transport 1 x b = b
  transport_mul (g h : G) (x : X) (b : B) :
    transport (g*h) x b = transport g x (transport h (g⁻¹ • x) b)
  transport_norm (g : G) (x : X) (b : B) : ‖transport g x b‖ = ‖b‖
  continuous_transport : Continuous fun p : (G × X) × B => transport p.1.1 p.1.2 p.2

namespace SectionTransport

variable (T : SectionTransport G X B)

def onSection (g : G) (f : C₀(X, B)) : C₀(X, B) :=
  let h := f.comp (Homeomorph.smul (α := X) g⁻¹).toCocompactMap
  ⟨⟨fun x => T.transport g x (h x), T.continuous_transport.comp
    ((continuous_const.prodMk continuous_id).prodMk h.continuous)⟩, by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp h.zero_at_infty') ε hε] with x hx
    rwa [dist_zero_right,T.transport_norm,← dist_zero_right]⟩

@[simp] theorem onSection_apply (g : G) (f : C₀(X, B)) (x : X) :
    T.onSection g f x = T.transport g x (f (g⁻¹ • x)) := rfl

theorem onSection_one (f : C₀(X, B)) : T.onSection 1 f = f := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [T.onSection_apply,inv_one,one_smul,T.transport_one]

theorem onSection_mul (g h : G) (f : C₀(X, B)) :
    T.onSection (g*h) f = T.onSection g (T.onSection h f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  simp only [T.onSection_apply, mul_inv_rev, mul_smul, T.transport_mul]

theorem onSection_norm_le (g : G) (f : C₀(X, B)) : ‖T.onSection g f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
    (T.transport_norm g x (f (g⁻¹ • x))).trans_le (f.toBCF.norm_coe_le_norm _)

def sectionEquiv (g : G) : C₀(X, B) ≃+* C₀(X, B) where
  toFun := T.onSection g
  invFun := T.onSection g⁻¹
  left_inv f := by rw [← T.onSection_mul, inv_mul_cancel, T.onSection_one]
  right_inv f := by rw [← T.onSection_mul, mul_inv_cancel, T.onSection_one]
  map_add' f h := ZeroAtInftyContinuousMap.ext fun x => map_add (T.transport g x) _ _
  map_mul' f h := ZeroAtInftyContinuousMap.ext fun x => map_mul (T.transport g x) _ _

def action : IsometricAction ℂ G C₀(X, B) where
  toMonoidHom :=
    { toFun := T.sectionEquiv
      map_one' := RingEquiv.ext fun f => T.onSection_one f
      map_mul' g h := RingEquiv.ext fun f => T.onSection_mul g h f }
  smul_toMonoidHom g r f := ZeroAtInftyContinuousMap.ext fun x => map_smul (T.transport g x) r _
  norm_toMonoidHom g f := by
    apply le_antisymm (T.onSection_norm_le g f)
    have h := T.onSection_norm_le g⁻¹ (T.onSection g f)
    exact (congrArg norm ((T.sectionEquiv g).left_inv f)).symm.le.trans h

@[simp] theorem action_apply (g : G) (f : C₀(X, B)) (x : X) :
    T.action g f x = T.transport g x (f (g⁻¹ • x)) := rfl

instance preservesStar : T.action.PreservesStar where
  map_star g f := ZeroAtInftyContinuousMap.ext fun x => map_star (T.transport g x) (f (g⁻¹ • x))

instance stronglyContinuous [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space X] : T.action.StronglyContinuous where
  continuous_orbit f :=
    continuous_of_jointlyContinuous_translationNorm (fun g => T.onSection g f) f
      (T.continuous_transport.comp (continuous_id.prodMk
        (f.continuous.comp (continuous_fst.inv.smul continuous_snd))))
      (fun g x => T.transport_norm g x (f (g⁻¹ • x)))

end SectionTransport

end Bost.LocallyCompact
