module

public import Bost.Almost.GraphPartial
public import Bost.Almost.ThetaForm

@[expose] public section

noncomputable section
open Set Topology LinearPMap MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ}

local instance twistedGraphExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol

abbrev wLpToLp (t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : C.wLp t p ≃ₗᵢ[ℂ] Lp (Lam V) p C.vol :=
  ⟨C.wEquiv t p, fun _ => rfl⟩

def thetaLpEquiv (a : ℝ) : C.wLp a 2 ≃L[ℂ] C.wLp 0 2 := by
  let f := C.thetaFormOp (t := a) (s := 0) (p := 2) a (sub_self a).symm
  let g := C.thetaFormOp (t := 0) (s := a) (p := 2) (-a) (by ring)
  have h₁ : Function.LeftInverse g f := fun x =>
    C.thetaFormOp_inverse (t := a) (s := 0) (p := 2) a (sub_self a).symm x
  have h₂ : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    change (C.thetaFormOp (t := a) (s := 0) (p := 2) a _ (g x) : C.Amb) = x.val
    rw [C.thetaFormOp_amb]
    have hg : (g x : C.Amb) = C.thetaAmb (-a) x := rfl
    rw [hg]
    simpa only [neg_neg] using C.thetaAmb_neg (-a) x
  exact ContinuousLinearEquiv.equivOfInverse f g h₁ h₂

def twistLpEquiv (a : ℝ) : C.wLp a 2 ≃L[ℂ] L2 :=
  (C.thetaLpEquiv a).trans (C.wLpToLp 0 2).toContinuousLinearEquiv

def graphTransport {X Y : Type} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] (D : Submodule ℂ (X × X)) (f : Y →ₗ[ℂ] X) :
    Submodule ℂ (Y × Y) := D.comap (f.prodMap f)

theorem graphTransport_mem {X Y : Type} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] (D : Submodule ℂ (X × X)) (f : Y →ₗ[ℂ] X)
    (x y : Y) : (x,y) ∈ graphTransport D f ↔ (f x,f y) ∈ D := Iff.rfl

theorem graphTransport_isClosed {X Y : Type} [AddCommMonoid X] [Module ℂ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℂ Y] [TopologicalSpace Y] {D : Submodule ℂ (X × X)} (f : Y →ₗ[ℂ] X)
    (hf : Continuous f)
    (hD : IsClosed (D : Set (X × X))) : IsClosed (graphTransport D f : Set (Y × Y)) :=
  hD.preimage ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))

def twistedEdom (a : ℝ) : Submodule ℂ (L2 × L2) :=
  graphTransport (C.Edom a 2) (C.twistLpEquiv a).symm.toLinearEquiv.toLinearMap

theorem twistedEdom_mem (a : ℝ) (x y : L2) : (x,y) ∈ C.twistedEdom a ↔
    ((C.twistLpEquiv a).symm x,(C.twistLpEquiv a).symm y) ∈ C.Edom a 2 :=
  graphTransport_mem (C.Edom a 2) (C.twistLpEquiv a).symm.toLinearEquiv.toLinearMap x y

theorem twistedEdom_closed (a : ℝ) : IsClosed (C.twistedEdom a : Set (L2 × L2)) :=
  graphTransport_isClosed (C.twistLpEquiv a).symm.toLinearEquiv.toLinearMap (C.twistLpEquiv a).symm.continuous
    ((C.testGraph a 2).isClosed_topologicalClosure)

variable (hs : C.region s 2)

include hs in
theorem twistedEdom_vertical_zero (y : L2) (h : (0,y) ∈ C.twistedEdom s) : y = 0 := by
  have h' := (C.twistedEdom_mem s 0 y).mp h
  rw [_root_.map_zero] at h'
  exact (C.twistLpEquiv s).symm.injective ((C.Edom_vertical_zero hs _ h').trans ((C.twistLpEquiv s).symm.map_zero).symm)

def twistedExteriorDerivative : L2 →ₗ.[ℂ] L2 := graphPartial (C.twistedEdom s) (C.twistedEdom_vertical_zero hs)

include hs in
theorem twistedExteriorDerivative_closed : (C.twistedExteriorDerivative hs).IsClosed := by
  show IsClosed ((graphPartial (C.twistedEdom s) (C.twistedEdom_vertical_zero hs)).graph : Set (L2 × L2))
  rw [graphPartial_graph]
  exact C.twistedEdom_closed s

include hs in
theorem twistedExteriorDerivative_dense : Dense ((C.twistedExteriorDerivative hs).domain : Set L2) := by
  let e := C.twistLpEquiv s
  have h := e.surjective.denseRange.dense_image e.continuous (C.deRhamPartial_dense hs)
  apply h.mono
  rintro _ ⟨u,hu,rfl⟩
  have hu' : u ∈ (C.deRhamPartial hs).domain := hu
  let y := C.deRhamPartial hs ⟨u,hu'⟩
  have he : (u,y) ∈ C.Edom s 2 := (graphPartial_mem (C.Edom s 2) (C.Edom_vertical_zero hs)).mp
    ((C.deRhamPartial hs).mem_graph ⟨u,hu'⟩)
  have hv : (e u,e y) ∈ C.twistedEdom s := by
    apply (C.twistedEdom_mem s _ _).mpr
    change (e.symm (e u),e.symm (e y)) ∈ C.Edom s 2
    simpa only [e.symm_apply_apply] using he
  exact LinearPMap.mem_domain_of_mem_graph (show (e u,e y) ∈ (C.twistedExteriorDerivative hs).graph from (graphPartial_mem _ _).mpr hv)

include hs in
theorem twistedExteriorDerivative_square (x : (C.twistedExteriorDerivative hs).domain) :
    ∃ k : C.twistedExteriorDerivative hs x ∈ (C.twistedExteriorDerivative hs).domain,
      C.twistedExteriorDerivative hs ⟨C.twistedExteriorDerivative hs x,k⟩ = 0 := by
  apply graphPartial_square
  rintro ⟨u,v⟩ h
  apply (C.twistedEdom_mem s v 0).mpr
  rw [_root_.map_zero]
  exact C.mem_Edom_d ((C.twistedEdom_mem s u v).mp h)

end Bost.Lafforgue.Chart
