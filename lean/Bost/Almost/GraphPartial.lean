module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Bost.Almost.GraphClosed
public import Bost.Almost.DeRhamField

@[expose] public section

noncomputable section
open Set Topology LinearMap
open scoped ENNReal

namespace Bost.Lafforgue

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (D : Submodule ℂ (X × X))

abbrev graphFirst : D →ₗ[ℂ] X := (LinearMap.fst ℂ X X).comp D.subtype

theorem graphFirst_injective (h : ∀ y, (0,y) ∈ D → y = 0) : Function.Injective (graphFirst D) := by
  intro a b hab
  have he : a.val.1 = b.val.1 := hab
  have hx : (0,a.val.2-b.val.2) ∈ D := by
    have h' := (a-b).property
    change (a.val.1-b.val.1,a.val.2-b.val.2) ∈ D at h'
    rwa [he,sub_self] at h'
  exact Subtype.ext (Prod.ext he (sub_eq_zero.mp (h _ hx)))

def graphPartial (h : ∀ y, (0,y) ∈ D → y = 0) : X →ₗ.[ℂ] X where
  domain := LinearMap.range (graphFirst D)
  toFun := ((LinearMap.snd ℂ X X).comp D.subtype).comp (LinearEquiv.ofInjective (graphFirst D) (graphFirst_injective D h)).symm.toLinearMap

theorem graphPartial_mem (h : ∀ y, (0,y) ∈ D → y = 0) {x y : X} : (x,y) ∈ (graphPartial D h).graph ↔ (x,y) ∈ D := by
  let R := LinearEquiv.ofInjective (graphFirst D) (graphFirst_injective D h)
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z,hz,hz'⟩
    have h₁ : (R.symm z).val.1 = z.val := congrArg Subtype.val (R.apply_symm_apply z)
    have h₂ : (R.symm z).val.2 = y := hz'
    exact (Prod.ext (h₁.trans hz) h₂) ▸ (R.symm z).property
  · intro hz
    refine ⟨R ⟨(x,y),hz⟩,rfl,?_⟩
    change (R.symm (R ⟨(x,y),hz⟩)).val.2 = y
    rw [R.symm_apply_apply]

theorem graphPartial_graph (h : ∀ y, (0,y) ∈ D → y = 0) : (graphPartial D h).graph = D := by
  ext ⟨x,y⟩
  exact graphPartial_mem D h

theorem graphPartial_square (h : ∀ y, (0,y) ∈ D → y = 0) (hs : ∀ x ∈ D, (x.2,0) ∈ D)
    (x : (graphPartial D h).domain) : ∃ k : (graphPartial D h x : X) ∈ (graphPartial D h).domain,
      graphPartial D h ⟨graphPartial D h x,k⟩ = 0 := by
  have h1 := (graphPartial_mem D h).mp ((graphPartial D h).mem_graph x)
  have h2 := (graphPartial_mem D h).mpr (hs _ h1)
  obtain ⟨y,hy,he⟩ := (LinearPMap.mem_graph_iff _).mp h2
  have hz : y.val = graphPartial D h x := hy
  let k : graphPartial D h x ∈ (graphPartial D h).domain := hz ▸ y.property
  have hye : (⟨graphPartial D h x,k⟩ : (graphPartial D h).domain) = y := Subtype.ext hz.symm
  exact ⟨k,(congrArg (graphPartial D h).toFun hye).trans he⟩

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)

include hz in
theorem Edom_vertical_zero (y : C.wLp s p) (hy : (0,y) ∈ C.Edom s p) : y = 0 := by
  have h : (((0,0),(0,y)) : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) ∈ C.Ehat s p :=
    (C.mem_Ehat_iff hz _).mpr ⟨rfl,by simpa only [zero_smul,sub_zero] using hy⟩
  exact congrArg Prod.snd (C.Ehat_vertical_zero hz (0,y) h)

def deRhamPartial : C.wLp s p →ₗ.[ℂ] C.wLp s p :=
  graphPartial (C.Edom s p) (C.Edom_vertical_zero hz)

include hz in
theorem deRhamPartial_closed : (C.deRhamPartial hz).IsClosed := by
  change IsClosed ((graphPartial (C.Edom s p) (C.Edom_vertical_zero hz)).graph : Set (C.wLp s p × C.wLp s p))
  rw [graphPartial_graph]
  exact (C.testGraph s p).isClosed_topologicalClosure

include hz in
theorem deRhamPartial_dense : Dense ((C.deRhamPartial hz).domain : Set (C.wLp s p)) := by
  apply (C.dense_test (s := s) hz.2.1).mono
  rintro f ⟨ω,hω,hf⟩
  let u := C.testFormGraphEmb (s := s) (p := p) ⟨ω,hω⟩
  show f ∈ LinearMap.range (graphFirst (C.Edom s p))
  exact ⟨u,Subtype.ext hf.symm⟩

include hz in
theorem deRhamPartial_square (x : (C.deRhamPartial hz).domain) :
    ∃ k : C.deRhamPartial hz x ∈ (C.deRhamPartial hz).domain, C.deRhamPartial hz ⟨C.deRhamPartial hz x,k⟩ = 0 :=
  graphPartial_square (C.Edom s p) (C.Edom_vertical_zero hz) (fun _ h => C.mem_Edom_d h) x

end Chart
end Bost.Lafforgue
