module

public import Bost.KK.Orbit.Induction
public import Bost.KK.Orbit.TwistedModule
public import Bost.KK.Associativity.Amplification

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open ContinuousLinearMap CategoryTheory

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] ProductWith

section SingletonDense

variable {𝕜 : Type} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

open ZeroAtInftyContinuousMap Filter Topology

theorem singleton_dense : Dense (Submodule.span 𝕜
    (Set.range fun p : I × V => HilbertModule.singletonSection p.1 p.2) : Set C₀(I,V)) := by
  let S := Submodule.span 𝕜 (Set.range fun p : I × V => HilbertModule.singletonSection p.1 p.2)
  intro a
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨D,hD⟩ := exists_cutInducedRows_close a (half_pos hε)
  refine ⟨cutInducedRows D a,?_,?_⟩
  · have he : cutInducedRows D a = ∑ i ∈ D, HilbertModule.singletonSection i (a i) := by
      apply ZeroAtInftyContinuousMap.ext
      intro i
      let e : C₀(I,V) →+ V := {toFun := fun a => a i, map_zero' := rfl,map_add' := fun _ _ => rfl}
      change cutInducedRows D a i = e (∑ j ∈ D, HilbertModule.singletonSection j (a j))
      rw [map_sum]
      simp only [show ∀ j, e (HilbertModule.singletonSection j (a j)) = if i=j then a j else 0 from fun _ => rfl, Finset.sum_ite_eq, cutInducedRows_apply]
    rw [he]
    exact S.sum_mem fun i _ => Submodule.subset_span ⟨(i,a i),rfl⟩
  · rw [dist_eq_norm]
    exact lt_of_le_of_lt hD (by linarith)

end SingletonDense

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) {X : Obj.{u} 𝕜 U} {Y : Obj.{u} 𝕜 G}
  (c : X.Cycle (Y.res U.toSubgroup)) (e : (indObj U X).Cycle Y)

local instance orbitFiberCoeff : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

local notation "A" => Y.alg.carrier
local notation "M₀" => c.E.hilbert
local notation "J" => fun _ : Cosets U => Analytic.EquivariantHilbertModule.hilbert (selfEquivariantModule Y.alg.action)
local notation "C" => Coproduct.moduleSum J
local notation "IC" => indCycle U c
local notation "CC" => counitPullback U Y
local notation "N" => e.E.hilbert

variable {T : (indCycle U c).E.hilbert.V →L[𝕜] (counitPullback U Y).E.hilbert.V →L[𝕜] e.E.hilbert.V}
  (hT : ProductWith (indCycle U c).toKasparovCycle (counitPullback U Y).toKasparovCycle e.toKasparovCycle T)

abbrev fiberModules (i : Cosets U) : HilbertModule.{0,u,u} 𝕜 A :=
  twistedModule Y (M₀) (representatives U i)

local notation "E" => fiberModules U c
local notation "H" => Coproduct.moduleSum E
local notation "I" => Cosets U × (Analytic.HilbertModule.V M₀ × A)

def fiberGen (T : (IC).E.hilbert.V →L[𝕜] (CC).E.hilbert.V →L[𝕜] (N).V) (i : I) : (N).V :=
  T (HilbertModule.singletonSection i.1 i.2.1) (Coproduct.inj J i.1 i.2.2)

def sumGen (i : I) : (H).V :=
  Coproduct.inj E i.1 ((E i.1).right i.2.2 i.2.1)

omit [T2Space G] in
theorem counitPullback_rep_inj (a : (indObj U (Y.res U.toSubgroup)).alg.carrier)
    (i : Cosets U) (b : A) :
    (CC).representation a (Coproduct.inj J i b) =
      Coproduct.inj J i (Y.alg.action (representatives U i) (a i) * b) := by
  change rep (Cosets U) Y ((twistHom U Y).toHom a) (Coproduct.inj J i b) = _
  rw [rep_inj,twistHom_apply]

include hT in
omit [T2Space G] in
theorem fiberGen_inner (i j : I) :
    (H).inner (sumGen U c i) (sumGen U c j) = (N).inner (fiberGen U c e T i) (fiberGen U c e T j) := by
  rcases i with ⟨i,x,b⟩
  rcases j with ⟨j,y,d⟩
  change (H).inner (Coproduct.inj E i ((E i).right b x)) (Coproduct.inj E j ((E j).right d y)) =
    (N).inner (T (HilbertModule.singletonSection i x) (Coproduct.inj J i b))
      (T (HilbertModule.singletonSection j y) (Coproduct.inj J j d))
  rw [hT.1, counitPullback_rep_inj]
  change _ = (C).inner (Coproduct.inj J i b) (Coproduct.inj J j _)
  by_cases he : i=j
  · subst j
    rw [Coproduct.inj_inner,Coproduct.inj_inner, (E i).inner_right_left,(E i).inner_right]
    change star b * (Y.alg.action (representatives U i) ((M₀).inner x y) * d) =
      star b * (Y.alg.action (representatives U i) (((IC).E.hilbert.inner
        (HilbertModule.singletonSection i x) (HilbertModule.singletonSection i y)) i) * d)
    have hi : ((IC).E.hilbert.inner (HilbertModule.singletonSection i x) (HilbertModule.singletonSection i y)) i =
        (M₀).inner x y := by
      change (M₀).inner ((HilbertModule.singletonSection i x) i) ((HilbertModule.singletonSection i y) i) = _
      simp [HilbertModule.singletonSection]
    rw [hi]
  · rw [Coproduct.inj_inner_ne E he,Coproduct.inj_inner_ne J he]

include hT in
omit [T2Space G] in
theorem fiberGen_off_diag (i j : Cosets U) (h : i ≠ j) (x : (M₀).V) (b : A) :
    T (HilbertModule.singletonSection i x) (Coproduct.inj J j b) = 0 := by
  let z := T (HilbertModule.singletonSection i x) (Coproduct.inj J j b)
  have hz : (N).inner z z = 0 := by
    dsimp only [z]
    rw [hT.1,counitPullback_rep_inj]
    change (C).inner (Coproduct.inj J j b) (Coproduct.inj J j _) = 0
    rw [Coproduct.inj_inner]
    have hi : ((IC).E.hilbert.inner (HilbertModule.singletonSection i x) (HilbertModule.singletonSection i x)) j = 0 := by
      change (M₀).inner ((HilbertModule.singletonSection i x) j) ((HilbertModule.singletonSection i x) j) = _
      simp [HilbertModule.singletonSection,h.symm]
    rw [hi,map_zero,zero_mul]
    exact (selfEquivariantModule Y.alg.action).hilbert.inner_zero_right b
  have hn : ‖z‖^2 = 0 := by rw [← (N).inner_norm,hz,norm_zero]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])

include hT in
omit [T2Space G] in
theorem fiberGen_dense : Dense (Submodule.span 𝕜 (Set.range (fiberGen U c e T)) : Set (N).V) := by
  let f : Cosets U × (M₀).V → (IC).E.hilbert.V := fun p => HilbertModule.singletonSection p.1 p.2
  let g : Cosets U × A → (C).V := fun p => Coproduct.inj J p.1 p.2
  have hf : Dense (Submodule.span 𝕜 (Set.range f) : Set (IC).E.hilbert.V) := singleton_dense
  have hg : Dense (Submodule.span 𝕜 (Set.range g) : Set (C).V) := by
    let S := Submodule.span 𝕜 (Set.range g)
    change ∀ x : (C).V, x ∈ closure (S : Set (C).V)
    apply Coproduct.induction J (Q := fun x => x ∈ S.topologicalClosure)
      (Submodule.isClosed_topologicalClosure _) (Submodule.zero_mem _)
      (fun _ _ hx hy => Submodule.add_mem _ hx hy)
    intro i b
    exact S.le_topologicalClosure (Submodule.subset_span ⟨(i,b),rfl⟩)
  have h := dense_bilinear_generators T f g hf hg hT.2.1
  apply h.mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨⟨i,x⟩,j,b⟩,rfl⟩
  change T (HilbertModule.singletonSection i x) (Coproduct.inj J j b) ∈ _
  by_cases he : i=j
  · subst j
    exact Submodule.subset_span ⟨(i,x,b),rfl⟩
  · rw [fiberGen_off_diag U c e hT i j he x b]
    exact Submodule.zero_mem _

omit [LocallyCompactSpace G] [T2Space G] in
theorem sumGen_dense : Dense (Submodule.span 𝕜 (Set.range (sumGen U c)) : Set (H).V) := by
  let S := Submodule.span 𝕜 (Set.range (sumGen U c))
  change ∀ x : (H).V, x ∈ closure (S : Set (H).V)
  apply Coproduct.induction E (Q := fun x => x ∈ S.topologicalClosure)
    (Submodule.isClosed_topologicalClosure _) (Submodule.zero_mem _)
    (fun _ _ hx hy => Submodule.add_mem _ hx hy)
  intro i x
  have hh : Submodule.span 𝕜 (Set.range fun p : (M₀).V × A => (E i).right p.2 p.1) ≤
      S.topologicalClosure.comap (Coproduct.inj E i).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,b⟩,rfl⟩
    exact S.le_topologicalClosure (Submodule.subset_span ⟨(i,x,b),rfl⟩)
  exact closure_minimal hh ((Submodule.isClosed_topologicalClosure _).preimage (Coproduct.inj E i).continuous)
    (twisted_right_dense (Y := Y) (M := M₀) (representatives U i) x)

def fiberEquiv : (N).V ≃ₗᵢ[𝕜] (H).V :=
  spanEquiv (N) (H) (fiberGen U c e T) (sumGen U c) (fiberGen_dense U c e hT) (sumGen_dense U c)
    (fiberGen_inner U c e hT)

omit [T2Space G] in
theorem fiberEquiv_gen (i : I) : fiberEquiv U c e hT (fiberGen U c e T i) = sumGen U c i :=
  spanEquiv_apply _ _ _ _ _ _ _ i

omit [T2Space G] in
theorem fiberEquiv_inner (x y : (N).V) :
    (H).inner (fiberEquiv U c e hT x) (fiberEquiv U c e hT y) = (N).inner x y :=
  spanEquiv_inner _ _ _ _ _ _ _ x y

def fiberProjection (i : Cosets U) : (N).V →L[𝕜] (M₀).V :=
  (Coproduct.proj E i).comp (fiberEquiv U c e hT).toLinearIsometry.toContinuousLinearMap

def fiberInclusion (i : Cosets U) : (M₀).V →L[𝕜] (N).V :=
  (fiberEquiv U c e hT).symm.toLinearIsometry.toContinuousLinearMap.comp (Coproduct.inj E i)

omit [T2Space G] in
theorem fiberProjection_gen (i j : Cosets U) (x : (M₀).V) (b : A) :
    fiberProjection U c e hT i (fiberGen U c e T (j,x,b)) =
      if i=j then (E j).right b x else 0 := by
  change Coproduct.proj E i (fiberEquiv U c e hT (fiberGen U c e T (j,x,b))) = _
  rw [fiberEquiv_gen]
  by_cases h : i=j
  · subst j; rw [ite_eq_left rfl]; exact Coproduct.proj_inj E i _
  · rw [ite_eq_right h]; exact Coproduct.proj_inj_ne E h _

omit [T2Space G] in
theorem fiberProjection_adjoint (i : Cosets U) (x : (N).V) (y : (M₀).V) :
    (E i).inner (fiberProjection U c e hT i x) y = (N).inner x (fiberInclusion U c e hT i y) := by
  rw [← fiberEquiv_inner U c e hT]
  change (E i).inner (Coproduct.proj E i (fiberEquiv U c e hT x)) y =
    (H).inner (fiberEquiv U c e hT x) (fiberEquiv U c e hT ((fiberEquiv U c e hT).symm (Coproduct.inj E i y)))
  rw [LinearIsometryEquiv.apply_symm_apply]
  rw [← (E i).inner_star, ← (H).inner_star, Coproduct.inner_inj]


end Bost.KK.Orbit
