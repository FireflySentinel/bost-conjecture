import Bost.DL.Natural
import Bost.DL.Product

/-! # Functoriality of the individual fixed-point factors -/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


variable [ContinuousConstSMul G X]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  (f : X → Y) (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)

def pushOrbit (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x) :
    C(OrbitProduct 𝕜 G X ι, OrbitProduct 𝕜 G Y ι) :=
  ⟨_,orbitComparison.symm.continuous.comp
    ((continuous_push f hf he).comp orbitComparison.continuous)⟩

theorem pushOrbit_mk (D : Diagram G ι) (w : Diagram.Weights X D) (p : Diagram.Factors 𝕜 D) :
    pushOrbit f hf he (Quot.mk _ ⟨D,w,p⟩) =
      Quot.mk _ ⟨D,(fun a => ⟨f (w a).1,fun g hg =>
        (he g (w a).1).symm.trans (congrArg f ((w a).2 g hg))⟩),p⟩ := by
  apply orbitComparison.injective
  change orbitComparison (orbitComparison.symm _) = _
  rw [Homeomorph.apply_symm_apply]
  apply Quot.sound
  refine ⟨Set.Subset.rfl,?_,rfl⟩
  funext i
  exact he (D.arrow _ ⟨i,rfl⟩) (w (D.orb i)).1

def pair (x : OrbitProduct 𝕜 G X ι) := (eval (orbitComparison x)).1.2

variable {V : Type} [TopologicalSpace V]

structure OrbitCycle (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (V : Type) [TopologicalSpace V] where
  n : ℕ
  f : C(V, OrbitProduct 𝕜 G X (Fin n))
  support : ∃ K : Set V, IsCompact K ∧ ∀ z, z ∉ K →
    (pair (f z)).1.1 = (pair (f z)).1.2

def orbitCycles : OrbitCycle 𝕜 G X V ≃ Cycle 𝕜 G X V where
  toFun c := ⟨c.n,⟨_,orbitComparison.continuous.comp c.f.continuous⟩,c.support⟩
  invFun c := ⟨c.n,⟨_,orbitComparison.symm.continuous.comp c.f.continuous⟩,by
    obtain ⟨K,hK,h⟩ := c.support
    refine ⟨K,hK,fun z hz => ?_⟩
    change (pair (orbitComparison.symm (c.f z))).1.1 = (pair (orbitComparison.symm (c.f z))).1.2
    rw [pair,Homeomorph.apply_symm_apply]; exact h z hz⟩
  left_inv c := by
    cases c
    simp only [OrbitCycle.mk.injEq,heq_eq_eq,true_and]
    exact ContinuousMap.ext fun z => orbitComparison.symm_apply_apply _
  right_inv c := by
    obtain ⟨n,k,h⟩ := c
    apply (show ∀ (l : C(V, Coend 𝕜 G X (Fin n))) (hl), l = k → Cycle.mk n l hl = Cycle.mk n k h from
      by rintro l hl rfl; rfl) _ _
    exact ContinuousMap.ext fun z => orbitComparison.apply_symm_apply (k z)

theorem orbitCycles_map (c : OrbitCycle 𝕜 G X V) (z : V) :
    ((orbitCycles c).map f hf he).f z = orbitComparison (pushOrbit f hf he (c.f z)) :=
  (orbitComparison.apply_symm_apply _).symm

end Bost.DL
