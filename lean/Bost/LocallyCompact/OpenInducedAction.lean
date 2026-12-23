module

public import Bost.Analytic.CompactInduction
public import Bost.Analytic.ComponentQuotient
public import Bost.CrossedProduct.Subgroup
public import Bost.LocallyCompact.HaarConvolution

@[expose] public section

noncomputable section
open Filter Set Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {𝕜 G X A : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x)
    (β : IsometricAction 𝕜 (MulAction.stabilizer G o) A) [β.StronglyContinuous]

theorem continuous_inducedCocycle (x : X) : Continuous (fun g : G => inducedCocycle o s hs g x) := by
  have h : Continuous (fun g : G => s (g⁻¹ • x)) :=
    (continuous_of_discreteTopology : Continuous s).comp (continuous_id.inv.smul continuous_const)
  exact ((continuous_const.mul continuous_id).mul h).subtype_mk _

theorem continuous_inducedAction_eval (f : C₀(X, A)) (x : X) :
    Continuous (fun g : G => inducedAction o s hs β g f x) :=
  β.continuous_uncurry.comp ((continuous_inducedCocycle o s hs x).prodMk
    (f.continuous.comp (continuous_id.inv.smul continuous_const)))

omit [IsTopologicalGroup G] in
private theorem eventually_smul_eq (g : G) (D : Finset X) :
    ∀ᶠ h : G in 𝓝 g, ∀ y ∈ D, h • y = g • y := by
  refine (eventually_all_finset D).mpr fun y _ => ?_
  have hc : ContinuousAt (fun h : G => h • y) g := (continuous_id.smul continuous_const).continuousAt
  exact hc ((isOpen_discrete {g • y}).mem_nhds (mem_singleton _))

omit [IsTopologicalGroup G] in
private theorem continuousSectionOrbit_cut {V : Type*} [NormedAddCommGroup V]
    (T : G → C₀(X, V) → C₀(X, V)) (hzero : ∀ g f x, f (g⁻¹ • x) = 0 → T g f x = 0)
    (hEval : ∀ f x, Continuous (fun g => T g f x)) (f : C₀(X, V)) (D : Finset X) :
    Continuous (fun g : G => T g (cutInducedRows D f)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let f' := cutInducedRows D f
  have hc : ∀ᶠ h in 𝓝 g, ∀ y ∈ D, ‖T h f' (g • y) - T g f' (g • y)‖ < ε / 2 := by
    refine (eventually_all_finset D).mpr fun y _ => ?_
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hEval f' (g • y)).continuousAt _ (half_pos hε)
  filter_upwards [eventually_smul_eq g D, hc] with h hh hc'
  change dist (T h f') (T g f') < ε
  rw [dist_eq_norm]
  have hb : ‖T h f' - T g f'‖ ≤ ε / 2 := by
    change ‖(T h f' - T g f').toBCF‖ ≤ ε / 2
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    change ‖T h f' x - T g f' x‖ ≤ ε / 2
    by_cases hx : g⁻¹ • x ∈ D
    · simpa only [smul_inv_smul] using (hc' (g⁻¹ • x) hx).le
    · have hhx : h⁻¹ • x ∉ D := by
        intro hy
        have he := congrArg (g⁻¹ • ·) (hh (h⁻¹ • x) hy)
        simp only [smul_inv_smul, inv_smul_smul] at he
        exact hx (he.symm ▸ hy)
      have hz₁ : f' (h⁻¹ • x) = 0 := by simp only [f', cutInducedRows_apply, ite_eq_right hhx]
      have hz₂ : f' (g⁻¹ • x) = 0 := by simp only [f', cutInducedRows_apply, ite_eq_right hx]
      simp only [hzero h f' x hz₁, hzero g f' x hz₂, sub_self, norm_zero, (half_pos hε).le]
  exact hb.trans_lt (half_lt_self hε)

omit [IsTopologicalGroup G] in
theorem continuousSectionOrbit_of_eval {V : Type*} [NormedAddCommGroup V]
    (T : G → C₀(X, V) → C₀(X, V)) (hiso : ∀ g, Isometry (T g))
    (hzero : ∀ g f x, f (g⁻¹ • x) = 0 → T g f x = 0)
    (hEval : ∀ f x, Continuous (fun g => T g f x)) (f : C₀(X, V)) : Continuous (fun g => T g f) := by
  rw [continuous_iff_continuousAt]
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D, hD⟩ := exists_cutInducedRows_close f (show 0 < ε / 4 by positivity)
  let f' := cutInducedRows D f
  have hff' : dist f f' ≤ ε / 4 := by simpa only [dist_eq_norm] using hD
  have hc := (continuousSectionOrbit_cut T hzero hEval f D).continuousAt (x := g)
  filter_upwards [Metric.tendsto_nhds.mp hc (ε / 4) (by positivity)] with h hh
  change dist (T h f') (T g f') < ε / 4 at hh
  calc
    _ ≤ dist (T h f) (T h f') + dist (T h f') (T g f') + dist (T g f') (T g f) := dist_triangle4 _ _ _ _
    _ < ε := by rw [(hiso h).dist_eq, (hiso g).dist_eq, dist_comm f' f]; linarith

theorem inducedAction_stronglyContinuous : (inducedAction o s hs β).StronglyContinuous := by
  let α := inducedAction o s hs β
  let T (g : G) (f : C₀(X, A)) := α g f
  have hz (g : G) (f : C₀(X, A)) (x : X) (h : f (g⁻¹ • x) = 0) : T g f x = 0 := by
    change inducedAction o s hs β g f x = 0
    rw [inducedAction_apply, h, map_zero]
  exact ⟨fun f => continuousSectionOrbit_of_eval T (fun g => α.isometry g) hz
    (continuous_inducedAction_eval o s hs β) f⟩

section OpenSubgroup

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] (U : OpenSubgroup G)

abbrev openCosetBase : G ⧸ U.toSubgroup := QuotientGroup.mk 1

omit [IsTopologicalGroup G] in
theorem stabilizer_openCosetBase_iff (g : G) :
    g ∈ MulAction.stabilizer G (openCosetBase U) ↔ g ∈ U := by
  change (QuotientGroup.mk (g * 1) : G ⧸ U.toSubgroup) = QuotientGroup.mk 1 ↔ g ∈ U
  rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  rfl

def openCosetStabilizerEquiv : MulAction.stabilizer G (openCosetBase U) ≃* U where
  toFun g := ⟨g, (stabilizer_openCosetBase_iff U g).mp g.property⟩
  invFun g := ⟨g, (stabilizer_openCosetBase_iff U g).mpr g.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

omit [IsTopologicalGroup G] in
theorem continuous_openCosetStabilizerEquiv : Continuous (openCosetStabilizerEquiv U) :=
  continuous_subtype_val.subtype_mk _

def openCosetRepresentative (x : G ⧸ U.toSubgroup) : G := Classical.choose (QuotientGroup.mk_surjective x)

omit [IsTopologicalGroup G] in
theorem openCosetRepresentative_smul (x : G ⧸ U.toSubgroup) : openCosetRepresentative U x • openCosetBase U = x := by
  change QuotientGroup.mk (openCosetRepresentative U x * 1) = x
  rw [mul_one]
  exact Classical.choose_spec (QuotientGroup.mk_surjective x)

def openInducedAction (β : IsometricAction 𝕜 U A) : IsometricAction 𝕜 G C₀(G ⧸ U.toSubgroup, A) :=
  letI : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  inducedAction (openCosetBase U) (openCosetRepresentative U) (openCosetRepresentative_smul U)
    (β.restrict (openCosetStabilizerEquiv U).toMonoidHom)

instance openInducedAction_stronglyContinuous (β : IsometricAction 𝕜 U A) [β.StronglyContinuous] :
    (openInducedAction U β).StronglyContinuous := by
  let : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  let γ := β.restrict (openCosetStabilizerEquiv U).toMonoidHom
  have : γ.StronglyContinuous :=
    ⟨fun a => (IsometricAction.StronglyContinuous.continuous_orbit (α := β) a).comp
      (continuous_openCosetStabilizerEquiv U)⟩
  exact inducedAction_stronglyContinuous (openCosetBase U) (openCosetRepresentative U)
    (openCosetRepresentative_smul U) γ

end OpenSubgroup

end Bost.Analytic
