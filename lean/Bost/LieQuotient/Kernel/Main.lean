module

public import Bost.LieQuotient.Induced
public import Bost.LieQuotient.Kernel.Exp
public import Bost.LocallyCompact.InvariantMean
public import Bost.LocallyCompact.SolvableInvariantMean
public import Bost.Analytic.ComponentQuotient
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Lie.Semisimple.Basic

@[expose] public section

open Set Filter Topology LieAlgebra

namespace Bost.LieQuotient

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem nonempty_invariantRUCMean_of_finite (G : Type*) [Group G] [TopologicalSpace G] [Finite G] :
    Nonempty (Bost.Analytic.InvariantRUCMean G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hc : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨{
    eval := fun f => (∑ g, f g) / Fintype.card G
    const := fun c => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne']
    add := fun _ _ => by rw [Finset.sum_add_distrib, add_div]
    smul := fun c {_} _ => by rw [← Finset.mul_sum, mul_div_assoc]
    mono := fun _ _ h => div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => h g) hc.le
    left_invariant := fun g {f} _ =>
      congrArg (fun s => s / (Fintype.card G : ℝ)) (Equiv.sum_comp (Equiv.mulLeft g) f) }⟩

open scoped Matrix.Norms.Operator in
private theorem matrix_eq_zero_of_exp_smul_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ t : ℝ, NormedSpace.exp (t • A) = 1) : A = 0 := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
  have h3 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => h t)
  simpa using h1.unique h3

section

variable {L : Type u} [Group L] [TopologicalSpace L] (D : LieData L)

private theorem LieData.exp_zero : D.exp 0 = 1 := by
  simpa using D.exp_add_smul 0 0 0

private theorem exp_mem_connectedComponent (X : D.𝔩) : D.exp X ∈ connectedComponent (1 : L) := by
  have hc : Continuous fun t : ℝ => D.exp (t • X) :=
    D.continuous_exp.comp (continuous_id.smul continuous_const)
  exact (isPreconnected_univ.image _ hc.continuousOn).subset_connectedComponent
    ⟨0, mem_univ _, by simp [D.exp_zero]⟩ ⟨1, mem_univ _, by simp⟩

include D in
private theorem isOpen_connectedComponentOfOne [IsTopologicalGroup L] :
    IsOpen (Subgroup.connectedComponentOfOne L : Set L) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (D.exp_mem_nhds univ univ_mem)
    (by rintro _ ⟨X, -, rfl⟩; exact exp_mem_connectedComponent D X))

variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (semisimplePart D))

theorem mem_radical_of_forall_exp_mem_ker (X : D.𝔩)
    (h : ∀ t : ℝ, D.exp (t • X) ∈ (rhoL D b).ker) : X ∈ radical ℝ D.𝔩 := by
  have hA : LinearMap.toMatrix b b (ad ℝ (semisimplePart D) (radicalProj D X)) = 0 := by
    refine matrix_eq_zero_of_exp_smul_eq_one fun t => ?_
    have h1 := congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ))
      (MonoidHom.mem_ker.mp (h t))
    simp only [rhoL_exp, map_smul, Units.val_one] at h1
    exact h1
  have h3 : radicalProj D X ∈ (ad ℝ (semisimplePart D)).ker :=
    LieHom.mem_ker.mpr ((LinearMap.toMatrix b b).injective (hA.trans (map_zero _).symm))
  rw [ad_ker_eq_bot_of_hasTrivialRadical, LieSubmodule.mem_bot] at h3
  exact (radicalQuotientMap_eq_zero ℝ D.𝔩).mp h3

theorem isSolvable_closure_exp_radical :
    Group.IsSolvable (Subgroup.closure (D.exp '' (radical ℝ D.𝔩 : Set D.𝔩))) := by
  set E := Subgroup.closure (D.exp '' (radical ℝ D.𝔩 : Set D.𝔩))
  let 𝔥 : LieSubalgebra ℝ (Module.End ℝ D.𝔩) := ((ad ℝ D.𝔩).comp (radical ℝ D.𝔩).incl).range
  let φ : E →* (D.𝔩 ≃ₗ[ℝ] D.𝔩) := D.Ad.comp E.subtype
  have hrange : φ.range ≤ Subgroup.closure (expSet 𝔥) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨ad ℝ D.𝔩 X, (LieHom.mem_range _ _).mpr ⟨⟨X, hX⟩, rfl⟩, fun Y => D.hasSum_Ad_exp X Y⟩
  have : Group.IsSolvable φ.range := by
    have := isSolvable_closure_expSet 𝔥
    exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hrange)
      (Subgroup.inclusion_injective hrange)
  have hcent : ∀ g : E, φ g = 1 → ∀ h : E, g * h = h * g := by
    intro g hg h
    have hle : E ≤ Subgroup.centralizer {(g : L)} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨X, -, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      have h1 := D.exp_Ad g X
      have h2 : D.Ad g X = X := by
        rw [show D.Ad (g : L) = 1 from hg]
        rfl
      rw [h2] at h1
      calc D.exp X * g = g * D.exp X * (g : L)⁻¹ * g := by rw [← h1]
        _ = g * D.exp X := by group
    have h3 := hle h.2
    rw [Subgroup.mem_centralizer_singleton_iff] at h3
    exact Subtype.ext h3.symm
  have : Group.IsSolvable φ.ker :=
    Group.isSolvable_of_comm fun a b => Subtype.ext (hcent a.1 (MonoidHom.mem_ker.mp a.2) b.1)
  exact Group.isSolvable_of_ker_le_range φ.ker.subtype φ.rangeRestrict
    (by rw [MonoidHom.ker_rangeRestrict, Subgroup.range_subtype])

end

theorem nonempty_invariantMean_ker_rhoL (L : Type u) [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L]
    [CompactSpace (L ⧸ Subgroup.connectedComponentOfOne L)] (D : LieData L) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (semisimplePart D)) :
    Nonempty (Bost.Analytic.InvariantRUCMean (rhoL D b).ker) := by
  have hKclosed : IsClosed ((rhoL D b).ker : Set L) := by
    have hK : ((rhoL D b).ker : Set L) =
        (fun g => ((rhoL D b g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) ⁻¹' {1} := by
      ext g
      rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff,
        Units.ext_iff, Units.val_one]
    rw [hK]
    exact isClosed_singleton.preimage (continuous_rhoL_val D b)
  set K := (rhoL D b).ker
  set E := Subgroup.closure (D.exp '' (radical ℝ D.𝔩 : Set D.𝔩))
  have hEsolv : Group.IsSolvable E := isSolvable_closure_exp_radical D
  obtain ⟨𝔲, h𝔲, hnhds⟩ := D.closedSubgroup K hKclosed
  have hEnhds : (E : Set L) ∈ 𝓝[(K : Set L)] 1 := by
    refine mem_of_superset (hnhds univ univ_mem) ?_
    rintro _ ⟨X, ⟨-, hX⟩, rfl⟩
    have hX' : X ∈ (𝔲 : Set D.𝔩) := hX
    rw [h𝔲] at hX'
    exact Subgroup.subset_closure ⟨X, mem_radical_of_forall_exp_mem_ker D b X hX', rfl⟩
  let E' : Subgroup K := E.subgroupOf K
  have hE'nhds : (E' : Set K) ∈ 𝓝 (1 : K) := by
    obtain ⟨U, hU, hUE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hEnhds
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hU) ?_
    intro x hx
    exact hUE ⟨hx, x.2⟩
  have hE'open : IsOpen (E' : Set K) := Subgroup.isOpen_of_mem_nhds E' hE'nhds
  have hE'clopen : IsClopen (E' : Set K) := ⟨Subgroup.isClosed_of_isOpen E' hE'open, hE'open⟩
  have hcomm : ∀ h ∈ Subgroup.connectedComponentOfOne L, ∀ k ∈ K, h * k * h⁻¹ * k⁻¹ ∈ E := by
    intro h hh k hk
    have hmem : ∀ x : L, x * k * x⁻¹ * k⁻¹ ∈ K := fun x =>
      K.mul_mem ((MonoidHom.normal_ker _).conj_mem k hk x) (K.inv_mem hk)
    let f : L → K := fun x => ⟨x * k * x⁻¹ * k⁻¹, hmem x⟩
    have hf : Continuous f :=
      (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const).subtype_mk _
    have hf1 : f 1 = 1 := Subtype.ext (by simp [f])
    have h1 : f '' connectedComponent 1 ⊆ connectedComponent (1 : K) :=
      (isPreconnected_connectedComponent.image f hf.continuousOn).subset_connectedComponent
        ⟨1, mem_connectedComponent, hf1⟩
    exact hE'clopen.connectedComponent_subset (one_mem E') (h1 ⟨h, hh, rfl⟩)
  let N : Subgroup K := (Subgroup.connectedComponentOfOne L).subgroupOf K
  have : N.Normal := Subgroup.Normal.subgroupOf inferInstance K
  let ψ : N →* L := K.subtype.comp N.subtype
  have hψ : Function.Injective ψ := K.subtype_injective.comp N.subtype_injective
  have : Group.IsSolvable (E.comap ψ) :=
    Group.isSolvable_of_isSolvable_injective (f := ψ.subgroupComap E)
      (fun x y hxy => Subtype.ext (hψ (congrArg (fun z : E => (z : L)) hxy)))
  have hNsolv : Group.IsSolvable N := by
    refine Group.isSolvable_of_ker_le_range (E.comap ψ).subtype Abelianization.of ?_
    rw [Abelianization.ker_of, Subgroup.range_subtype, commutator_def, Subgroup.commutator_le]
    intro a _ c _
    rw [Subgroup.mem_comap, map_commutatorElement, commutatorElement_def]
    exact hcomm (ψ a) a.2 (ψ c) c.1.2
  have : DiscreteTopology (L ⧸ Subgroup.connectedComponentOfOne L) :=
    QuotientGroup.discreteTopology (isOpen_connectedComponentOfOne D)
  have : Finite (L ⧸ Subgroup.connectedComponentOfOne L) := finite_of_compact_of_discrete
  let χ : K →* L ⧸ Subgroup.connectedComponentOfOne L :=
    (QuotientGroup.mk' (Subgroup.connectedComponentOfOne L)).comp K.subtype
  have hker : χ.ker = N := by
    ext x
    simp [χ, N, Subgroup.mem_subgroupOf]
  have hfin : Finite (K ⧸ χ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective χ)
  rw [hker] at hfin
  obtain ⟨mN⟩ := Bost.Analytic.InvariantRUCMean.nonempty_of_solvable N
  obtain ⟨mQ⟩ := nonempty_invariantRUCMean_of_finite (K ⧸ N)
  exact ⟨mN.extension N mQ⟩

end Bost.LieQuotient
