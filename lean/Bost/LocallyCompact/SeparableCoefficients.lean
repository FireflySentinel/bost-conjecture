module

public import Bost.LocallyCompact.HaarConvolution
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

@[expose] public section

noncomputable section
open scoped Classical
open Filter Set MeasureTheory TopologicalSpace Topology

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [SeparableSpace 𝕜] [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [ContinuousStar A]

variable (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]

private def HullStep (R : Set 𝕜) (D : Set G) (S : Set A) : Set A :=
  S ∪ {0} ∪ star '' S ∪ (fun z : A × A => z.1 + z.2) '' (S ×ˢ S) ∪
    (fun z : A × A => z.1 * z.2) '' (S ×ˢ S) ∪
    (fun z : 𝕜 × A => z.1 • z.2) '' (R ×ˢ S) ∪
    (fun z : G × A => α z.1 z.2) '' (D ×ˢ S)

omit [SeparableSpace 𝕜] [TopologicalSpace G] [SecondCountableTopology G] [ContinuousStar A]
    [α.StronglyContinuous] in
private theorem countable_hullStep {R : Set 𝕜} {D : Set G} {S : Set A}
    (hR : R.Countable) (hD : D.Countable) (hS : S.Countable) : (HullStep α R D S).Countable := by
  unfold HullStep
  exact (((((hS.union (countable_singleton 0)).union (hS.image _)).union
    ((hS.prod hS).image _)).union ((hS.prod hS).image _)).union
    ((hR.prod hS).image _)).union ((hD.prod hS).image _)

omit [SeparableSpace 𝕜] [TopologicalSpace G] [SecondCountableTopology G] [ContinuousStar A]
    [α.StronglyContinuous] in
private theorem subset_hullStep (R : Set 𝕜) (D : Set G) (S : Set A) :
    S ⊆ HullStep α R D S := by
  intro a ha
  simp only [HullStep, mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha)))))

theorem exists_separable_invariant_coefficients {S : Set A} (hS : IsSeparable S) :
    ∃ B : NonUnitalStarSubalgebra 𝕜 A, S ⊆ (B : Set A) ∧ IsClosed (B : Set A) ∧
      IsSeparable (B : Set A) ∧ ∀ g : G, MapsTo (α g) (B : Set A) (B : Set A) := by
  obtain ⟨R,hR,hRd⟩ := exists_countable_dense 𝕜
  obtain ⟨D,hD,hDd⟩ := exists_countable_dense G
  obtain ⟨s,hs,hsS⟩ := hS
  let T : ℕ → Set A := Nat.rec s (fun _ S => HullStep α R D S)
  have hT : ∀ n, (T n).Countable := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact countable_hullStep α hR hD ih
  have hm : Monotone T := monotone_nat_of_le_succ (fun n => subset_hullStep α R D (T n))
  let U : Set A := ⋃ n, T n
  have hU : U.Countable := countable_iUnion hT
  have hrem {a b : A} (ha : a ∈ U) (hb : b ∈ U) :
      ∃ n, a ∈ T n ∧ b ∈ T n := by
    obtain ⟨m,hm'⟩ := mem_iUnion.mp ha
    obtain ⟨n,hn'⟩ := mem_iUnion.mp hb
    exact ⟨max m n, hm (le_max_left _ _) hm', hm (le_max_right _ _) hn'⟩
  have hzero : (0 : A) ∈ U := mem_iUnion.mpr ⟨1,by
    change (0 : A) ∈ HullStep α R D s
    simp only [HullStep, mem_union, mem_singleton_iff, true_or, or_true]⟩
  have hstar : MapsTo star U U := by
    intro a ha
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    refine mem_iUnion.mpr ⟨n+1, ?_⟩
    change star a ∈ HullStep α R D (T n)
    simp only [HullStep,mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a,hn,rfl⟩))))
  have hadd : MapsTo (fun z : A × A => z.1 + z.2) (U ×ˢ U) U := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨n,han,hbn⟩ := hrem ha hb
    refine mem_iUnion.mpr ⟨n+1, ?_⟩
    change a+b ∈ HullStep α R D (T n)
    simp only [HullStep,mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(a,b),⟨han,hbn⟩,rfl⟩)))
  have hmul : MapsTo (fun z : A × A => z.1 * z.2) (U ×ˢ U) U := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨n,han,hbn⟩ := hrem ha hb
    refine mem_iUnion.mpr ⟨n+1, ?_⟩
    change a*b ∈ HullStep α R D (T n)
    simp only [HullStep,mem_union]
    exact Or.inl (Or.inl (Or.inr ⟨(a,b),⟨han,hbn⟩,rfl⟩))
  have hsmul : MapsTo (fun z : 𝕜 × A => z.1 • z.2) (R ×ˢ U) U := by
    rintro ⟨r,a⟩ ⟨hr,ha⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    refine mem_iUnion.mpr ⟨n+1, ?_⟩
    change r • a ∈ HullStep α R D (T n)
    simp only [HullStep,mem_union]
    exact Or.inl (Or.inr ⟨(r,a),⟨hr,hn⟩,rfl⟩)
  have hact : MapsTo (fun z : G × A => α z.1 z.2) (D ×ˢ U) U := by
    rintro ⟨g,a⟩ ⟨hg,ha⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨n+1,by
      change α g a ∈ HullStep α R D (T n)
      exact Or.inr ⟨(g,a),⟨hg,hn⟩,rfl⟩⟩
  let B : NonUnitalStarSubalgebra 𝕜 A :=
    { carrier := closure U
      zero_mem' := subset_closure hzero
      add_mem' := fun {a b} ha hb => hadd.closure continuous_add (x := (a,b))
        (by rw [closure_prod_eq]; exact mk_mem_prod ha hb)
      mul_mem' := fun {a b} ha hb => hmul.closure continuous_mul (x := (a,b))
        (by rw [closure_prod_eq]; exact mk_mem_prod ha hb)
      smul_mem' := fun r a ha => hsmul.closure continuous_smul (x := (r,a))
        (by rw [closure_prod_eq]; exact mk_mem_prod (hRd r) ha)
      star_mem' := fun ha => hstar.closure continuous_star ha }
  refine ⟨B,hsS.trans (closure_mono (subset_iUnion T 0)),isClosed_closure,hU.isSeparable.closure,?_⟩
  intro g a ha
  exact hact.closure α.continuous_uncurry (x := (g,a)) (by rw [closure_prod_eq]; exact mk_mem_prod (hDd g) ha)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem exists_separable_invariant_ae {f : Y → A} (hf : AEStronglyMeasurable f ν) :
    ∃ B : NonUnitalStarSubalgebra 𝕜 A, IsClosed (B : Set A) ∧ IsSeparable (B : Set A) ∧
      (∀ g : G, MapsTo (α g) (B : Set A) (B : Set A)) ∧ ∀ᵐ y ∂ν, f y ∈ B := by
  obtain ⟨B,hB,hBc,hBs,hBa⟩ := exists_separable_invariant_coefficients α
    hf.stronglyMeasurable_mk.isSeparable_range
  refine ⟨B,hBc,hBs,hBa,?_⟩
  filter_upwards [hf.ae_eq_mk] with y hy
  exact hy ▸ hB (mem_range_self y)

theorem exists_separable_invariant_lift {J : Type*} [Countable J] (f : J → Y → A)
    (hf : ∀ j, Integrable (f j) ν) :
    ∃ B : NonUnitalStarSubalgebra 𝕜 A, IsClosed (B : Set A) ∧ IsSeparable (B : Set A) ∧
      (∀ g : G, MapsTo (α g) (B : Set A) (B : Set A)) ∧
      ∀ j, ∃ u : Y → B, Integrable u ν ∧ (fun y => (u y).val) =ᵐ[ν] f j := by
  let S := ⋃ j, range ((hf j).1.mk (f j))
  have hS : IsSeparable S := .iUnion fun j => (hf j).1.stronglyMeasurable_mk.isSeparable_range
  obtain ⟨B,hB,hBc,hBs,hBa⟩ := exists_separable_invariant_coefficients α hS
  refine ⟨B,hBc,hBs,hBa,fun j => ?_⟩
  let u (y : Y) : B := ⟨(hf j).1.mk (f j) y, hB (mem_iUnion_of_mem j (mem_range_self y))⟩
  have hu : (fun y => (u y).val) =ᵐ[ν] f j := (hf j).1.ae_eq_mk.symm
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let : SecondCountableTopology B := hBs.secondCountableTopology
  refine ⟨u,⟨?_,?_⟩,hu⟩
  · exact ((hf j).1.stronglyMeasurable_mk.measurable.subtype_mk :
      Measurable u).stronglyMeasurable.aestronglyMeasurable
  · change HasFiniteIntegral (fun y => (u y).val) ν
    exact (hf j).2.congr hu.symm

end Bost.LocallyCompact
