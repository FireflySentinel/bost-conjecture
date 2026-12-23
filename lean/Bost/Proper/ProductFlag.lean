module

public import Bost.Proper.ProductLayers

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.Proper

variable {ι G : Type*} [Group G]

namespace Layers

def ofSimplex (x : Simplex G) : Layers G :=
  (exists_profile x.val.val x.val.nonneg x.val.finite_supp).choose

@[simp] theorem ofSimplex_profile (x : Simplex G) : (ofSimplex x).profile = x.val.val :=
  (exists_profile x.val.val x.val.nonneg x.val.finite_supp).choose_spec

theorem ofSimplex_smul (g : G) (x : Simplex G) :
    ofSimplex (g • x) = (ofSimplex x).relabel (Equiv.mulLeft g) := by
  apply profile_injective
  funext a
  rw [ofSimplex_profile, relabel_profile, ofSimplex_profile, val_smul, EFin.smul_apply]
  rfl

theorem ofSimplex_total (x : Simplex G) : ∑ F ∈ (ofSimplex x).sets, (ofSimplex x).barycentric.weight F = 1 := by
  calc
    _ = ∑ F : ↥(ofSimplex x).sets, (F.val.card : ℝ) * (ofSimplex x).weight F.val :=
      Finset.sum_subtype (ofSimplex x).sets (p := fun F => F ∈ (ofSimplex x).sets) (fun _ => Iff.rfl) _
    _ = ∑ᶠ a, (ofSimplex x).profile a := (ofSimplex x).total
    _ = 1 := by rw [ofSimplex_profile]; exact x.val.sum_eq

def toSimplex (u : Layers G) (hu : ∑ᶠ a, u.profile a = 1) : Simplex G :=
  u.flag.point (u.coordinates hu)

@[simp] theorem toSimplex_profile (u : Layers G) (hu : ∑ᶠ a, u.profile a = 1) :
    (toSimplex u hu).val.val = u.profile := by
  exact congrArg profile (u.layers_coord hu)

@[simp] theorem ofSimplex_toSimplex (u : Layers G) (hu : ∑ᶠ a, u.profile a = 1) :
    ofSimplex (u.toSimplex hu) = u := by
  apply profile_injective
  rw [ofSimplex_profile, toSimplex_profile]

theorem ofSimplex_barycentric_le (x : Simplex G) (a : G) : (ofSimplex x).barycentric.profile a ≤ 1 :=
  ((ofSimplex x).barycentric.profile_le_sum a).trans_eq (ofSimplex_total x)

theorem exists_ofSimplex_barycentric_eq_one (x : Simplex G) : ∃ a, (ofSimplex x).barycentric.profile a = 1 := by
  let u := ofSimplex x
  have hne : u.sets.Nonempty := by
    by_contra h
    have hz : u.sets = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have he := ofSimplex_total x
    change ∑ F ∈ u.sets, u.barycentric.weight F = 1 at he
    rw [hz, Finset.sum_empty] at he
    exact zero_ne_one he
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image u.sets Finset.card hne
  obtain ⟨a, ha⟩ := u.inhabited F hF
  refine ⟨a, ((u.barycentric.profile_eq_sum_iff a).mpr ?_).trans (ofSimplex_total x)⟩
  exact fun E hE => u.below hF hE (hmin E hE) ha

end Layers

structure ProductFlag (ι G : Type*) where
  layers : Layers (ι × G)
  fiber_nonempty : ∀ i F, F ∈ layers.sets → (Layers.fiber i F).Nonempty
  sum_weights : ∑ F ∈ layers.sets, layers.weight F = 1

namespace ProductFlag

omit [Group G] in
@[ext] theorem ext {S T : ProductFlag ι G} (h : S.layers = T.layers) : S = T := by
  cases S
  cases T
  congr

def projection (S : ProductFlag ι G) (i : ι) : Layers G :=
  S.layers.project (Layers.fiber i) (Layers.monotone_fiber i) (S.fiber_nonempty i)

omit [Group G] in
theorem projection_sum (S : ProductFlag ι G) (i : ι) :
    ∑ F ∈ (S.projection i).sets, (S.projection i).weight F = 1 :=
  (S.layers.project_sum _ _ _).trans S.sum_weights

omit [Group G] in
theorem projection_mass (S : ProductFlag ι G) (i : ι) :
    ∑ᶠ a, (S.projection i).normalized.profile a = 1 := by
  rw [← Layers.total]
  calc
    _ = ∑ F ∈ (S.projection i).sets, (S.projection i).normalized.barycentric.weight F :=
      (Finset.sum_subtype (S.projection i).sets (p := fun F => F ∈ (S.projection i).sets)
        (fun _ => Iff.rfl) _).symm
    _ = 1 := by rw [Layers.barycentric_normalized, S.projection_sum]

def point (S : ProductFlag ι G) (i : ι) : Simplex G :=
  (S.projection i).normalized.toSimplex (S.projection_mass i)

@[simp] theorem ofSimplex_point (S : ProductFlag ι G) (i : ι) :
    (Layers.ofSimplex (S.point i)).barycentric = S.projection i := by
  rw [point, Layers.ofSimplex_toSimplex, Layers.barycentric_normalized]

theorem exists_realization [Finite ι] [Nonempty ι] (x : ι → Simplex G) :
    ∃ S : ProductFlag ι G, ∀ i,
      S.layers.project (Layers.fiber i) (Layers.monotone_fiber i) (S.fiber_nonempty i) =
        (Layers.ofSimplex (x i)).barycentric := by
  let w (i : ι) := (Layers.ofSimplex (x i)).barycentric
  let f (p : ι × G) := (w p.1).profile p.2
  have hf : f.support.Finite := by
    classical
    letI : Fintype ι := Fintype.ofFinite ι
    let T (i : ι) := (w i).flag.vertices.image (fun a => (i, a))
    apply (Finset.univ.biUnion T).finite_toSet.subset
    intro p hp
    have h := (w p.1).supp_le (fun _ h => (w p.1).flag.le_vertices h) hp
    exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨p.2, h, rfl⟩⟩
  obtain ⟨u, hu⟩ := Layers.exists_profile f (fun p => (w p.1).nonneg p.2) hf
  have hmax (i : ι) : ∃ a, u.profile (i, a) = 1 := by
    rw [hu]
    exact Layers.exists_ofSimplex_barycentric_eq_one (x i)
  have hsum : ∑ F ∈ u.sets, u.weight F = 1 := by
    let i : ι := Classical.choice ‹Nonempty ι›
    obtain ⟨a, ha⟩ := hmax i
    have hl := (u.profile_le_sum (i, a))
    rw [ha] at hl
    apply le_antisymm _ hl
    have hne : u.sets.Nonempty := (u.inhabited_iff).mpr ⟨(i, a), by rw [ha]; exact zero_lt_one⟩
    obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image u.sets Finset.card hne
    obtain ⟨p, hp⟩ := u.inhabited F hF
    have he := (u.profile_eq_sum_iff p).mpr (fun E hE => u.below hF hE (hmin E hE) hp)
    rw [← he, hu]
    exact Layers.ofSimplex_barycentric_le (x p.1) p.2
  have hne (i : ι) (F : Finset (ι × G)) (hF : F ∈ u.sets) : (Layers.fiber i F).Nonempty := by
    obtain ⟨a, ha⟩ := hmax i
    exact ⟨a, (Layers.mem_fiber i F a).mpr ((u.profile_eq_sum_iff (i, a)).mp (ha.trans hsum.symm) F hF)⟩
  refine ⟨⟨u, hne, hsum⟩, fun i => Layers.profile_injective (funext fun a => ?_)⟩
  change (u.project (Layers.fiber i) (Layers.monotone_fiber i) (hne i)).profile a = (w i).profile a
  rw [Layers.fiber_profile, hu]

theorem smul_eq_iff (S : ProductFlag ι G) {x : ι → Simplex G}
    (hx : ∀ i, S.layers.project (Layers.fiber i) (Layers.monotone_fiber i) (S.fiber_nonempty i) =
      (Layers.ofSimplex (x i)).barycentric) (i j : ι) (g : G) :
    x i = g • x j ↔
      ∀ F ∈ S.layers.sets, Layers.fiber i F = Flag.translate g (Layers.fiber j F) := by
  have he (i : ι) (a : G) : S.layers.profile (i, a) = (Layers.ofSimplex (x i)).barycentric.profile a := by
    rw [← hx i, Layers.fiber_profile]
  have he' (a : G) : S.layers.profile (j, g⁻¹ * a) = (Layers.ofSimplex (g • x j)).barycentric.profile a := by
    rw [he, Layers.ofSimplex_smul, Layers.barycentric_relabel, Layers.relabel_profile]
    rfl
  constructor
  · intro h F hF
    ext a
    rw [Layers.mem_fiber, Flag.mem_translate, Layers.mem_fiber]
    exact (S.layers.profile_eq_iff (i, a) (j, g⁻¹ * a)).mp (by rw [he, he', h]) F hF
  · intro h
    have hL : (Layers.ofSimplex (x i)).barycentric = (Layers.ofSimplex (g • x j)).barycentric := by
      apply Layers.profile_injective
      funext a
      rw [← he, ← he']
      apply (S.layers.profile_eq_iff (i, a) (j, g⁻¹ * a)).mpr
      intro F hF
      rw [← Layers.mem_fiber i, ← Layers.mem_fiber j, h F hF, Flag.mem_translate]
    apply val_injective
    apply Subtype.ext
    simpa only [Layers.ofSimplex_profile] using congrArg Layers.profile (Layers.barycentric_injective hL)

theorem point_smul_iff (S : ProductFlag ι G) (i j : ι) (g : G) :
    S.point i = g • S.point j ↔
      ∀ F ∈ S.layers.sets, Layers.fiber i F = Flag.translate g (Layers.fiber j F) :=
  S.smul_eq_iff (fun k => (S.ofSimplex_point k).symm) i j g

theorem point_injective : Function.Injective (point (ι := ι) (G := G)) := by
  intro S T h
  apply ext
  apply Layers.profile_injective
  funext p
  obtain ⟨i, a⟩ := p
  rw [← Layers.fiber_profile S.layers i (S.fiber_nonempty i),
    ← Layers.fiber_profile T.layers i (T.fiber_nonempty i)]
  change (S.projection i).profile a = (T.projection i).profile a
  rw [← S.ofSimplex_point, ← T.ofSimplex_point, h]

theorem point_surjective [Finite ι] [Nonempty ι] : Function.Surjective (point (ι := ι) (G := G)) := by
  intro x
  obtain ⟨S, hS⟩ := exists_realization x
  refine ⟨S, funext fun i => ?_⟩
  apply val_injective
  apply Subtype.ext
  have h : (Layers.ofSimplex (S.point i)).barycentric = (Layers.ofSimplex (x i)).barycentric :=
    (S.ofSimplex_point i).trans (hS i)
  simpa only [Layers.ofSimplex_profile] using congrArg Layers.profile (Layers.barycentric_injective h)

def pointEquiv [Finite ι] [Nonempty ι] : ProductFlag ι G ≃ (ι → Simplex G) :=
  Equiv.ofBijective point ⟨point_injective, point_surjective⟩

end ProductFlag

end Bost.Proper
