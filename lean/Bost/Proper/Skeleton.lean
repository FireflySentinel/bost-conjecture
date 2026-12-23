module

public import Bost.Proper.ProductFlag
public import Bost.Proper.Inversions
public import Mathlib.Logic.Equiv.List

@[expose] public section

noncomputable section

open scoped Classical
open Set Topology

namespace Bost.Proper
namespace Flag

variable {G : Type*} [Group G]

def activeFlag (x : Simplex G) : Flag G := (Layers.ofSimplex x).flag

theorem layers_of_point (S : Flag G) (z : S.Points) :
    Layers.ofSimplex (S.point z) = S.layers z :=
  Layers.profile_injective (Layers.ofSimplex_profile _)

theorem activeFlag_point (S : Flag G) (z : S.Points) :
    activeFlag (S.point z) = (S.layers z).flag :=
  congrArg Layers.flag (layers_of_point S z)

theorem activeFlag_point_of_pos (S : Flag G) (z : S.Points) (hz : ∀ i, 0 < z.val i) :
    activeFlag (S.point z) = S := by
  apply Flag.ext
  rw [activeFlag_point]
  exact S.full_layers z hz

theorem support_eq_activeVertices (x : Simplex G) :
    x.val.val.support = ((activeFlag x).vertices : Set G) := by
  let L := Layers.ofSimplex x
  rw [← Layers.ofSimplex_profile x]
  refine Set.Subset.antisymm (L.supp_le (fun F hF => L.flag.le_vertices hF)) ?_
  intro g hg
  obtain ⟨F, hF, hgF⟩ := Finset.mem_biUnion.mp hg
  exact L.subset_supp hF hgF

theorem activeFlag_nonempty (x : Simplex G) : (activeFlag x).sets.Nonempty := by
  obtain ⟨S,z,hz,hpos,_⟩ := Flag.cover x
  rw [← hz, activeFlag_point_of_pos S z hpos]
  by_contra hn
  have he : S.sets = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hEmpty : IsEmpty ↥S.sets := ⟨fun y => by simpa [he] using y.property⟩
  have h := z.property.2
  letI := hEmpty
  simpa only [Fintype.sum_empty,zero_ne_one] using h

theorem continuous_activeWeight (A : Finset G) :
    Continuous fun x : Simplex G => (Layers.ofSimplex x).weight A := by
  apply Flag.quotient.continuous_iff.mpr
  refine continuous_sigma_iff.mpr fun S => ?_
  exact (S.cont_coef A).congr fun z => by
    change S.coef z A = (Layers.ofSimplex (S.point z)).weight A
    rw [layers_of_point]
    rfl

@[simp] theorem mem_activeFlag_iff (x : Simplex G) (A : Finset G) :
    A ∈ (activeFlag x).sets ↔ 0 < (Layers.ofSimplex x).weight A := by
  constructor
  · exact (Layers.ofSimplex x).pos A
  · intro h
    by_contra hn
    exact h.ne' ((Layers.ofSimplex x).zero A hn)

theorem activeFlag_smul (g : G) (x : Simplex G) :
    activeFlag (g • x) = (activeFlag x).shift g := by
  obtain ⟨S,z,rfl,hz,_⟩ := Flag.cover x
  rw [← S.point_shift, activeFlag_point_of_pos _ _ (S.full_move g z hz),
    activeFlag_point_of_pos _ _ hz]

def skeleton (n : ℕ) : Set (Simplex G) := {x | (activeFlag x).sets.card ≤ n}

theorem isClosed_skeleton (n : ℕ) : IsClosed (skeleton (G := G) n) := by
  apply isOpen_compl_iff.mp
  have he : (skeleton (G := G) n)ᶜ =
      ⋃ K : {K : Finset (Finset G) // K.card = n + 1},
        ⋂ F ∈ K.val, {x : Simplex G | 0 < (Layers.ofSimplex x).weight F} := by
    ext x
    simp only [mem_compl_iff, skeleton, mem_ofPred_eq, not_le, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨K, hK, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
      exact ⟨⟨K, hcard⟩, fun F hF => (mem_activeFlag_iff x F).mp (hK hF)⟩
    · rintro ⟨⟨K, hK⟩, h⟩
      have hsub : K ⊆ (activeFlag x).sets := fun F hF => (mem_activeFlag_iff x F).mpr (h F hF)
      exact Nat.lt_of_succ_le (by simpa only [hK] using Finset.card_le_card hsub)
  rw [he]
  exact isOpen_iUnion fun K => K.val.finite_toSet.isOpen_biInter fun F _ =>
    isOpen_lt continuous_const (continuous_activeWeight F)

theorem skeleton_mono : Monotone (skeleton (G := G)) :=
  fun _ _ h _ hx => le_trans hx h

theorem smul_mem_skeleton (n : ℕ) (g : G) (x : Simplex G) (hx : x ∈ skeleton n) :
    g • x ∈ skeleton n := by
  change (activeFlag (g • x)).sets.card ≤ n
  rw [activeFlag_smul]
  simpa only [shift, Finset.card_map] using (show (activeFlag x).sets.card ≤ n from hx)

abbrev Interior (S : Flag G) := {z : S.Points // ∀ i, 0 < z.val i}

omit [Group G] in
theorem isOpen_interior (S : Flag G) : IsOpen {z : S.Points | ∀ i, 0 < z.val i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

abbrev Stratum (G : Type*) [Group G] (n : ℕ) :=
  {x : Simplex G // (activeFlag x).sets.card = n}

abbrev FlagsAt (G : Type*) (n : ℕ) := {S : Flag G // S.sets.card = n}

instance : TopologicalSpace (Flag G) := ⊥

instance : DiscreteTopology (Flag G) := ⟨rfl⟩

instance [Countable G] : Countable (Flag G) :=
  Function.Injective.countable (f := sets) fun _ _ h => Flag.ext h

omit [Group G] in
theorem card_sets_le_vertices (S : Flag G) : S.sets.card ≤ S.vertices.card := by
  rw [← Finset.card_range S.vertices.card]
  apply Finset.card_le_card_of_injOn (fun F => F.card - 1)
  · intro F hF
    rw [Finset.mem_coe, Finset.mem_range]
    change F.card - 1 < S.vertices.card
    have hp : 0 < F.card := (S.inhabited F hF).card_pos
    have hl := Finset.card_le_card (S.le_vertices hF)
    omega
  · intro F hF A hA h
    change F.card - 1 = A.card - 1 at h
    have hp : 0 < F.card := (S.inhabited F hF).card_pos
    have hq : 0 < A.card := (S.inhabited A hA).card_pos
    exact S.eq_of_same_card hF hA (by omega)

theorem vertices_shift (g : G) (S : Flag G) : (S.shift g).vertices = translate g S.vertices := by
  ext a
  simp only [vertices, Finset.mem_biUnion, shift, Finset.mem_map, Equiv.toEmbedding_apply, mem_translate]
  constructor
  · rintro ⟨_, ⟨F,hF,rfl⟩,ha⟩
    exact ⟨F,hF,(mem_translate g F a).mp ha⟩
  · rintro ⟨F,hF,ha⟩
    exact ⟨translate g F,⟨F,hF,rfl⟩,(mem_translate g F a).mpr ha⟩

instance : MulAction G (Flag G) where
  smul g S := S.shift g
  one_smul S := by
    apply Flag.ext
    change S.sets.map (translate (1 : G)).toEmbedding = S.sets
    have h : (translate (1 : G)).toEmbedding = Function.Embedding.refl (Finset G) :=
      Function.Embedding.ext fun a => translate_one a
    rw [h, Finset.map_refl]
  mul_smul g h S := by
    apply Flag.ext
    change S.sets.map (translate (g * h)).toEmbedding =
      (S.sets.map (translate h).toEmbedding).map (translate g).toEmbedding
    rw [Finset.map_map]
    congr 1
    exact Function.Embedding.ext fun a => translate_mul g h a

@[simp] theorem smul_flag_eq_shift (g : G) (S : Flag G) : g • S = S.shift g := rfl

theorem stabilizer_finite_of_nonempty {S : Flag G} (hS : S.sets.Nonempty) :
    Finite (MulAction.stabilizer G S) :=
  (S.finite_cell hS).to_subtype

def interiorShift (g : G) (S : Flag G) : S.Interior ≃ₜ (S.shift g).Interior where
  toFun z := ⟨S.move g z.val, S.full_move g z.val z.property⟩
  invFun z := ⟨⟨z.val.val ∘ S.perm g,
      fun _ => z.val.property.1 _, ((S.perm g).sum_comp z.val.val).trans z.val.property.2⟩,
    fun _ => z.property _⟩
  left_inv z := Subtype.ext (Subtype.ext (funext fun i =>
    congrArg z.val.val ((S.perm g).symm_apply_apply i)))
  right_inv z := Subtype.ext (Subtype.ext (funext fun i =>
    congrArg z.val.val ((S.perm g).apply_symm_apply i)))
  continuous_toFun := by
    have h : Continuous (fun z : S.Interior => fun i : ↥(S.shift g).sets => z.val.val ((S.perm g).symm i)) :=
      continuous_pi fun i => (continuous_apply ((S.perm g).symm i)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (h.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun z : (S.shift g).Interior => fun i : ↥S.sets => z.val.val (S.perm g i)) :=
      continuous_pi fun i => (continuous_apply (S.perm g i)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (h.subtype_mk _).subtype_mk _

def stratumCell {n : ℕ} (S : FlagsAt G n) (z : S.val.Interior) : Stratum G n :=
  ⟨S.val.point z.val, (congrArg (fun S : Flag G => S.sets.card)
    (activeFlag_point_of_pos S.val z.val z.property)).trans S.property⟩

theorem continuous_stratumCell {n : ℕ} (S : FlagsAt G n) : Continuous (stratumCell S) :=
  (S.val.cont_point.comp continuous_subtype_val).subtype_mk _

theorem isEmbedding_stratumCell {n : ℕ} (S : FlagsAt G n) : IsEmbedding (stratumCell S) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp (S.val.closed_cell.isEmbedding.comp IsEmbedding.subtypeVal)

theorem range_stratumCell {n : ℕ} (S : FlagsAt G n) :
    range (stratumCell S) = ⋂ F ∈ S.val.sets,
      {x : Stratum G n | 0 < (Layers.ofSimplex x.val).weight F} := by
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl⟩ F hF
    apply (mem_activeFlag_iff _ F).mp
    rwa [show (stratumCell S z).val = S.val.point z.val from rfl, activeFlag_point_of_pos _ _ z.property]
  · intro h
    have hsub : S.val.sets ⊆ (activeFlag x.val).sets :=
      fun F hF => (mem_activeFlag_iff x.val F).mpr (h F hF)
    have hS : S.val = activeFlag x.val := Flag.ext
      (Finset.eq_of_subset_of_card_le hsub (S.property.trans x.property.symm).ge)
    obtain ⟨T,z,hz,hpos,_⟩ := Flag.cover x.val
    have hT : T = S.val := ((activeFlag_point_of_pos T z hpos).symm.trans
      (congrArg activeFlag hz)).trans hS.symm
    subst T
    exact ⟨⟨z,hpos⟩,Subtype.ext hz⟩

theorem isOpenEmbedding_stratumCell {n : ℕ} (S : FlagsAt G n) :
    IsOpenEmbedding (stratumCell S) := by
  refine ⟨isEmbedding_stratumCell S, ?_⟩
  rw [range_stratumCell]
  exact S.val.sets.finite_toSet.isOpen_biInter fun F _ =>
    (isOpen_lt continuous_const (continuous_activeWeight F)).preimage continuous_subtype_val

def stratumHomeomorph (n : ℕ) :
    (Σ S : FlagsAt G n, S.val.Interior) ≃ₜ Stratum G n := by
  let f (z : Σ S : FlagsAt G n, S.val.Interior) := stratumCell z.1 z.2
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨S,z⟩ ⟨T,w⟩ h
      have hST : S = T := by
        apply Subtype.ext
        have h' : S.val.point z.val = T.val.point w.val := congrArg Subtype.val h
        exact (activeFlag_point_of_pos _ _ z.property).symm.trans
          ((congrArg activeFlag h').trans (activeFlag_point_of_pos _ _ w.property))
      subst T
      exact congrArg (Sigma.mk S) ((isEmbedding_stratumCell S).injective h)
    · intro x
      let S : FlagsAt G n := ⟨activeFlag x.val,x.property⟩
      have hin : x ∈ range (stratumCell S) := by
        rw [range_stratumCell]
        simp only [mem_iInter, mem_ofPred_eq]
        exact fun F hF => (mem_activeFlag_iff x.val F).mp hF
      obtain ⟨z, hz⟩ := hin
      exact ⟨⟨S,z⟩,hz⟩
  let e := Equiv.ofBijective f hf
  have he : IsOpenMap e :=
    isOpenMap_sigma.mpr fun S => (isOpenEmbedding_stratumCell S).isOpenMap
  exact e.toHomeomorphOfContinuousOpen (continuous_sigma fun S => continuous_stratumCell S) he

@[simp] theorem stratumHomeomorph_apply (n : ℕ) (S : FlagsAt G n) (z : S.val.Interior) :
    stratumHomeomorph n ⟨S,z⟩ = stratumCell S z := rfl

end Flag
end Bost.Proper
