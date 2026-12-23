module

public import Bost.KK.Coproduct.Cycle
public import Bost.KK.Gluing.CycleMap

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact Gluing

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)


variable {Z : Obj.{u} 𝕜 G} [Fact (IsCStar 𝕜 Z.alg.carrier)] (d : ∀ i, (X i).Cycle Z)
  {f : EquivHom Y Z} (L : ∀ i, CycleMap f (c i) (d i))
local notation "N" => carriers d
local notation "V" => moduleSum N
local notation "D" => equivariant (modules d)
local notation "P" => pre (carriers c) (Fact.out : IsCStar 𝕜 Y.alg.carrier)
local notation "Q₂" => pre N (Fact.out : IsCStar 𝕜 Z.alg.carrier)
local notation "M" => carriers c
local notation "H" => moduleSum M
local notation "W" => equivariant (modules c)

def finiteMap : FiniteVectors M →ₗ[𝕜] FiniteVectors N :=
  DFinsupp.mapRange.linearMap fun i => (L i).map.toLinearMap

omit [Countable ι] [Fact (IsCStar 𝕜 Y.alg.carrier)] [Fact (IsCStar 𝕜 Z.alg.carrier)] in
theorem finiteMap_apply (x : FiniteVectors M) (i : ι) :
    finiteMap c d L x i = (L i).map (x i) := rfl

omit [Countable ι] [Fact (IsCStar 𝕜 Y.alg.carrier)] [Fact (IsCStar 𝕜 Z.alg.carrier)] in
theorem finiteMap_inner (x y : FiniteVectors M) :
    pair N (finiteMap c d L x) (finiteMap c d L y) = f.toHom (pair M x y) := by
  let s := y.support ∪ (finiteMap c d L y).support
  rw [pair_sum M x y s Finset.subset_union_left, pair_sum N _ _ s Finset.subset_union_right, map_sum]
  exact Finset.sum_congr rfl fun i _ => (L i).inner (x i) (y i)

omit [Countable ι] in
theorem finiteMap_bound (x : FiniteVectors M) :
    ‖(Q₂).embed (finiteMap c d L x)‖ ≤ 1 * ‖(P).embed x‖ := by
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [(Q₂).norm_embed_sq, (P).norm_embed_sq]
  change ‖pair N (finiteMap c d L x) (finiteMap c d L x)‖ ≤ ‖pair M x x‖
  rw [finiteMap_inner]
  exact f.norm_le _

def summed : (H).V →L[𝕜] (V).V :=
  ((Q₂).embed.comp (finiteMap c d L)).extendOfNorm (P).embed

omit [Countable ι] in
theorem summed_embed (x : FiniteVectors M) :
    summed c d L ((P).embed x) = (Q₂).embed (finiteMap c d L x) :=
  LinearMap.extendOfNorm_eq (f := (Q₂).embed.comp (finiteMap c d L)) (P).denseRange_embed
    ⟨1, finiteMap_bound c d L⟩ x

omit [Countable ι] in
theorem summed_inj (i : ι) (x : ((M) i).V) :
    summed c d L (inj M i x) = inj N i ((L i).map x) := by
  rw [inj_apply, inj_apply, summed_embed]
  apply congrArg (Q₂).embed
  apply DFinsupp.ext
  intro j
  rw [finiteMap_apply]
  by_cases e : j = i
  · subst j
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne e, DFinsupp.single_eq_of_ne e, map_zero]

omit [Countable ι] in
theorem summed_inner (x y : (H).V) :
    (V).inner (summed c d L x) (summed c d L y) = f.toHom ((H).inner x y) := by
  have hd := (P).denseRange_embed.prodMap (P).denseRange_embed
  have hf : Continuous f.toHom := by
    suffices LipschitzWith 1 f.toHom from this.continuous
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact f.norm_le _
  refine isClosed_property hd (isClosed_eq
    ((Q₂).continuous_inner.comp ((summed c d L).continuous.prodMap (summed c d L).continuous))
    (hf.comp (P).continuous_inner)) ?_ (x,y)
  rintro ⟨a,b⟩
  change (V).inner (summed c d L ((P).embed a)) (summed c d L ((P).embed b)) =
    f.toHom ((H).inner ((P).embed a) ((P).embed b))
  rw [summed_embed, summed_embed, (P).inner_embed, (Q₂).inner_embed]
  exact finiteMap_inner c d L a b

omit [Countable ι] in
theorem summed_dense (h : ∀ i, Function.Surjective (L i).map) : DenseRange (summed c d L) := by
  let R := LinearMap.range (summed c d L).toLinearMap
  change ∀ y, y ∈ R.topologicalClosure
  refine induction N (Q := fun y => y ∈ R.topologicalClosure) R.isClosed_topologicalClosure
    R.topologicalClosure.zero_mem (fun _ _ => R.topologicalClosure.add_mem) ?_
  intro i y
  obtain ⟨x,rfl⟩ := h i y
  exact R.le_topologicalClosure ⟨inj M i x, summed_inj c d L i x⟩

end Bost.KK.Coproduct
