module

public import Bost.CoefficientAssembly.Subgroup
public import Bost.CrossedProduct.Approximation

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator

namespace Bost.Proper

variable {G : Type*} [Group G] (H : Subgroup G)

def restrictSubgroup (x : Simplex G) (hx : x.val.val.support ⊆ (H : Set G)) : Simplex H := by
  let f : H → ℝ := x.val.val ∘ H.subtype
  have hf : f.support.Finite := x.val.finite_supp.preimage H.subtype_injective.injOn
  have h : EFin.extendFun H f = x.val.val := by
    funext g
    by_cases hg : g ∈ H
    · exact EFin.extendFun_coe H f ⟨g, hg⟩
    · exact (EFin.extendFun_out H f hg).trans (by
        by_contra! he
        exact hg (hx (Function.mem_support.mpr he.symm)))
  exact ⟨⟨f, fun g => x.val.nonneg g, hf, by rw [← EFin.extendFun_sum H hf, h, x.val.sum_eq]⟩⟩

@[simp] theorem embedSubgroup_restrict (x : Simplex G) (hx : x.val.val.support ⊆ (H : Set G)) :
    embedSubgroup H (restrictSubgroup H x hx) = x := by
  apply val_injective
  ext g
  change EFin.extendFun H (x.val.val ∘ H.subtype) g = x.val.val g
  by_cases hg : g ∈ H
  · exact EFin.extendFun_coe H _ ⟨g, hg⟩
  · exact (EFin.extendFun_out H _ hg).trans (by
      by_contra! hn
      exact hg (hx (Function.mem_support.mpr hn.symm)))

theorem embedSubgroup_injective : Function.Injective (embedSubgroup H) := by
  intro x y h
  apply val_injective
  ext g
  have he := congrArg (fun w : Simplex G => w.val.val (g : G)) h
  simpa only [show ∀ w : Simplex H, (embedSubgroup H w).val.val (g : G) = w.val.val g
    from fun _ => EFin.extendFun_coe H _ g] using he

theorem continuous_restrictSubgroup {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {f : Z → Simplex G} (hf : Continuous f)
    (hs : ∀ z, (f z).val.val.support ⊆ (H : Set G)) :
    Continuous fun z => restrictSubgroup H (f z) (hs z) := by
  obtain ⟨F, hF⟩ := continuous_support_bounded hf
  let F' := (F.finite_toSet.preimage H.subtype_injective.injOn).toFinset
  refine through_face (f := fun z => (restrictSubgroup H (f z) (hs z)).val) ?_ F' ?_
  · apply EFin.continuous_mk'
    intro g
    exact EFin.continuous_apply' (cont_val.comp hf) (g : G)
  · intro z g hg
    change g ∈ F'
    rw [Set.Finite.mem_toFinset]
    exact hF z hg

end Bost.Proper

namespace Bost.CoefficientAssembly

open CrossedProduct TopK

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G] [NormedRing A]
  [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {E : Set Z} [CompactSpace E]
  {p : Z → Matrix ι ι (CrossedProduct α)}

theorem exists_positionedApproximation (hp : Continuous p) (hi : ∀ z, p z * p z = p z)
    (x : E → ι → Proper.Simplex G) (hx : Continuous x)
    (hctrl : ∀ (z : E) i j g, p z.val i j g ≠ 0 → x z i = g • x z j) :
    ∃ (d : ExponentialApproximation α p E)
      (q : C(E, CrossedPositioned (α.restrict d.subgroup.subtype)
        (Proper.Simplex d.subgroup) ι)),
      ∀ z, (q z).val.2.val = d.family z.val ∧
        (∀ i, Proper.embedSubgroup d.subgroup ((q z).val.1 i) = x z i) ∧
        includeMatrix α d.subgroup (q z).val.2.val = p z.val := by
  obtain ⟨d, hd⟩ := exists_exponentialApproximation_of_positions hp hi E x hx hctrl
  let y (z : E) (i : ι) := Proper.restrictSubgroup d.subgroup (x z i) (hd z i)
  have hy : Continuous y := continuous_pi fun i => Proper.continuous_restrictSubgroup _
    ((continuous_apply i).comp hx) (fun z => hd z i)
  have hyy (z : E) (i : ι) : Proper.embedSubgroup d.subgroup (y z i) = x z i :=
    Proper.embedSubgroup_restrict d.subgroup _ _
  have hcy (z : E) : d.family z.val ∈ crossedEndomorphisms (α.restrict d.subgroup.subtype) (y z) := by
    apply (mem_crossedEndomorphisms _ _).mpr
    intro i j g hg
    apply Proper.embedSubgroup_injective d.subgroup
    rw [Proper.embedSubgroup_smul, hyy, hyy]
    apply hctrl z i j g.val
    rwa [← d.family_apply_of_mem z.property i j g]
  let q : C(E, CrossedPositioned (α.restrict d.subgroup.subtype) (Proper.Simplex d.subgroup) ι) :=
    ⟨fun z => ⟨(y z, ⟨d.family z.val, d.idempotent_family z.val⟩), hcy z⟩,
      (hy.prodMk ((d.continuous_family.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  refine ⟨d, q, fun z => ⟨rfl, hyy z, ?_⟩⟩
  exact (d.finish z.val).symm.trans (d.fixed z.val z.property 1)

end Bost.CoefficientAssembly
