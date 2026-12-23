module

public import Bost.CoefficientAssembly.CrossedPointed
public import Bost.CrossedProduct.Subgroup
public import Bost.Subsimplex

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.Proper
variable {G : Type*} [Group G] (H : Subgroup G)

def embedSubgroup (x : Simplex H) : Simplex G := ⟨EFin.embed H x.val⟩

theorem embedSubgroup_smul (g : H) (x : Simplex H) :
    embedSubgroup H (g • x) = (g : G) • embedSubgroup H x :=
  val_injective (EFin.embed_smul H g x.val)

theorem continuous_embedSubgroup : Continuous (embedSubgroup H) := by
  apply continuous_from.mpr
  intro F
  refine through_face ?_ (F.image H.subtype) ?_
  · apply EFin.continuous_mk'
    intro g
    by_cases hg : g ∈ H
    · change Continuous fun x : Face F => EFin.extendFun H x.val.val g
      simpa only [show ∀ x : Face F, EFin.extendFun H x.val.val g = x.val.val ⟨g,hg⟩
        from fun _ => EFin.extendFun_coe _ _ ⟨g,hg⟩]
        using (EFin.continuous_apply' (continuous_subtype_val : Continuous
          (Subtype.val : Face F → EFin H)) (⟨g,hg⟩ : H))
    · exact continuous_const.congr fun x => (EFin.extendFun_out H x.val.val hg).symm
  · intro x g hg
    change g ∈ (EFin.extendFun H x.val.val).support at hg
    rw [EFin.extendFun_supp] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    exact Finset.mem_image.mpr ⟨h,x.property hh,rfl⟩

end Bost.Proper

namespace Bost.CoefficientAssembly
open CrossedProduct TopK
variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra 𝕜 A]
variable [CompleteSpace A] {α : IsometricAction 𝕜 G A}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (α) (H : Subgroup G)

def continuousSubgroupInclusion :
    CrossedProduct (α.restrict H.subtype) →A[𝕜] CrossedProduct α :=
  ⟨subgroupInclusion α H, (isometry_mapDomain H.subtype H.subtype_injective).continuous⟩

def extendPositioned (p : CrossedPositioned (α.restrict H.subtype) (Proper.Simplex H) (ι ⊕ ι)) :
    CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι) :=
  ⟨(Proper.embedSubgroup H ∘ p.val.1, onProj (continuousSubgroupInclusion α H) p.val.2),
    (mem_crossedEndomorphisms _ _).mpr (fun i j g hg => by
      have hn : g ∈ H.subtype.range := by
        by_contra hn
        exact hg (mapDomain_apply_of_notMem _ H.subtype_injective _ hn)
      obtain ⟨h, rfl⟩ := hn
      have hne : p.val.2.val i j h ≠ 0 := by
        intro hh
        exact hg ((mapDomain_apply H.subtype H.subtype_injective _ h).trans hh)
      change Proper.embedSubgroup H (p.val.1 i) = (h : G) • Proper.embedSubgroup H (p.val.1 j)
      rw [(mem_crossedEndomorphisms _ _).mp p.property i j h hne, Proper.embedSubgroup_smul])⟩

theorem continuous_extendPositioned : Continuous (extendPositioned (ι := ι) α H) := by
  apply Continuous.subtype_mk
  exact (continuous_pi fun i => (Proper.continuous_embedSubgroup H).comp
    ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))).prodMk
    ((onProj_continuous (continuousSubgroupInclusion α H)).comp
      (continuous_snd.comp continuous_subtype_val))

def extendCrossedProj (p : CrossedProjections (α.restrict H.subtype) (Proper.Simplex H) ι) :
    CrossedProjections α (Proper.Simplex G) ι :=
  Quotient.liftOn p (fun r => Quotient.mk _ (extendPositioned α H r)) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    apply Quotient.sound
    right
    change onProj (continuousSubgroupInclusion α H) p.val.2 = _ ∧
      onProj (continuousSubgroupInclusion α H) q.val.2 = _
    rw [hp, hq, onProj_ref]
    exact ⟨rfl,rfl⟩

theorem continuous_extendCrossedProj : Continuous (extendCrossedProj (ι := ι) α H) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp (continuous_extendPositioned α H))

theorem extendCrossedProj_base (x : Proper.Simplex H) (y : Proper.Simplex G) :
    extendCrossedProj (ι := ι) α H (crossedBasepoint x) = crossedBasepoint y :=
  crossedMk_eq_basepoint y _ (onProj_ref (continuousSubgroupInclusion α H))

theorem crossedUnposition_extend
    (p : CrossedProjections (α.restrict H.subtype) (Proper.Simplex H) ι) :
    crossedUnposition (extendCrossedProj α H p) =
      onProj (continuousSubgroupInclusion α H) (crossedUnposition p) := by
  induction p using Quotient.inductionOn with
  | _ p => rfl

end Bost.CoefficientAssembly
