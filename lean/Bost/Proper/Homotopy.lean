import Bost.Proper.Trim

/-! # The weak and norm topologies give equivariantly homotopy equivalent models -/
noncomputable section
open scoped unitInterval Topology Classical
open Topology Filter
namespace Bost.Proper
variable {G : Type*} [Group G]
open EFin

def weakPath (s : I) (x : Simplex G) : Simplex G :=
  ⟨mix s x.val (narrow x.val).val⟩

theorem cont_weakPath : Continuous fun z : I × Simplex G => weakPath z.1 z.2 := by
  apply realizes.continuous_lift_prod_right
  apply prod_sigma
  intro F
  have hp : Continuous fun z : I × Face F => z.2.val := continuous_snd.subtype_val
  exact through_face (continuous_mix continuous_fst hp (cont_val.comp (cont_narrow.comp hp))) F
    (fun ⟨s,x⟩ => (support_mix_subset _ _ _).trans (Set.union_subset x.property
      ((narrow_subset _).trans ((core_subset _).trans x.property))))

theorem weakPath_smul (s : I) (g : G) (x : Simplex G) :
    weakPath s (g • x) = g • weakPath s x := by
  apply val_injective
  simp only [weakPath,smul_mix,val_smul,narrow_smul]

@[simp] theorem weakPath_start (x : Simplex G) : weakPath 0 x = x :=
  val_injective (mix_zero _ _)
@[simp] theorem weakPath_finish (x : Simplex G) : weakPath 1 x = narrow x.val :=
  val_injective (mix_one _ _)

def normPath (s : I) (x : EFin G) : EFin G := mix s x (narrow x).val

theorem cont_normPath : Continuous fun z : I × EFin G => normPath z.1 z.2 :=
  continuous_mix continuous_fst continuous_snd (cont_val.comp (cont_narrow.comp continuous_snd))

theorem normPath_smul (s : I) (g : G) (x : EFin G) :
    normPath s (g • x) = g • normPath s x := by
  simp only [normPath,smul_mix,val_smul,narrow_smul]

@[simp] theorem normPath_start (x : EFin G) : normPath 0 x = x := mix_zero _ _
@[simp] theorem normPath_finish (x : EFin G) : normPath 1 x = (narrow x).val := mix_one _ _

def straight (s : I) (y x : Simplex G) : Simplex G := ⟨mix s x.val y.val⟩

theorem cont_straight (y : Simplex G) : Continuous fun z : I × Simplex G => straight z.1 y z.2 := by
  apply realizes.continuous_lift_prod_right
  apply prod_sigma
  intro F
  have hp : Continuous fun z : I × Face F => z.2.val := continuous_snd.subtype_val
  refine through_face (continuous_mix continuous_fst hp (continuous_const (y:=y.val)))
    (F ∪ y.val.finite_supp.toFinset) ?_
  rintro ⟨s,x⟩
  rw [Finset.coe_union,Set.Finite.coe_toFinset]
  exact (support_mix_subset _ _ _).trans (Set.union_subset_union x.property (Set.Subset.refl _))

variable (H : Subgroup G)
abbrev Fixed := {x : Simplex G // ∀ g ∈ H, g • x = x}

theorem empty_fixed [Infinite H] : IsEmpty (Fixed H) :=
  ⟨fun x => (EFin.empty_fixed H).false ⟨x.val.val,fun g hg => congrArg Simplex.val (x.property g hg)⟩⟩

def center [Finite H] : Fixed H :=
  ⟨⟨(EFin.center H).val⟩,fun g hg => val_injective ((EFin.center H).property g hg)⟩

theorem contractible_fixed [Finite H] : ContractibleSpace (Fixed H) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨center H,⟨{
    toFun := fun z => ⟨straight z.1 (center H).val z.2.val, fun g hg => by
      apply val_injective
      change g • mix _ _ _ = mix _ _ _
      rw [smul_mix,← val_smul,← val_smul,z.2.property g hg,(center H).property g hg]⟩
    continuous_toFun := ((cont_straight _).comp
      (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _
    map_zero_left := fun x => Subtype.ext (val_injective (mix_zero _ _))
    map_one_left := fun x => Subtype.ext (val_injective (mix_one _ _))
  }⟩⟩

end Bost.Proper
