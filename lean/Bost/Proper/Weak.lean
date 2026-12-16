import Bost.DL.Fixed

/-! # The infinite simplex with the weak topology on its finite faces -/
noncomputable section
open scoped unitInterval Topology Classical
open Topology Filter
namespace Bost.Proper
variable {G : Type*} [Group G]

/-- The infinite simplex with vertex set `G`, in the weak topology. -/
structure Simplex (G : Type*) [Group G] where
  val : EFin G

/-- The face spanned by the finite set `F`. -/
abbrev Face (F : Finset G) := {p : EFin G // p.val.support ⊆ (F : Set G)}

/-- The inclusions of the finite faces. -/
def realize (u : Σ F : Finset G, Face F) : Simplex G := ⟨u.2.val⟩

/-- The weak topology defined by the finite faces. -/
instance : TopologicalSpace (Simplex G) :=
  TopologicalSpace.coinduced realize inferInstance

theorem realizes : IsQuotientMap (realize (G:=G)) := by
  refine ⟨⟨rfl⟩,?_⟩
  rintro ⟨x⟩
  exact ⟨⟨x.finite_supp.toFinset,⟨x,fun g hg => (Set.Finite.mem_toFinset _).mpr hg⟩⟩,rfl⟩

theorem continuous_from {Y : Type*} [TopologicalSpace Y] {f : Simplex G → Y} :
    Continuous f ↔ ∀ F : Finset G, Continuous fun u : Face F => f ⟨u.val⟩ :=
  realizes.continuous_iff.trans continuous_sigma_iff

theorem cont_val : Continuous (Simplex.val (G:=G)) :=
  continuous_from.mpr fun _ => continuous_subtype_val

theorem val_injective : Function.Injective (Simplex.val (G:=G)) :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg Simplex.mk h

instance : T2Space (Simplex G) :=
  T2Space.of_injective_continuous (f:=fun x : Simplex G => x.val.val)
    (fun _ _ h => val_injective (Subtype.ext h)) (continuous_subtype_val.comp cont_val)

variable {Y : Type*} [TopologicalSpace Y]

theorem through_face {f : Y → EFin G} (hf : Continuous f) (F : Finset G)
    (hs : ∀ y, (f y).val.support ⊆ (F : Set G)) :
    Continuous fun y => (⟨f y⟩ : Simplex G) :=
  realizes.continuous.comp (continuous_sigmaMk.comp (hf.subtype_mk hs))

theorem prod_sigma {J : Type*} {A : J → Type*} [∀ i, TopologicalSpace (A i)]
    {Z : Type*} [TopologicalSpace Z] {f : Y × (Σ i, A i) → Z}
    (hf : ∀ i, Continuous fun x : Y × A i => f (x.1,⟨i,x.2⟩)) :
    Continuous f := by
  have hh : Continuous fun p : Σ i, A i × Y => f (p.2.2,⟨p.1,p.2.1⟩) :=
    continuous_sigma fun i => (hf i).comp continuous_swap
  exact hh.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

instance : MulAction G (Simplex G) where
  smul g x := ⟨g • x.val⟩
  one_smul x := val_injective (one_smul G x.val)
  mul_smul g h x := val_injective (mul_smul g h x.val)

@[simp] theorem val_smul (g : G) (x : Simplex G) : (g • x).val = g • x.val := rfl

instance : ContinuousConstSMul G (Simplex G) := by
  constructor
  intro g
  apply continuous_from.mpr
  intro F
  apply through_face (EFin.continuous_smul' continuous_subtype_val g) (F.image (g * ·))
  intro y h hh
  exact Finset.mem_image.mpr ⟨g⁻¹*h,y.property hh,mul_inv_cancel_left _ _⟩

end Bost.Proper
