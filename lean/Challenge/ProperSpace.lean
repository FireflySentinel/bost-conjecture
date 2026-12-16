import Challenge.BottIdempotent

/-! # Models of the classifying space for proper actions -/

/-! ### `Bost/DL/Single.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

/-- The fixed points of the subgroup `H`. -/
abbrev Fixed (X : Type*) [MulAction G X] (H : Subgroup G) :=
  {x : X // ∀ g ∈ H, g • x = x}

end Bost.DL

end

/-! ### `Bost/Proper/Weak.lean` -/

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

theorem val_injective : Function.Injective (Simplex.val (G:=G)) :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg Simplex.mk h

variable {Y : Type*} [TopologicalSpace Y]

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

end Bost.Proper

end

/-! ### `Bost/Proper/Flag.lean` -/

noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

/-- A finite chain of nonempty finite subsets of `G`, a simplex of the nerve. -/
structure Flag (G : Type*) where
  sets : Finset (Finset G)
  inhabited : ∀ F ∈ sets, F.Nonempty
  chain : ∀ A ∈ sets, ∀ B ∈ sets, A ⊆ B ∨ B ⊆ A

namespace Flag

/-- The standard simplex whose vertices are the members of the chain. -/
abbrev Points (S : Flag G) := {x : ↥S.sets → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

end Flag

end Bost.Proper

end

/-! ### `Bost/Proper/Quotient.lean` -/

noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}
open Topology
namespace Flag
variable [Group G]

/-- The disjoint union of the simplices. -/
abbrev Pieces (G : Type*) := Σ S : Flag G, S.Points

end Flag

end Bost.Proper

end

/-! ### `Bost/Proper/Nerve.lean` -/

noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}
open Topology
namespace Flag

/-- Barycentric coordinates, extended by zero. -/
def coordinates (u : Pieces G) (F : Finset G) :=
  if h : F ∈ u.1.sets then u.2.val ⟨F,h⟩ else 0

/-- A face is glued by extending its ordinary simplex coordinates by zero. -/
def Nerve (G : Type*) := Quotient (Setoid.ker (coordinates (G:=G)))

instance : TopologicalSpace (Nerve G) := by unfold Nerve; infer_instance

/-- The projection of the disjoint union of the simplices to the nerve. -/
def glue : Pieces G → Nerve G := Quotient.mk _

end Flag

end Bost.Proper

end

/-! ### `Bost/Proper/Action.lean` -/

noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}
namespace Flag
variable [Group G] (g : G) (S : Flag G)

/-- Left translation of finite subsets. -/
def translate (g : G) := (Equiv.mulLeft g).finsetCongr

theorem mem_translate (F : Finset G) (x : G) :
    x ∈ translate g F ↔ g⁻¹*x ∈ F := Finset.mem_map_equiv

theorem card_translate (F : Finset G) : (translate g F).card = F.card := Finset.card_map _

theorem monotone_translate {F A : Finset G} (h : F ⊆ A) : translate g F ⊆ translate g A :=
  Finset.map_subset_map.mpr h

/-- Left translation of a chain. -/
def shift : Flag G where
  sets := S.sets.map (translate g).toEmbedding
  inhabited := by
    intro F hF
    obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hF
    exact Finset.card_pos.mp ((card_translate g A).symm ▸ (S.inhabited _ hA).card_pos)
  chain := by
    intro F hF B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hF
    obtain ⟨C,hC,rfl⟩ := Finset.mem_map.mp hB
    exact (S.chain _ hA _ hC).imp (monotone_translate g) (monotone_translate g)

def perm : ↥S.sets ≃ ↥(S.shift g).sets where
  toFun F := ⟨translate g F.val,Finset.mem_map.mpr ⟨F.val,F.property,rfl⟩⟩
  invFun F := ⟨(translate g).symm F.val,Finset.mem_map_equiv.mp F.property⟩
  left_inv F := Subtype.ext ((translate g).symm_apply_apply F.val)
  right_inv F := Subtype.ext ((translate g).apply_symm_apply F.val)

/-- Left translation of a simplex onto the simplex of the translated chain. -/
def move (z : S.Points) : (S.shift g).Points :=
  ⟨z.val ∘ (S.perm g).symm,fun _ => z.property.1 _,((S.perm g).symm.sum_comp z.val).trans z.property.2⟩

/-- Left translation on the disjoint union of the simplices. -/
def onPieces (u : Pieces G) : Pieces G := ⟨u.1.shift g,u.1.move g u.2⟩

theorem coordinates_shift (u : Pieces G) (F : Finset G) :
    coordinates (onPieces g u) (translate g F) = coordinates u F := by
  have eh : translate g F ∈ (u.1.shift g).sets ↔ F ∈ u.1.sets := by
    change translate g F ∈ u.1.sets.map (translate g).toEmbedding ↔ _
    rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  by_cases h : F ∈ u.1.sets
  · rw [coordinates,coordinates,dite_eq_left (show translate g F ∈ (onPieces g u).1.sets from eh.mpr h),
      dite_eq_left h]
    change u.2.val ((u.1.perm g).symm (u.1.perm g ⟨F,h⟩)) = _
    rw [Equiv.symm_apply_apply]
  rw [coordinates,coordinates,
    dite_eq_right (show translate g F ∉ (onPieces g u).1.sets from mt eh.mp h),dite_eq_right h]

theorem glue_eq {u v : Pieces G} : glue u = glue v ↔ coordinates u = coordinates v := Quotient.eq

theorem coordinates_move {u v : Pieces G} (h : coordinates u = coordinates v) :
    coordinates (onPieces g u) = coordinates (onPieces g v) := by
  funext F
  obtain ⟨A,rfl⟩ := (translate g).surjective F
  rw [coordinates_shift,coordinates_shift,h]

theorem translate_one (F : Finset G) : translate 1 F = F := by
  ext x
  rw [mem_translate,inv_one,one_mul]

theorem translate_mul (g h : G) (F : Finset G) : translate (g*h) F = translate g (translate h F) := by
  ext x
  rw [mem_translate,mem_translate,mem_translate,mul_inv_rev,mul_assoc]

/-- Left translation of the vertices of every simplex. -/
instance : MulAction G (Nerve G) where
  smul g := Quotient.map (onPieces g) fun _ _ h => coordinates_move g h
  one_smul x := by
    induction x using Quotient.inductionOn with
    | _ u =>
      refine glue_eq.mpr (funext fun F => ?_)
      have h := coordinates_shift 1 u F
      rwa [translate_one] at h
  mul_smul g h x := by
    induction x using Quotient.inductionOn with
    | _ u =>
      refine glue_eq.mpr (funext fun F => ?_)
      obtain ⟨A,rfl⟩ := (translate (g*h)).surjective F
      rw [coordinates_shift,translate_mul,coordinates_shift,coordinates_shift]

end Flag

end Bost.Proper

end
