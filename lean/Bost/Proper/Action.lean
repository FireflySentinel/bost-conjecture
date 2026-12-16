import Bost.Proper.Nerve

/-! # Left translation of the flags and of their simplices -/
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

theorem coef_shift (z : S.Points) (F : Finset G) :
    (S.shift g).coef (S.move g z) (translate g F) = S.coef z F := by
  have eh : translate g F ∈ (S.shift g).sets ↔ F ∈ S.sets := by
    change translate g F ∈ S.sets.map (translate g).toEmbedding ↔ _
    rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  by_cases h : F ∈ S.sets
  · rw [coef,dite_eq_left (eh.mpr h),coef,dite_eq_left h,card_translate]
    change z.val ((S.perm g).symm (S.perm g ⟨F,h⟩)) / _ = _
    rw [Equiv.symm_apply_apply]
  rw [coef,dite_eq_right (mt eh.mp h),coef,dite_eq_right h]

theorem point_shift (z : S.Points) : (S.shift g).point (S.move g z) = g • S.point z := by
  apply val_injective
  apply EFin.ext
  intro x
  rw [val_smul,EFin.smul_apply]
  change ((S.shift g).layers (S.move g z)).profile x = (S.layers z).profile (g⁻¹*x)
  rw [profile,profile]
  change ∑ F ∈ S.sets.map (translate g).toEmbedding, _ = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro F _
  simp only [Equiv.toEmbedding_apply,mem_translate,coef_shift]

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

theorem smul_glue (u : Pieces G) : g • glue u = glue (onPieces g u) := rfl

theorem realization_smul (x : Nerve G) : realization (g • x) = g • realization x := by
  induction x using Quotient.inductionOn with
  | _ u => exact u.1.point_shift g u.2

instance : ContinuousConstSMul G (Nerve G) :=
  ⟨fun g => (realization.symm.continuous.comp (realization.continuous.const_smul g)).congr fun x =>
    (Homeomorph.symm_apply_eq _).mpr (realization_smul g x).symm⟩

end Flag
end Bost.Proper
