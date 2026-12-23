module
public import Mathlib.CategoryTheory.Preadditive.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Bost.Criterion.Universal

variable {D : Type*} [Category D] [Preadditive D]
  {X A B J K Y X' A' B' J' K' Y' : D}
  (δ : X ⟶ B) (δ' : X' ⟶ B')
  (j : A ⟶ B) (j' : A' ⟶ B') [IsIso j] [IsIso j']
  (r : A ⟶ J) (r' : A' ⟶ J')
  (k : J ⟶ K) (k' : J' ⟶ K')
  (m : Y ⟶ K) (m' : Y' ⟶ K') [IsIso m] [IsIso m']
  (f : X ⟶ X') (a : A ⟶ A') (b : B ⟶ B') (q : J ⟶ J') (l : K ⟶ K') (g : Y ⟶ Y')

omit [Preadditive D] in
theorem meyerValue_naturality
    (hδ : δ≫b=f≫δ') (hj : a≫j'=j≫b) (hr : r≫q=a≫r') (hk : q≫k'=k≫l)
    (hm : m≫l=g≫m') :
    (δ≫inv j≫r≫k≫inv m)≫g=f≫(δ'≫inv j'≫r'≫k'≫inv m') := by
  have hmm : inv m≫g=l≫inv m' := by
    apply (cancel_mono m').mp
    rw [Category.assoc,← hm,IsIso.inv_hom_id_assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  have hjj : inv j≫a=b≫inv j' := by
    apply (cancel_mono j').mp
    rw [Category.assoc,hj,IsIso.inv_hom_id_assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  simp only [Category.assoc]
  rw [hmm,← Category.assoc k,← hk,Category.assoc,← Category.assoc r,hr,
    Category.assoc,← Category.assoc (inv j),hjj,Category.assoc,← Category.assoc δ,hδ,Category.assoc]


section Compact

variable {Q R : D} (i : J ⟶ A) (p : A ⟶ Q) (s : Q ⟶ A)
  (b : B ⟶ R) (e : Q ⟶ R) [IsIso e] (l : B ⟶ K)

theorem meyerValue_compact (hb : j≫b=p≫e) (hδ : δ≫b=0)
    (hk : i≫j≫l=k) (hr : r≫i+p≫s=𝟙 A) :
    δ≫inv j≫r≫k≫inv m=δ≫l≫inv m := by
  have hp : (δ≫inv j≫p)≫e=0 := by
    rw [Category.assoc,Category.assoc,hb.symm,IsIso.inv_hom_id_assoc,hδ]
  have hp' : δ≫inv j≫p=0 := (cancel_mono e).mp (hp.trans (by simp))
  have he : (δ≫inv j)≫(r≫i+p≫s)≫j≫l=δ≫l := by
    rw [hr,Category.id_comp,Category.assoc,IsIso.inv_hom_id_assoc]
  have h : δ≫inv j≫r≫k=δ≫l := by
    simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,hk] at he
    have h0 : δ≫inv j≫p≫s≫j≫l=0 := by
      calc
        _ = (δ≫inv j≫p)≫s≫j≫l := by simp only [Category.assoc]
        _ = _ := by rw [hp',zero_comp]
    simpa only [h0,add_zero] using he
  simpa only [Category.assoc] using congrArg (fun f : X ⟶ K => f≫inv m) h

end Compact

end Bost.Criterion.Universal
