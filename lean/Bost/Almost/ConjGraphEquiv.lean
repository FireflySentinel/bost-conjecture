module

public import Bost.Almost.GraphShiftEquiv
public import Bost.Lafforgue.Banach.Conj

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap

namespace Bost.Lafforgue

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (D : Submodule ℂ (X × X)) (E : Submodule ℂ (Y × Y))
  (e : X ≃L[ℂ] Conj Y)
  (h : ∀ x y : X, (Conj.ofConj (e x),Conj.ofConj (e y)) ∈ E ↔ (x,y) ∈ D)

def conjugateGraphRaw (x : D) : E :=
  ⟨(Conj.ofConj (e x.val.1),Conj.ofConj (e x.val.2)),(h _ _).mpr x.property⟩

def conjugateGraphMap : D →L[ℂ] Conj E where
  toFun x := Conj.toConj (conjugateGraphRaw D E e h x)
  map_add' a b := by
    rw [← Conj.toConj_add]
    apply congrArg (Conj.toConj (V:=E))
    apply Subtype.ext
    apply Prod.ext
    · change Conj.ofConj (e (a.val.1+b.val.1))=Conj.ofConj (e a.val.1)+Conj.ofConj (e b.val.1)
      rw [map_add,Conj.ofConj_add]
    · change Conj.ofConj (e (a.val.2+b.val.2))=Conj.ofConj (e a.val.2)+Conj.ofConj (e b.val.2)
      rw [map_add,Conj.ofConj_add]
  map_smul' r x := by
    change Conj.toConj (conjugateGraphRaw D E e h (r • x)) = Conj.toConj ((starRingEnd ℂ) r • conjugateGraphRaw D E e h x)
    apply congrArg (Conj.toConj (V:=E))
    apply Subtype.ext
    apply Prod.ext
    · change Conj.ofConj (e (r • x.val.1))=(starRingEnd ℂ) r • Conj.ofConj (e x.val.1)
      rw [map_smul,Conj.ofConj_smul]
    · change Conj.ofConj (e (r • x.val.2))=(starRingEnd ℂ) r • Conj.ofConj (e x.val.2)
      rw [map_smul,Conj.ofConj_smul]
  cont := by
    apply Conj.continuous_toConj.comp
    apply Continuous.subtype_mk
    exact (Conj.continuous_ofConj.comp (e.continuous.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (Conj.continuous_ofConj.comp (e.continuous.comp (continuous_snd.comp continuous_subtype_val)))

include h in
theorem conjugateGraphMap_mem (x : E) : (e.symm (Conj.toConj x.val.1),e.symm (Conj.toConj x.val.2)) ∈ D := by
  apply (h _ _).mp
  rw [e.apply_symm_apply,e.apply_symm_apply,Conj.ofConj_toConj,Conj.ofConj_toConj]
  exact x.property

def conjugateGraphInverse : Conj E →L[ℂ] D where
  toFun x := ⟨(e.symm (Conj.toConj (Conj.ofConj x).val.1),e.symm (Conj.toConj (Conj.ofConj x).val.2)),conjugateGraphMap_mem D E e h (Conj.ofConj x)⟩
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · change e.symm (Conj.toConj ((Conj.ofConj a).val.1+(Conj.ofConj b).val.1)) = e.symm (Conj.toConj (Conj.ofConj a).val.1)+e.symm (Conj.toConj (Conj.ofConj b).val.1)
      rw [Conj.toConj_add,map_add]
    · change e.symm (Conj.toConj ((Conj.ofConj a).val.2+(Conj.ofConj b).val.2)) = e.symm (Conj.toConj (Conj.ofConj a).val.2)+e.symm (Conj.toConj (Conj.ofConj b).val.2)
      rw [Conj.toConj_add,map_add]
  map_smul' r x := by
    apply Subtype.ext
    apply Prod.ext
    · change e.symm (Conj.toConj ((starRingEnd ℂ) r • (Conj.ofConj x).val.1))=r • e.symm (Conj.toConj (Conj.ofConj x).val.1)
      rw [Conj.toConj_smul,map_smul,RCLike.conj_conj]
    · change e.symm (Conj.toConj ((starRingEnd ℂ) r • (Conj.ofConj x).val.2))=r • e.symm (Conj.toConj (Conj.ofConj x).val.2)
      rw [Conj.toConj_smul,map_smul,RCLike.conj_conj]
  cont := by
    apply Continuous.subtype_mk
    exact (e.symm.continuous.comp (Conj.continuous_toConj.comp (continuous_fst.comp (continuous_subtype_val.comp Conj.continuous_ofConj)))).prodMk
      (e.symm.continuous.comp (Conj.continuous_toConj.comp (continuous_snd.comp (continuous_subtype_val.comp Conj.continuous_ofConj))))

def conjugateGraphEquiv : D ≃L[ℂ] Conj E :=
  ContinuousLinearEquiv.equivOfInverse (conjugateGraphMap D E e h) (conjugateGraphInverse D E e h)
    (fun x => Subtype.ext (Prod.ext (e.symm_apply_apply x.val.1) (e.symm_apply_apply x.val.2)))
    (fun x => congrArg Conj.toConj (Subtype.ext (Prod.ext
      (congrArg Conj.ofConj (e.apply_symm_apply (Conj.toConj (Conj.ofConj x).val.1)))
      (congrArg Conj.ofConj (e.apply_symm_apply (Conj.toConj (Conj.ofConj x).val.2))))))

end Bost.Lafforgue
