module

public import Bost.MeyerNest.KKCone.Paths

@[expose] public section

noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK Statement Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    {X Y Z : Obj.{u} 𝕜 G} (f : EquivHom X Y)


def embed : EquivHom Y.susp (obj (proj f)) :=
  intoCone (proj f) (incl f) (fun _ => EquivHom.zero Y.susp X)
    (fun _ => continuous_const) (fun _ => rfl) (fun _ => rfl)

theorem proj_embed (a : Y.susp.alg.carrier) :
    (proj (proj f)).toHom ((embed f).toHom a) = (incl f).toHom a := rfl

theorem eval_embed (a : Y.susp.alg.carrier) (t : I) :
    (eval (proj f) t).toHom ((embed f).toHom a) = 0 := rfl

def cut : ℝ → I := Set.projIcc 0 1 zero_le_one

@[fun_prop] theorem cut_continuous : Continuous cut := continuous_projIcc

@[simp] theorem cut_coe (x : I) : cut x = x := Set.projIcc_val _ x

@[simp] theorem cut_zero : cut 0 = 0 := cut_coe 0
@[simp] theorem cut_one : cut 1 = 1 := cut_coe 1

def curve (r : ℝ) : EquivHom (obj (proj f)) Y :=
  if r ≤ 1 then (proj (proj f)).comp (eval f (cut r))
  else (eval (proj f) (cut (2 - r))).comp f

variable (p : (obj (proj f)).alg.carrier)

theorem curve_early (r : ℝ) (hr : r ≤ 1) :
    (curve f r).toHom p = (eval f (cut r)).toHom ((proj (proj f)).toHom p) := by
  rw [curve, ite_eq_left hr]
  rfl

theorem curve_late (r : ℝ) (hr : 1 ≤ r) :
    (curve f r).toHom p = f.toHom ((eval (proj f) (cut (2 - r))).toHom p) := by
  rcases hr.eq_or_lt with he | hl
  · subst r
    rw [curve_early f p 1 le_rfl, cut_one, eval_one, show (2:ℝ) - 1 = 1 by norm_num, cut_one, eval_one]
  rw [curve, ite_eq_right hl.not_ge]
  rfl

theorem curve_continuous : Continuous fun r => (curve f r).toHom p := by
  have hf := AddMonoidHomClass.continuous_of_bound f.toHom 1 fun a => by simpa using f.norm_le a
  simp only [curve, apply_ite (fun m : EquivHom (obj (proj f)) Y => m.toHom p)]
  exact Continuous.if_le ((eval_continuous f _).comp cut_continuous)
    (hf.comp ((eval_continuous (proj f) p).comp (cut_continuous.comp
      (continuous_const.sub continuous_id)))) continuous_id continuous_const (fun r h =>
        (curve_early f p r h.le).symm.trans (curve_late f p r h.ge))

@[simp] theorem curve_zero : (curve f 0).toHom p = 0 := by
  rw [curve_early f p _ zero_le_one, cut_zero, eval_zero]

@[simp] theorem curve_two : (curve f 2).toHom p = 0 := by
  rw [curve_late f p _ (by norm_num), sub_self, cut_zero, eval_zero, map_zero]

def retract : EquivHom (obj (proj f)) Y.susp :=
  into (fun t => curve f (2 * (t : ℝ)))
    (fun p => (curve_continuous f p).comp (continuous_const.mul continuous_subtype_val))
    (fun p => by simp) (fun p => by simp)

theorem atTime_retract (t : I) : (atTime Y t).toHom ((retract f).toHom p) =
    (curve f (2 * (t : ℝ))).toHom p := by rw [retract, atTime_into]

def partialPath (s : I) : EquivHom (obj (proj f)) (obj f) :=
  intoCone f (eval (proj f) (unitInterval.symm s)) (fun t => curve f ((1 + (s : ℝ)) * (t : ℝ)))
    (fun p => (curve_continuous f p).comp (continuous_const.mul continuous_subtype_val))
    (fun p => by simp)
    (fun p => by
      simp only [show ((1 : I) : ℝ) = 1 from rfl, mul_one]
      rw [curve_late f p _ (by linarith [s.2.1]),
        show (2:ℝ) - (1 + s) = (unitInterval.symm s : ℝ) by rw [coe_symm_eq]; ring, cut_coe])

def contract (s : I) : EquivHom (obj (proj f)) (obj (proj f)) :=
  intoCone (proj f) (partialPath f s) (fun t => eval (proj f) (unitInterval.symm s * t))
    (fun p => (eval_continuous (proj f) p).comp (continuous_const.mul continuous_id))
    (fun p => by simp) (fun _ => by rw [mul_one]; rfl)

theorem contract_continuous : Continuous fun s => (contract f s).toHom p := by
  apply continuous_intoCone
  · apply continuous_intoCone
    · exact (eval_continuous (proj f) p).comp continuous_symm
    · exact (curve_continuous f p).comp
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))
  · exact (eval_continuous (proj f) p).comp ((continuous_symm.comp continuous_fst).mul continuous_snd)

theorem contract_zero : (contract f 0).toHom p = p := by
  apply ext_obj
  · apply ext_obj
    · change (eval (proj f) (unitInterval.symm 0)).toHom p = _
      rw [symm_zero, eval_one]
    · intro t
      change (curve f ((1 + ((0 : I) : ℝ)) * (t : ℝ))).toHom p = _
      rw [show ((0 : I) : ℝ) = 0 from rfl, add_zero, one_mul, curve_early f p _ t.2.2, cut_coe]
  · intro t
    change (eval (proj f) (unitInterval.symm 0 * t)).toHom p = _
    rw [symm_zero, one_mul]

theorem contract_one : (contract f 1).toHom p = (embed f).toHom ((retract f).toHom p) := by
  apply ext_obj
  · rw [proj_embed]
    apply ext_obj
    · change (eval (proj f) (unitInterval.symm 1)).toHom p = _
      rw [symm_one, eval_zero, proj_incl]
    · intro t
      change (curve f ((1 + ((1 : I) : ℝ)) * (t : ℝ))).toHom p = _
      rw [eval_incl, atTime_retract, show 1 + ((1 : I) : ℝ) = 2 by norm_num]
  · intro t
    change (eval (proj f) (unitInterval.symm 1 * t)).toHom p = _
    rw [symm_one, zero_mul, eval_zero, eval_embed]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem retract_embed : ofHom (retract f) ≫ ofHom (embed f) = 𝟙 (obj (proj f)) := by
  rw [← ofHom_comp]
  exact (homotopic (contract f) (contract_continuous f) (p := EquivHom.id _)
    (q := (retract f).comp (embed f)) (contract_zero f) (contract_one f)).symm

theorem cut_front (t : I) : cut (2 * (t : ℝ)) = front t :=
  Subtype.ext (max_eq_right (le_min zero_le_one (mul_nonneg (by norm_num) t.2.1)))

theorem cut_back (t : I) : cut (2 - 2 * (t : ℝ)) = back t := by
  rw [show (2:ℝ) - 2*t = 2 * (unitInterval.symm t : ℝ) by rw [coe_symm_eq]; ring, cut_front]
  rfl

theorem embed_retract : ofHom (embed f) ≫ ofHom (retract f) = 𝟙 Y.susp := by
  rw [← ofHom_comp]
  apply homotopic_reparam Y ⟨front, continuous_front⟩ (ContinuousMap.id I)
    (.inl front_zero) (.inr front_one) front_zero.symm front_one.symm
    ((embed f).comp (retract f)) (EquivHom.id _)
  · intro t a
    change (atTime Y t).toHom ((retract f).toHom ((embed f).toHom a)) =
      (atTime Y (front t)).toHom a
    rw [atTime_retract]
    rcases le_total (2 * (t : ℝ)) 1 with h|h
    · rw [curve_early f _ _ h, cut_front, proj_embed, eval_incl]
    · rw [curve_late f _ _ h, eval_embed, map_zero, front_eq_one h, atTime_one]
  · exact fun _ _ => rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem atTime_susp (t : I) (a : X.susp.alg.carrier) :
    (atTime Y t).toHom (f.susp.toHom a) = f.toHom ((atTime X t).toHom a) := by
  rw [atTime_raw, atTime_raw]
  unfold evalAt
  split_ifs
  · rfl
  · exact (map_zero _).symm

theorem incl_retract : ofHom (incl (proj f)) ≫ ofHom (retract f) = -ofHom f.susp := by
  have e : (incl (proj f)).comp (retract f) = (secondMap X).comp f.susp := by
    apply EquivHom.ext
    intro a
    apply atTime_injective
    intro t
    change (atTime Y t).toHom ((retract f).toHom ((incl (proj f)).toHom a)) =
      (atTime Y t).toHom (f.susp.toHom ((join X).toHom (0,a)))
    rw [atTime_susp, atTime_retract]
    have hj : (atTime X t).toHom ((join X).toHom (0,a)) = (atTime X (back t)).toHom a :=
      (atTime_join X (0,a) t).trans
        ((congrArg (· + (atTime X (back t)).toHom a) (map_zero (atTime X (front t)).toHom)).trans
          (zero_add _))
    rw [hj]
    rcases le_total 1 (2 * (t : ℝ)) with h|h
    · rw [curve_late f _ _ h, cut_back, eval_incl]
    · have hb : back t = 1 := front_eq_one (by rw [coe_symm_eq]; linarith)
      rw [curve_early f _ _ h, proj_incl, map_zero, hb, atTime_one, map_zero]
  rw [← ofHom_comp, e, ofHom_comp, secondMap_class, reverse_class, Preadditive.neg_comp,
    Category.id_comp]

theorem rot_tri : Nonempty (Stable.CTri.Iso S (tri f).rot (tri (proj f))) := by
  let e : Y.susp ≅ obj (proj f) :=
    ⟨ofHom (embed f), ofHom (retract f), embed_retract f, retract_embed f⟩
  refine ⟨⟨Iso.refl (obj f), Iso.refl X, e, ?_, ?_, ?_⟩⟩
  · simp only [tri, Stable.CTri.rot, S, e, Iso.refl_hom]
    rw [suspension.map_id, Category.id_comp, suspension_map_ofHom]
    have h := congrArg (fun w : X.susp ⟶ Y.susp => w ≫ ofHom (embed f)) (incl_retract f).symm
    refine h.trans ?_
    rw [Category.assoc, retract_embed, Category.comp_id]
    rfl
  · change ofHom (incl f) ≫ 𝟙 (obj f) = ofHom (embed f) ≫ ofHom (proj (proj f))
    rw [Category.comp_id, ← ofHom_comp]
    exact congrArg ofHom (EquivHom.ext fun _ => rfl)
  · change ofHom (proj f) ≫ 𝟙 X = 𝟙 (obj f) ≫ ofHom (proj f)
    rw [Category.comp_id, Category.id_comp]

def suspIsoRot {C : Type*} [Category C] [Preadditive C] (T : C ⥤ C) [T.Additive]
    (d : Stable.CTri T) : Stable.CTri.Iso T d.susp d.rot.rot.rot where
  α := Stable.negIso _
  β := Iso.refl _
  γ := Iso.refl _
  comm_u := by
    change (-T.map d.u) ≫ 𝟙 _ = T.map (𝟙 _) ≫ (-T.map d.u)
    rw [T.map_id, Category.id_comp, Category.comp_id]
  comm_v := by
    change T.map d.v ≫ (-𝟙 _) = 𝟙 _ ≫ (-T.map d.v)
    rw [Preadditive.comp_neg, Category.id_comp, Category.comp_id]
  comm_w := by
    change T.map d.w ≫ 𝟙 _ = (-𝟙 _) ≫ (-T.map d.w)
    rw [Preadditive.neg_comp, Category.id_comp, Category.comp_id, neg_neg]

theorem susp_gen (d : Stable.CTri (S : Obj.{u} 𝕜 G ⥤ _)) (h : d ∈ gen) :
    ∃ d' ∈ gen, Nonempty (Stable.CTri.Iso S d.susp d') := by
  obtain ⟨X,Y,f,rfl⟩ := h
  obtain ⟨e₁⟩ := rot_tri f
  obtain ⟨e₂⟩ := rot_tri (proj f)
  obtain ⟨e₃⟩ := rot_tri (proj (proj f))
  exact ⟨_, ⟨_,_,_,rfl⟩,
    ⟨(suspIsoRot S (tri f)).trans ((e₁.rot.trans e₂).rot.trans e₃)⟩⟩

end Bost.MeyerNest.KKCone
