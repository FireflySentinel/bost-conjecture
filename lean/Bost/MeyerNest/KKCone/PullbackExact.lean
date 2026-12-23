module

public import Bost.MeyerNest.KKCone.Cofiber
public import Bost.MeyerNest.KKCone.Projection
public import Bost.KK.SuspensionFullyFaithful

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits unitInterval

namespace Bost.MeyerNest.KKCone

open KK Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {X Y Z A : Obj.{u} 𝕜 G}

theorem factor_proj (f : EquivHom X Y) (x : X ⟶ A)
    (h : ofHom (proj f) ≫ x = 0) : ∃ y : Y ⟶ A, x = ofHom f ≫ y := by
  obtain ⟨s,hs⟩ := factor_incl (proj f) x h
  let d := ofHom (embed f) ≫ s
  refine ⟨-S.preimage d,S.map_injective ?_⟩
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_neg,S.map_preimage,suspension_map_ofHom]
  have he : ofHom (incl (proj f)) = -ofHom f.susp ≫ ofHom (embed f) := by
    rw [← Preadditive.neg_comp,← incl_retract f,Category.assoc,retract_embed,Category.comp_id]
  rw [← hs,he,Preadditive.neg_comp,Category.assoc,Preadditive.comp_neg]

theorem factor_incl_unsusp (f : EquivHom X Y) (x : obj f ⟶ A)
    (h : ofHom (incl f) ≫ x = 0) : ∃ y : X ⟶ A, x = ofHom (proj f) ≫ y := by
  apply factor_proj (proj f) x
  rw [← retract_proj,Category.assoc,h,comp_zero]

variable (f : EquivHom X Y) (b : EquivHom Z Y)

def loopIntoPullback : EquivHom Y.susp (pb f b) :=
  intoPb f b (EquivHom.zero _ _) (EquivHom.zero _ _) (atTime Y)
    (continuous_atTime Y) (fun y => (atTime_zero Y y).trans (map_zero f.toHom).symm)
    (fun y => (atTime_one Y y).trans (map_zero b.toHom).symm)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem loopIntoPullback_factor : (incl b).comp (fromFiber f b) = loopIntoPullback f b := by
  apply EquivHom.ext
  intro y
  apply ext_pb
  · rfl
  · exact proj_incl b y
  · intro t
    exact eval_incl b y t

theorem fromFiber_fst : ofHom (fromFiber f b) ≫ ofHom (fst f b) = 0 := by
  rw [← ofHom_comp,← ofHom_zero]
  rfl

theorem fromFiber_snd : ofHom (fromFiber f b) ≫ ofHom (snd f b) = ofHom (proj b) := by
  rw [← ofHom_comp]
  rfl

theorem pullback_factor (x : pb f b ⟶ A) (hx : ofHom (loopIntoPullback f b) ≫ x = 0) :
    ∃ (a : X ⟶ A) (c : Z ⟶ A), x = ofHom (fst f b) ≫ a + ofHom (snd f b) ≫ c := by
  have hz : ofHom (incl b) ≫ (ofHom (fromFiber f b) ≫ x) = 0 := by
    rw [← Category.assoc,← ofHom_comp,loopIntoPullback_factor,hx]
  obtain ⟨c,hc⟩ := factor_incl_unsusp b _ hz
  let z := x - ofHom (snd f b) ≫ c
  have hz : ofHom (fromFiber f b) ≫ z = 0 := by
    change ofHom (fromFiber f b) ≫ (x - ofHom (snd f b) ≫ c) = 0
    rw [Preadditive.comp_sub,← Category.assoc,fromFiber_snd,hc,sub_self]
  have hp : ofHom (proj (fst f b)) ≫ z = 0 := by
    rw [projection_class,Category.assoc,hz,comp_zero]
  obtain ⟨a,ha⟩ := factor_proj (fst f b) z hp
  exact ⟨a,c,sub_eq_iff_eq_add.mp ha⟩

theorem factor_susp_incl (b : EquivHom Z Y) (r : Y.susp ⟶ A)
    (hr : ofHom b.susp ≫ r = 0) : ∃ d : obj b ⟶ A, r = ofHom (incl b) ≫ d := by
  have h : ofHom (incl (proj b)) ≫ (ofHom (retract b) ≫ r) = 0 := by
    rw [← Category.assoc,incl_retract,Preadditive.neg_comp,hr,neg_zero]
  obtain ⟨d,hd⟩ := factor_incl_unsusp (proj b) _ h
  refine ⟨d,?_⟩
  have he := congrArg (ofHom (embed b) ≫ ·) hd
  rw [← Category.assoc,embed_retract,Category.id_comp,← Category.assoc,← ofHom_comp] at he
  change r = ofHom (incl b) ≫ d at he
  exact he

def intoSourceFiber : EquivHom (obj b) (sourceFiber f b) :=
  intoCone (fst f b) (fromFiber f b) (fun _ => EquivHom.zero _ _)
    (fun _ => continuous_const) (fun _ => rfl) (fun _ => rfl)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem intoSourceFiber_proj : (intoSourceFiber f b).comp (proj (fst f b)) = fromFiber f b := rfl

def rightCompress (s : I) : EquivHom (obj b) (obj b) :=
  intoCone b (proj b) (fun t => eval b (cut ((1+(s:ℝ))*t.val-s.val)))
    (fun p => (eval_continuous b p).comp (cut_continuous.comp (by fun_prop)))
    (by intro p; rw [Set.Icc.coe_zero,mul_zero,zero_sub,
      show cut (-s.val) = 0 from Set.projIcc_of_le_left _ (neg_nonpos.mpr s.property.1),eval_zero])
    (by intro p; rw [Set.Icc.coe_one,mul_one,add_sub_cancel_right,cut_one,eval_one])

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem rightCompress_continuous (p : (obj b).alg.carrier) :
    Continuous fun s => (rightCompress b s).toHom p := by
  apply continuous_intoCone
  · exact continuous_const
  · exact (eval_continuous b p).comp (cut_continuous.comp (by fun_prop))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem rightCompress_zero (p : (obj b).alg.carrier) : (rightCompress b 0).toHom p = p := by
  apply ext_obj
  · rfl
  · intro t
    change (eval b (cut ((1+(0:ℝ))*t.val-0))).toHom p = _
    rw [add_zero,one_mul,sub_zero,cut_coe]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem rightCompress_one (p : (obj b).alg.carrier) : (rightCompress b 1).toHom p =
    ((intoSourceFiber f b).comp (intoFiber f b)).toHom p := by
  apply ext_obj
  · rfl
  · intro t
    let q := (intoSourceFiber f b).toHom p
    change (eval b (cut ((1+(1:ℝ))*t.val-1))).toHom p = (middle f b (t.val*(1+(1:ℝ))-1)).toHom q
    rw [show (1+(1:ℝ))*t.val-1 = t.val*(1+(1:ℝ))-1 by ring]
    rcases le_total (t.val*(1+(1:ℝ))-1) 0 with ht|ht
    · rw [middle_early f b q _ ht,
        show cut (t.val*(1+(1:ℝ))-1) = 0 from Set.projIcc_of_le_left _ ht,eval_zero]
      change 0 = f.toHom 0
      rw [map_zero]
    · rw [middle_late f b q _ ht]
      rfl

theorem intoSourceFiber_intoFiber : ofHom (intoSourceFiber f b) ≫ ofHom (intoFiber f b) = 𝟙 (obj b) := by
  rw [← ofHom_comp,← ofHom_id]
  exact (Loop.homotopic (rightCompress b) (rightCompress_continuous b)
    (rightCompress_zero b) (rightCompress_one f b)).symm

def leftCompress (s : I) : EquivHom X.susp (obj b) :=
  intoCone b (EquivHom.zero _ _) (fun t => (atTime X (cut ((1+(s:ℝ))*t.val))).comp f)
    (fun x => (Factorization.continuous_equivHom f).comp ((continuous_atTime X x).comp
      (cut_continuous.comp (by fun_prop))))
    (by intro x; rw [Set.Icc.coe_zero,mul_zero,cut_zero]; change f.toHom ((atTime X 0).toHom x) = 0; rw [atTime_zero,map_zero])
    (by
      intro x
      rw [Set.Icc.coe_one,mul_one]
      change f.toHom ((atTime X (cut (1+s.val))).toHom x) = b.toHom 0
      rw [show cut (1+s.val) = 1 from Set.projIcc_of_right_le _ (by linarith [s.property.1]),
        atTime_one,map_zero,map_zero])

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem leftCompress_continuous (x : X.susp.alg.carrier) :
    Continuous fun s => (leftCompress f b s).toHom x := by
  apply continuous_intoCone
  · exact continuous_const
  · exact (Factorization.continuous_equivHom f).comp ((continuous_atTime X x).comp
      (cut_continuous.comp (by fun_prop)))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem leftCompress_zero (x : X.susp.alg.carrier) : (leftCompress f b 0).toHom x =
    (f.susp.comp (incl b)).toHom x := by
  apply ext_obj
  · exact (proj_incl b (f.susp.toHom x)).symm
  · intro t
    change f.toHom ((atTime X (cut ((1+(0:ℝ))*t.val))).toHom x) =
      (eval b t).toHom ((incl b).toHom (f.susp.toHom x))
    rw [eval_incl,atTime_susp]
    rw [add_zero,one_mul,cut_coe]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem leftCompress_one (x : X.susp.alg.carrier) : (leftCompress f b 1).toHom x =
    ((incl (fst f b)).comp (intoFiber f b)).toHom x := by
  apply ext_obj
  · rfl
  · intro t
    let q := (incl (fst f b)).toHom x
    change f.toHom ((atTime X (cut ((1+(1:ℝ))*t.val))).toHom x) =
      (middle f b (t.val*(1+(1:ℝ))-1)).toHom q
    rcases le_total (t.val*(1+(1:ℝ))-1) 0 with ht|ht
    · rw [middle_early f b q _ ht,eval_incl]
      have h : (1+(1:ℝ))*t.val = 1+(t.val*(1+(1:ℝ))-1) := by ring
      rw [h]
    · rw [middle_late f b q _ ht,proj_incl,map_zero]
      rw [show cut ((1+(1:ℝ))*t.val) = 1 from Set.projIcc_of_right_le _ (by linarith),atTime_one,map_zero]

theorem incl_intoFiber : ofHom (incl (fst f b)) ≫ ofHom (intoFiber f b) =
    ofHom f.susp ≫ ofHom (incl b) := by
  rw [← ofHom_comp,← ofHom_comp]
  exact (Loop.homotopic (leftCompress f b) (leftCompress_continuous f b)
    (leftCompress_zero f b) (leftCompress_one f b)).symm

theorem pullback_loop_lift (r : Y.susp ⟶ A) (hf : ofHom f.susp ≫ r = 0) (hb : ofHom b.susp ≫ r = 0) :
    ∃ x : pb f b ⟶ A, r = ofHom (loopIntoPullback f b) ≫ x := by
  obtain ⟨d,hd⟩ := factor_susp_incl b r hb
  have h : ofHom (incl (fst f b)) ≫ (ofHom (intoFiber f b) ≫ d) = 0 := by
    rw [← Category.assoc,incl_intoFiber,Category.assoc,← hd,hf]
  obtain ⟨x,hx⟩ := factor_incl_unsusp (fst f b) _ h
  refine ⟨x,?_⟩
  rw [← loopIntoPullback_factor,ofHom_comp,Category.assoc,hd]
  congr 1
  calc
    d = (𝟙 (obj b)) ≫ d := (Category.id_comp _).symm
    _ = ofHom (intoSourceFiber f b) ≫ (ofHom (intoFiber f b) ≫ d) := by
      rw [← Category.assoc,intoSourceFiber_intoFiber]
    _ = ofHom (intoSourceFiber f b) ≫ (ofHom (proj (fst f b)) ≫ x) := by rw [hx]
    _ = ofHom (fromFiber f b) ≫ x := by rw [← Category.assoc,← ofHom_comp,intoSourceFiber_proj]


def sourceFiberCompress (s : I) : EquivHom (sourceFiber f b) (sourceFiber f b) :=
  intoCone (fst f b) (move f b s) (fun t => eval (fst f b) (unitInterval.symm s * t))
    (fun p => (eval_continuous (fst f b) p).comp (continuous_const.mul continuous_id))
    (fun p => by rw [mul_zero,eval_zero]) (fun p => by rw [mul_one]; rfl)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem sourceFiberCompress_continuous (p : (sourceFiber f b).alg.carrier) :
    Continuous fun s => (sourceFiberCompress f b s).toHom p := by
  apply continuous_intoCone
  · exact move_continuous f b p
  · exact (eval_continuous (fst f b) p).comp ((continuous_symm.comp continuous_fst).mul continuous_snd)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem sourceFiberCompress_zero (p : (sourceFiber f b).alg.carrier) :
    (sourceFiberCompress f b 0).toHom p = p := by
  apply ext_obj
  · exact move_zero f b p
  · intro t
    change (eval (fst f b) (unitInterval.symm 0 * t)).toHom p = _
    rw [symm_zero,one_mul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem sourceFiberCompress_one (p : (sourceFiber f b).alg.carrier) :
    (sourceFiberCompress f b 1).toHom p = ((intoFiber f b).comp (intoSourceFiber f b)).toHom p := by
  apply ext_obj
  · exact move_one f b p
  · intro t
    change (eval (fst f b) (unitInterval.symm 1 * t)).toHom p = 0
    rw [symm_one,zero_mul,eval_zero]

theorem intoFiber_intoSourceFiber : ofHom (intoFiber f b) ≫ ofHom (intoSourceFiber f b) = 𝟙 (sourceFiber f b) := by
  rw [← ofHom_comp,← ofHom_id]
  exact (Loop.homotopic (sourceFiberCompress f b) (sourceFiberCompress_continuous f b)
    (sourceFiberCompress_zero f b) (sourceFiberCompress_one f b)).symm

theorem pullback_piece_kernel (a : X ⟶ A) (c : Z ⟶ A)
    (h : ofHom (fst f b) ≫ a + ofHom (snd f b) ≫ c = 0) :
    ∃ r : Y ⟶ A, a = ofHom f ≫ r ∧ c = -(ofHom b ≫ r) := by
  have hc : ofHom (proj b) ≫ c = 0 := by
    have hp := congrArg (ofHom (fromFiber f b) ≫ ·) h
    rw [Preadditive.comp_add,← Category.assoc,← Category.assoc,fromFiber_fst,zero_comp,zero_add,
      fromFiber_snd,comp_zero] at hp
    exact hp
  obtain ⟨d,hd⟩ := factor_proj b c hc
  let a' := a + ofHom f ≫ d
  have ha : ofHom (fst f b) ≫ a' = 0 := by
    change ofHom (fst f b) ≫ (a + ofHom f ≫ d) = 0
    rw [Preadditive.comp_add,← Category.assoc,ofHom_fst_comp,Category.assoc,← hd,h]
  obtain ⟨z,hz⟩ := factor_incl (fst f b) a' ha
  let k' := ofHom (incl b) ≫ ofHom (intoSourceFiber f b) ≫ z
  let k : Y ⟶ A := S.preimage k'
  have hk : S.map k = k' := S.map_preimage _
  have hb' : ofHom b ≫ k = 0 := by
    apply S.map_injective
    rw [CategoryTheory.Functor.map_comp,suspension_map_ofHom,hk,CategoryTheory.Functor.map_zero]
    change ofHom b.susp ≫ (ofHom (incl b) ≫ ofHom (intoSourceFiber f b) ≫ z) = 0
    rw [← Category.assoc,susp_incl,zero_comp]
  have hf' : ofHom f ≫ k = a' := by
    apply S.map_injective
    rw [CategoryTheory.Functor.map_comp,suspension_map_ofHom,hk,← hz]
    change ofHom f.susp ≫ (ofHom (incl b) ≫ ofHom (intoSourceFiber f b) ≫ z) = _
    rw [← Category.assoc,← incl_intoFiber,Category.assoc,← Category.assoc (ofHom (intoFiber f b)),
      intoFiber_intoSourceFiber,Category.id_comp]
  refine ⟨k-d,?_,?_⟩
  · rw [Preadditive.comp_sub,hf']
    exact (add_sub_cancel_right a (ofHom f ≫ d)).symm
  · rw [Preadditive.comp_sub,hb',zero_sub,neg_neg]
    exact hd


end Bost.MeyerNest.KKCone
