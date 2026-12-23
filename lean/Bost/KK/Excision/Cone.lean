module

public import Bost.KK.Excision.Splitting

@[expose] public noncomputable section

open unitInterval

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement MeyerNest.KKCone

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

def coneKernel : EquivHom (obj E.coneInclusion) (obj (EquivHom.id (obj p))) :=
  intoCone (EquivHom.id (obj p)) ((proj E.coneInclusion).comp E.coneInclusion)
    (eval E.coneInclusion) (eval_continuous E.coneInclusion) (eval_zero E.coneInclusion)
    (eval_one E.coneInclusion)

variable (p) in
def coneSquare : EquivHom (obj p) (obj (EquivHom.id Q)) :=
  intoCone (EquivHom.id Q) ((proj p).comp p) (eval p) (eval_continuous p) (eval_zero p)
    (eval_one p)

variable (p) in
def coneQuotient : EquivHom (obj (EquivHom.id (obj p))) (obj (EquivHom.id Q)) :=
  (proj (EquivHom.id (obj p))).comp (coneSquare p)

def liftPointRaw (c : (obj (EquivHom.id Q)).alg.carrier) : (obj p).alg.carrier :=
  ⟨(E.lift c.val.1, c.val.2), c.property.1, c.property.2.trans (E.proj_lift c.val.1).symm⟩

theorem norm_liftPointRaw (c : (obj (EquivHom.id Q)).alg.carrier) : ‖E.liftPointRaw c‖ ≤ ‖c‖ :=
  max_le_max (E.norm_lift c.val.1) (le_refl ‖c.val.2‖)

def liftPoint : (obj (EquivHom.id Q)).alg.carrier →L[ℂ] (obj p).alg.carrier :=
  LinearMap.mkContinuous
    { toFun := E.liftPointRaw
      map_add' := fun a b => Subtype.ext (Prod.ext (map_add E.lift a.val.1 b.val.1) rfl)
      map_smul' := fun r a => Subtype.ext (Prod.ext (map_smul E.lift r a.val.1) rfl) }
    1 fun c => (E.norm_liftPointRaw c).trans_eq (one_mul _).symm

theorem proj_liftPoint (c : (obj (EquivHom.id Q)).alg.carrier) :
    (proj p).toHom (E.liftPoint c) = E.lift c.val.1 := rfl

theorem eval_liftPoint (t : I) (c : (obj (EquivHom.id Q)).alg.carrier) :
    (eval p t).toHom (E.liftPoint c) = c.val.2 t := rfl

theorem norm_liftPoint_le (c : (obj (EquivHom.id Q)).alg.carrier) : ‖E.liftPoint c‖ ≤ ‖c‖ :=
  E.norm_liftPointRaw c

def ray (x : (obj p).alg.carrier) : C(I, (obj p).alg.carrier) :=
  ⟨fun t => ((t : ℝ) : ℂ) • x,
    (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩

def coneLiftRaw (c : (obj (EquivHom.id Q)).alg.carrier) :
    (obj (EquivHom.id (obj p))).alg.carrier :=
  ⟨(E.liftPoint c, ray (E.liftPoint c)),
    show (((0 : I) : ℝ) : ℂ) • E.liftPoint c = 0 by
      rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul],
    show (((1 : I) : ℝ) : ℂ) • E.liftPoint c = E.liftPoint c by
      rw [Set.Icc.coe_one, Complex.ofReal_one, one_smul]⟩

theorem norm_coneLiftRaw (c : (obj (EquivHom.id Q)).alg.carrier) : ‖E.coneLiftRaw c‖ ≤ ‖c‖ := by
  refine max_le (E.norm_liftPoint_le c) ((ContinuousMap.norm_le _ (norm_nonneg c)).mpr fun t => ?_)
  change ‖((t : ℝ) : ℂ) • E.liftPoint c‖ ≤ ‖c‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (E.norm_liftPoint_le c)

def coneLift : (obj (EquivHom.id Q)).alg.carrier →L[ℂ]
    (obj (EquivHom.id (obj p))).alg.carrier :=
  LinearMap.mkContinuous
    { toFun := E.coneLiftRaw
      map_add' := fun a b => Subtype.ext (Prod.ext (map_add E.liftPoint a b)
        (ContinuousMap.ext fun t => show ((t : ℝ) : ℂ) • E.liftPoint (a + b) =
            ((t : ℝ) : ℂ) • E.liftPoint a + ((t : ℝ) : ℂ) • E.liftPoint b by
          rw [map_add, smul_add]))
      map_smul' := fun r a => Subtype.ext (Prod.ext (map_smul E.liftPoint r a)
        (ContinuousMap.ext fun t => show ((t : ℝ) : ℂ) • E.liftPoint (r • a) =
            r • ((t : ℝ) : ℂ) • E.liftPoint a by
          rw [map_smul, smul_comm])) }
    1 fun c => (E.norm_coneLiftRaw c).trans_eq (one_mul _).symm

theorem proj_coneLift (c : (obj (EquivHom.id Q)).alg.carrier) :
    (proj (EquivHom.id (obj p))).toHom (E.coneLift c) = E.liftPoint c := rfl

theorem eval_coneLift (t : I) (c : (obj (EquivHom.id Q)).alg.carrier) :
    (eval (EquivHom.id (obj p)) t).toHom (E.coneLift c) = ((t : ℝ) : ℂ) • E.liftPoint c := rfl

theorem coneKernel_injective : Function.Injective E.coneKernel.toHom := by
  intro x y h
  have h1 := congrArg (proj (EquivHom.id (obj p))).toHom h
  refine ext_obj E.coneInclusion ?_ fun t => ?_
  · have h2 := congrArg (proj p).toHom h1
    exact E.injective h2
  · exact congrArg (eval (EquivHom.id (obj p)) t).toHom h

theorem coneQuotient_exact (b : (obj (EquivHom.id (obj p))).alg.carrier) :
    (coneQuotient p).toHom b = 0 ↔ ∃ a, E.coneKernel.toHom a = b := by
  constructor
  · intro h
    have hp : p.toHom ((proj p).toHom b.val.1) = 0 :=
      congrArg (proj (EquivHom.id Q)).toHom h
    have he (t : I) : (eval p t).toHom b.val.1 = 0 :=
      congrArg (eval (EquivHom.id Q) t).toHom h
    obtain ⟨j, hj⟩ := (E.exact _).mp hp
    have hb : E.coneInclusion.toHom j = b.val.1 :=
      ext_obj p hj fun t => (E.eval_coneInclusion t j).trans (he t).symm
    refine ⟨⟨(j, b.val.2), b.property.1, b.property.2.trans hb.symm⟩, ?_⟩
    exact Subtype.ext (Prod.ext hb rfl)
  · rintro ⟨a, rfl⟩
    refine ext_obj (EquivHom.id Q) ?_ fun t => ?_
    · exact E.proj_incl ((proj E.coneInclusion).toHom a)
    · exact E.eval_coneInclusion t ((proj E.coneInclusion).toHom a)

theorem coneQuotient_coneLift (c : (obj (EquivHom.id Q)).alg.carrier) :
    (coneQuotient p).toHom (E.coneLift c) = c :=
  ext_obj (EquivHom.id Q) (E.proj_lift c.val.1) fun _ => rfl

theorem liftPoint_action (g : G) (c : (obj (EquivHom.id Q)).alg.carrier) :
    E.liftPoint ((obj (EquivHom.id Q)).alg.action g c) =
      (obj p).alg.action g (E.liftPoint c) :=
  Subtype.ext (Prod.ext (E.lift_action g c.val.1) rfl)

theorem coneLift_action (g : G) (c : (obj (EquivHom.id Q)).alg.carrier) :
    E.coneLift ((obj (EquivHom.id Q)).alg.action g c) =
      (obj (EquivHom.id (obj p))).alg.action g (E.coneLift c) := by
  refine ext_obj (EquivHom.id (obj p)) (E.liftPoint_action g c) fun t => ?_
  change ((t : ℝ) : ℂ) • E.liftPoint ((obj (EquivHom.id Q)).alg.action g c) =
    (obj p).alg.action g (((t : ℝ) : ℂ) • E.liftPoint c)
  rw [E.liftPoint_action]
  exact ((obj p).alg.action.smul_toMonoidHom g _ _).symm

end Bost.KK.Excision.SemiSplit
