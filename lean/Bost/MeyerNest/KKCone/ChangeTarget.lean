module

public import Bost.MeyerNest.KKCone.Pullback

@[expose] public section

noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z W : Obj.{u} 𝕜 G} (f : EquivHom X Y) (b : EquivHom Z Y)


def liftEndpoint : EquivHom (obj f) (pb f b) :=
  intoPb f b (proj f) (EquivHom.zero _ _) (fun t => eval f (unitInterval.symm t))
    (fun p => (eval_continuous f p).comp continuous_symm)
    (fun p => by rw [symm_zero, eval_one])
    (fun p => by rw [symm_one, eval_zero]; exact (map_zero _).symm)

def liftCone : EquivHom (obj f) (obj (snd f b)) :=
  intoCone (snd f b) (liftEndpoint f b) (fun _ => EquivHom.zero _ _)
    (fun _ => continuous_const) (fun _ => rfl) (fun _ => rfl)

def slideEndpoint (s : I) : EquivHom Z.susp (pb f b) :=
  intoPb f b (EquivHom.zero _ _) (atTime Z s)
    (fun t => (atTime Z (unitInterval.symm (unitInterval.symm s * t))).comp b)
    (fun y => (Factorization.continuous_equivHom b).comp ((continuous_atTime Z y).comp
      (continuous_symm.comp (continuous_const.mul continuous_id))))
    (fun y => by
      change b.toHom ((atTime Z (unitInterval.symm (unitInterval.symm s * 0))).toHom y) = f.toHom 0
      rw [mul_zero, symm_zero, atTime_one, map_zero, map_zero])
    (fun y => by rw [mul_one, symm_symm]; rfl)

def slide (s : I) : EquivHom Z.susp (obj (snd f b)) :=
  intoCone (snd f b) (slideEndpoint f b s) (fun t => atTime Z (s * t))
    (fun y => (continuous_atTime Z y).comp (continuous_const.mul continuous_id))
    (fun y => by rw [mul_zero, atTime_zero]) (fun y => by rw [mul_one]; rfl)

variable (y : Z.susp.alg.carrier)

theorem slide_continuous : Continuous fun s => (slide f b s).toHom y := by
  apply continuous_intoCone
  · apply continuous_intoPb
    · exact continuous_const
    · exact continuous_atTime Z y
    · exact (Factorization.continuous_equivHom b).comp ((continuous_atTime Z y).comp
        (continuous_symm.comp ((continuous_symm.comp continuous_fst).mul continuous_snd)))
  · exact (continuous_atTime Z y).comp (continuous_fst.mul continuous_snd)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem slide_zero : (slide f b 0).toHom y =
    (liftCone f b).toHom ((incl f).toHom (b.susp.toHom y)) := by
  apply ext_obj
  · apply ext_pb
    · rfl
    · exact atTime_zero Z y
    · intro t
      change b.toHom ((atTime Z (unitInterval.symm (unitInterval.symm 0 * t))).toHom y) =
        (eval f (unitInterval.symm t)).toHom ((incl f).toHom (b.susp.toHom y))
      rw [symm_zero, one_mul, eval_incl, atTime_susp]
  · intro t
    change (atTime Z (0 * t)).toHom y = 0
    rw [zero_mul, atTime_zero]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem slide_one : (slide f b 1).toHom y = (incl (snd f b)).toHom y := by
  apply ext_obj
  · rw [proj_incl]
    apply ext_pb
    · rw [map_zero]; rfl
    · rw [map_zero]; exact atTime_one Z y
    · intro t
      rw [map_zero]
      change b.toHom ((atTime Z (unitInterval.symm (unitInterval.symm 1 * t))).toHom y) = 0
      rw [symm_one, zero_mul, symm_zero, atTime_one, map_zero]
  · intro t
    rw [eval_incl]
    change (atTime Z (1 * t)).toHom y = _
    rw [one_mul]

def Fills {X' Y' : Obj.{u} 𝕜 G} (g : EquivHom X' Y') (α : X ⟶ X') (β : Y ⟶ Y') : Prop :=
  ∃ γ : obj f ⟶ obj g, ofHom (incl f) ≫ γ = S.map β ≫ ofHom (incl g) ∧
    ofHom (proj f) ≫ α = γ ≫ ofHom (proj g)

theorem fills_target [IsIso (ofHom b)] [IsIso (ofHom (fst f b))] :
    Fills f (snd f b) (inv (ofHom (fst f b))) (inv (ofHom b)) := by
  refine ⟨ofHom (liftCone f b), ?_, ?_⟩
  · have e : ofHom ((b.susp.comp (incl f)).comp (liftCone f b)) = ofHom (incl (snd f b)) :=
      homotopic (slide f b) (slide_continuous f b) (fun y => slide_zero f b y) (fun y => slide_one f b y)
    rw [ofHom_comp, ofHom_comp, Category.assoc, ← suspension_map_ofHom] at e
    apply (cancel_epi (S.map (ofHom b))).mp
    erw [← Category.assoc (S.map _) (S.map _),
      ← S.map_comp, IsIso.hom_inv_id, S.map_id, Category.id_comp]
    exact e
  · rw [← cancel_mono (ofHom (fst f b)), Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, ← ofHom_comp, ← ofHom_comp]
    exact congrArg ofHom (EquivHom.ext fun _ => rfl)

end Bost.MeyerNest.KKCone
