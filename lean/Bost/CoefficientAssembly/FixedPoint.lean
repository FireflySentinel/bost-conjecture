module

public import Bost.CoefficientAssembly.CrossedLimit

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy
open ContinuousMap Bost.Spec GenLoop

namespace Bost.CoefficientAssembly
variable {𝕜 : Type} [RCLike 𝕜]
variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {α : IsometricAction 𝕜 G A}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {x y : Proper.Simplex G} (hy : ∀ g : G, g • y = y)

include hy in
private theorem straight_equivariant (t : I) (g : G) (w : Proper.Simplex G) :
    Proper.straight t y (g • w) = g • Proper.straight t y w := by
  apply Proper.val_injective
  change EFin.mix t (g • w.val) y.val = g • EFin.mix t w.val y.val
  rw [EFin.smul_mix, ← Proper.val_smul g y, hy g]

private def movePosition (t : I) (p : CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)) :
    CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι) :=
  ⟨((fun i => Proper.straight t y (p.val.1 i)), p.val.2),
    (mem_crossedEndomorphisms _ _).2 (fun i j g h => by
      change Proper.straight t y (p.val.1 i) = g • Proper.straight t y (p.val.1 j)
      rw [(mem_crossedEndomorphisms _ _).1 p.property i j g h, straight_equivariant hy])⟩

private theorem continuous_movePosition :
    Continuous fun w : I × CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι) =>
      movePosition hy w.1 w.2 := by
  apply Continuous.subtype_mk
  refine (continuous_pi fun i => (Proper.cont_straight y).comp
    (continuous_fst.prodMk ((continuous_apply i).comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

def fixedPosition (p : TopK.Proj (CrossedProduct α) ι) :
    CrossedProjections α (Proper.Simplex G) ι :=
  Quotient.mk _ ⟨((fun _ => y), p), (mem_crossedEndomorphisms _ _).2 (fun _ _ g _ => (hy g).symm)⟩

theorem continuous_fixedPosition :
    Continuous (fixedPosition (α := α) (ι := ι) hy) :=
  continuous_quotient_mk'.comp ((continuous_const.prodMk continuous_id).subtype_mk _)

@[simp] theorem fixedPosition_base (x : Proper.Simplex G) :
    fixedPosition hy (TopK.reference (CrossedProduct α) ι) = crossedBasepoint x :=
  crossedMk_eq_basepoint x _ rfl

@[simp] theorem unposition_fixedPosition (p : TopK.Proj (CrossedProduct α) ι) :
    crossedUnposition (fixedPosition hy p) = p := rfl

private def move (t : I) (p : CrossedProjections α (Proper.Simplex G) ι) :
    CrossedProjections α (Proper.Simplex G) ι :=
  Quotient.liftOn p (fun q => Quotient.mk _ (movePosition hy t q))
    fun p q h => by
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      exact Quotient.sound (Or.inr ⟨hp, hq⟩)

private theorem continuous_move :
    Continuous fun w : I × CrossedProjections α (Proper.Simplex G) ι => move hy w.1 w.2 := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact continuous_quotient_mk'.comp (continuous_movePosition hy)

private theorem move_zero (p : CrossedProjections α (Proper.Simplex G) ι) :
    move hy 0 p = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (Prod.ext (funext fun i => Proper.val_injective (EFin.mix_zero _ _)) rfl)

private theorem move_one (p : CrossedProjections α (Proper.Simplex G) ι) :
    move hy 1 p = fixedPosition hy (crossedUnposition p) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (Prod.ext (funext fun i => Proper.val_injective (EFin.mix_one _ _)) rfl)

private theorem move_basepoint (t : I) :
    move hy t (crossedBasepoint x : CrossedProjections α (Proper.Simplex G) ι) = crossedBasepoint x :=
  crossedMk_eq_basepoint x _ rfl

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] {j : ℤ} {a : ℕ}

private def restore (x : Proper.Simplex G) (p : TopK.Family 𝕜 (CrossedProduct α) j a) :
    (crossedSystem α x).Family j a :=
  Spec.post (fixedPosition hy) (continuous_fixedPosition hy) (fixedPosition_base hy x) p

omit [NeZero (BottData.d 𝕜)] in
private theorem restore_image (p : (crossedSystem α x).Family j a) :
    GenLoop.Homotopic p (restore hy x ((crossedSystem α x).image p)) := by
  refine post_hom (fun z => move hy z.1 (p z.2))
    ((continuous_move hy).comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd)))
    (fun t => move_zero hy (p t)) (fun t => move_one hy (p t)) ?_
  intro t w hw
  exact (congrArg (move hy t) (p.property w hw)).trans (move_basepoint hy t)

include hy in
omit [NeZero (BottData.d 𝕜)] in
theorem forgetAt_bijective_of_fixed (a : ℕ) :
    Function.Bijective ((crossedSystem α x).forgetAt j a) := by
  let S := crossedSystem α x
  constructor
  · intro u v he
    obtain ⟨p, rfl⟩ := S.represents u
    obtain ⟨q, rfl⟩ := S.represents v
    change TopK.element (S.image p) = TopK.element (S.image q) at he
    have h := post_congr (fixedPosition hy) (continuous_fixedPosition hy) (fixedPosition_base hy x)
      ((TopK.element_eq _ _).mp he)
    have e : GenLoop.Homotopic p q :=
      (restore_image hy p).trans (h.trans (restore_image hy q).symm)
    exact congrArg Additive.ofMul (Quotient.sound e)
  · intro z
    obtain ⟨p, rfl⟩ := TopK.represents z
    refine ⟨S.element (restore hy x p), ?_⟩
    change TopK.element (S.image (restore hy x p)) = TopK.element p
    exact congrArg TopK.element (GenLoop.ext _ _ fun _ => unposition_fixedPosition hy _)

def assemblyEquivOfFixed (x : Proper.Simplex G) :
    (crossedSystem α x).Limit j ≃+ TopK.K 𝕜 (CrossedProduct α) j :=
  AddCommGroup.DirectLimit.congr
    (fun a => AddEquiv.ofBijective _ (forgetAt_bijective_of_fixed (x := x) hy a))
    (fun a b h => AddMonoidHom.ext ((crossedSystem α x).forgetAt_transition a b h))

include hy in
theorem assemblyEquivOfFixed_apply (x : Proper.Simplex G) (z : (crossedSystem α x).Limit j) :
    assemblyEquivOfFixed hy x z = (crossedSystem α x).evaluate j z := by
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih a z =>
    unfold assemblyEquivOfFixed BottSystem.evaluate
    rw [AddCommGroup.DirectLimit.congr_apply_of, AddCommGroup.DirectLimit.map_apply_of]
    rfl

def finiteAssemblyEquiv (α : IsometricAction 𝕜 G A) [Finite G] (j : ℤ) :
    (crossedSystem α (Proper.center (⊥ : Subgroup G)).val).Limit j ≃+
      TopK.K 𝕜 (CrossedProduct α) j :=
  assemblyEquivOfFixed (α := α) (j := j) (y := (Proper.center (⊤ : Subgroup G)).val)
    (fun g => (Proper.center (⊤ : Subgroup G)).property g (Subgroup.mem_top g))
    (Proper.center (⊥ : Subgroup G)).val

theorem finite_assembly_bijective (α : IsometricAction 𝕜 G A) [Finite G] (j : ℤ) :
    Function.Bijective (crossedAssembly α j) := by
  have he : (finiteAssemblyEquiv α j : _ → _) = crossedAssembly α j := by
    funext z
    apply assemblyEquivOfFixed_apply
  rw [← he]
  exact (finiteAssemblyEquiv α j).bijective

end Bost.CoefficientAssembly
