module

public import Bost.Amenable.Asymptotic.Cycle
public import Bost.Amenable.Asymptotic.ModuleAction

@[expose] public section

noncomputable section
open Filter Topology
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G}

namespace HilbertObj

variable (E : HilbertObj B) (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)
  (hπ : ∀ (g : G) (a : A.alg.carrier), E.module.translate g (π a) = π (A.alg.action g a))
  (X : E.module.hilbert.adjointable)

theorem commutator_star_mem
    (hc : ∀ a, (π a * X - X * π a).val ∈ E.module.hilbert.compactOperators) (a : A.alg.carrier) :
    (π a * star X - star X * π a).val ∈ E.module.hilbert.compactOperators := by
  have h : π a * star X - star X * π a = -star (π (star a) * X - X * π (star a)) := by
    rw [star_sub, star_mul, star_mul, ← map_star π, star_star, neg_sub]
  rw [h]
  exact E.module.hilbert.compactOperators.neg_mem
    (KK.Uniqueness.star_val_mem_compact E.module.hilbert (hc (star a)))

theorem translate_star_defect_eq (g : G) (a : A.alg.carrier) :
    (E.module.translate g (star X) - star X) * π a =
      star (π (star a) * (E.module.translate g X - X)) := by
  have hs : E.module.translate g (star X) = star (E.module.translate g X) :=
    IsometricAction.PreservesStar.map_star (α := multiplierAction E.module) g X
  rw [star_mul, star_sub, ← map_star π, star_star, hs]

theorem translate_star_defect_mem
    (ht : ∀ (g : G) (a : A.alg.carrier),
      (π a * (E.module.translate g X - X)).val ∈ E.module.hilbert.compactOperators)
    (g : G) (a : A.alg.carrier) :
    ((E.module.translate g (star X) - star X) * π a).val ∈ E.module.hilbert.compactOperators := by
  rw [E.translate_star_defect_eq]
  exact KK.Uniqueness.star_val_mem_compact E.module.hilbert (ht g (star a))

theorem continuous_translate_star_defect
    (hcont : ∀ a : A.alg.carrier, Continuous fun g : G => π a * (E.module.translate g X - X))
    (a : A.alg.carrier) :
    Continuous fun g : G => (E.module.translate g (star X) - star X) * π a := by
  simp only [E.translate_star_defect_eq]
  exact (hcont (star a)).star

include hπ in
theorem translate_commutator_eq (g : G) (a : A.alg.carrier) :
    π a * E.module.translate g X - E.module.translate g X * π a =
      multiplierAction E.module g (π (A.alg.action g⁻¹ a) * X - X * π (A.alg.action g⁻¹ a)) := by
  have h : multiplierAction E.module g (π (A.alg.action g⁻¹ a)) = π a := by
    change E.module.translate g (π (A.alg.action g⁻¹ a)) = π a
    rw [hπ]
    exact congrArg π (DFunLike.congr_fun (show A.alg.action.toMonoidHom g *
      A.alg.action.toMonoidHom g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one]) a)
  rw [map_sub, map_mul, map_mul, h]
  rfl

theorem translate_defect_eq (g : G) (a : A.alg.carrier) :
    (E.module.translate g X - X) * π a =
      π a * (E.module.translate g X - X) -
        (π a * E.module.translate g X - E.module.translate g X * π a) + (π a * X - X * π a) := by
  noncomm_ring

include hπ in
theorem translate_defect_mem
    (hc : ∀ a, (π a * X - X * π a).val ∈ E.module.hilbert.compactOperators)
    (ht : ∀ (g : G) (a : A.alg.carrier),
      (π a * (E.module.translate g X - X)).val ∈ E.module.hilbert.compactOperators)
    (g : G) (a : A.alg.carrier) :
    ((E.module.translate g X - X) * π a).val ∈ E.module.hilbert.compactOperators := by
  rw [E.translate_defect_eq, E.translate_commutator_eq π hπ]
  exact E.module.hilbert.compactOperators.add_mem
    (E.module.hilbert.compactOperators.sub_mem (ht g a)
      (E.module.translate_mem_compact g (hc (A.alg.action g⁻¹ a)))) (hc a)

include hπ in
theorem continuous_translate_defect [IsTopologicalGroup G]
    (hc : ∀ a, (π a * X - X * π a).val ∈ E.module.hilbert.compactOperators)
    (hcont : ∀ a : A.alg.carrier, Continuous fun g : G => π a * (E.module.translate g X - X))
    (a : A.alg.carrier) :
    Continuous fun g : G => (E.module.translate g X - X) * π a := by
  have hπc : Continuous π :=
    AddMonoidHomClass.continuous_of_bound π 1 fun a =>
      (NonUnitalStarAlgHom.norm_apply_le π a).trans_eq (one_mul _).symm
  have hb : Continuous fun g : G => π (A.alg.action g⁻¹ a) :=
    hπc.comp ((IsometricAction.StronglyContinuous.continuous_orbit (α := A.alg.action) a).comp
      continuous_inv)
  let k (g : G) : E.compacts.alg.carrier :=
    ⟨π (A.alg.action g⁻¹ a) * X - X * π (A.alg.action g⁻¹ a), hc _⟩
  have hk : Continuous k :=
    Continuous.subtype_mk ((hb.mul continuous_const).sub (continuous_const.mul hb)) _
  have hgk : Continuous fun g : G => E.compacts.alg.action g (k g) :=
    E.compacts.alg.action.continuous_uncurry.comp (continuous_id.prodMk hk)
  have h : Continuous fun g : G =>
      π a * E.module.translate g X - E.module.translate g X * π a := by
    simp only [E.translate_commutator_eq π hπ]
    exact continuous_subtype_val.comp hgk
  simp only [E.translate_defect_eq π X]
  exact ((hcont a).sub h).add continuous_const

end HilbertObj

namespace ModuleFiber

variable {P : HilbertObj B.path} {t : I} {E : HilbertObj B} (f : ModuleFiber P t E)

theorem eq_of_inner_left {x y : E.module.hilbert.V}
    (h : ∀ z, E.module.hilbert.inner (f.map z) x = E.module.hilbert.inner (f.map z) y) : x = y := by
  have h0 (w : E.module.hilbert.V) : E.module.hilbert.inner w (x - y) = 0 := by
    refine f.dense.induction_on (p := fun w => E.module.hilbert.inner w (x - y) = 0) w
      (isClosed_eq (E.module.hilbert.continuous_pairing.comp
        (continuous_id.prodMk continuous_const)) continuous_const) fun z => ?_
    change E.module.hilbert.innerCLM (f.map z) (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (h z)
  have hn := E.module.hilbert.inner_norm (x - y)
  rw [h0, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hn.symm))

theorem map_star (T : E.module.hilbert.adjointable) (S : P.module.hilbert.adjointable)
    (h : ∀ x, T.val (f.map x) = f.map (S.val x)) (x : P.module.hilbert.V) :
    (star T).val (f.map x) = f.map ((star S).val x) := by
  refine f.eq_of_inner_left fun z => ?_
  rw [← E.module.hilbert.isAdjoint_star T, h, f.inner, f.inner,
    P.module.hilbert.isAdjoint_star S z x]

end ModuleFiber

end Bost.Asymptotic
