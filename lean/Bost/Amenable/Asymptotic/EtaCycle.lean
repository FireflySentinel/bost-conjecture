module

public import Bost.Amenable.Asymptotic.Cycle
public import Bost.Amenable.Asymptotic.EtaModule

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace OddCycle

variable {A B : Obj.{u} ℂ G} (c : OddCycle A B)

def product (a : A.alg.carrier) : c.target.module.hilbert.adjointable :=
  c.representation a * c.operator

def centralSet : Set c.target.module.hilbert.adjointable :=
  range c.representation ∪ range c.product

theorem continuous_representation : Continuous c.representation :=
  AddMonoidHomClass.continuous_of_bound c.representation 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le c.representation a).trans_eq (one_mul _).symm

theorem translate_representation (g : G) (a : A.alg.carrier) :
    multiplierAction c.target.module g (c.representation a) =
      c.representation (A.alg.action g a) :=
  c.representation_equivariant g a

theorem continuous_orbit_representation (a : A.alg.carrier) :
    Continuous fun g : G => multiplierAction c.target.module g (c.representation a) := by
  simp only [translate_representation]
  exact c.continuous_representation.comp
    (IsometricAction.StronglyContinuous.continuous_orbit (α := A.alg.action) a)

theorem translate_product (g : G) (a : A.alg.carrier) :
    multiplierAction c.target.module g (c.product a) =
      c.representation (A.alg.action g a) * c.operator +
        c.representation (A.alg.action g a) *
          (c.target.module.translate g c.operator - c.operator) := by
  rw [product, map_mul (multiplierAction c.target.module g), translate_representation, mul_sub,
    add_sub_cancel]
  rfl

theorem continuous_orbit_product (a : A.alg.carrier) :
    Continuous fun g : G => multiplierAction c.target.module g (c.product a) := by
  simp only [translate_product]
  have hπα : Continuous fun g : G => c.representation (A.alg.action g a) :=
    c.continuous_representation.comp
      (IsometricAction.StronglyContinuous.continuous_orbit (α := A.alg.action) a)
  refine (hπα.mul continuous_const).add (continuous_iff_continuousAt.mpr fun g₀ => ?_)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let w (g : G) := c.target.module.translate g c.operator - c.operator
  have hw (g : G) : ‖w g‖ ≤ 2 * ‖c.operator‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [two_mul]
    exact congrArg (· + ‖c.operator‖)
      ((multiplierAction c.target.module).norm_toMonoidHom g c.operator)
  have h1 : Tendsto (fun g : G => ‖c.representation (A.alg.action g a) -
      c.representation (A.alg.action g₀ a)‖ * (2 * ‖c.operator‖)) (𝓝 g₀) (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hπα.tendsto g₀)).mul_const
      (2 * ‖c.operator‖)
    rwa [zero_mul] at h
  have h2 : Tendsto (fun g : G => ‖c.representation (A.alg.action g₀ a) * w g -
      c.representation (A.alg.action g₀ a) * w g₀‖) (𝓝 g₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((c.continuous_translate (A.alg.action g₀ a)).tendsto g₀)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h3
  change ‖c.representation (A.alg.action g a) * w g -
    c.representation (A.alg.action g₀ a) * w g₀‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (c.representation (A.alg.action g₀ a) * w g) _).trans (add_le_add ?_ le_rfl)
  rw [← sub_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hw g) (norm_nonneg _))

theorem product_mul_sub_mem (a b : A.alg.carrier) :
    c.product (a * b) - c.product a * c.product b ∈ range c.target.compactsInclusion := by
  have h : c.product (a * b) - c.product a * c.product b =
      -(c.representation (a * b) * (c.operator * c.operator - c.operator)) +
        c.representation a *
          ((c.representation b * c.operator - c.operator * c.representation b) * c.operator) := by
    simp only [product, map_mul]
    noncomm_ring
  rw [h, c.target.mem_range_compactsInclusion]
  refine c.target.module.hilbert.compactOperators.add_mem
    (c.target.module.hilbert.compactOperators.neg_mem (c.compact_square (a * b))) ?_
  refine c.target.module.hilbert.adjointable_mul_mem_compact (c.representation a) ?_
  have h'' : (c.representation b * c.operator - c.operator * c.representation b).val ∈
      c.target.module.hilbert.compactOperators := c.compact_commutator b
  exact c.target.module.hilbert.mul_adjointable_mem_compact c.operator h''

theorem product_star_sub_mem (a : A.alg.carrier) :
    c.product (star a) - star (c.product a) ∈ range c.target.compactsInclusion := by
  have h : c.product (star a) - star (c.product a) =
      (c.representation (star a) * c.operator - c.operator * c.representation (star a)) +
        star (c.representation a * (star c.operator - c.operator)) := by
    rw [product, product, star_mul, star_mul, star_sub, star_star,
      ← map_star c.representation]
    noncomm_ring
  rw [h, c.target.mem_range_compactsInclusion]
  exact c.target.module.hilbert.compactOperators.add_mem (c.compact_commutator (star a))
    (KK.Uniqueness.star_val_mem_compact c.target.module.hilbert (c.compact_adjoint a))

theorem translate_product_sub_mem (g : G) (a : A.alg.carrier) :
    multiplierAction c.target.module g (c.product a) - c.product (A.alg.action g a) ∈
      range c.target.compactsInclusion := by
  rw [translate_product, product, add_sub_cancel_left, c.target.mem_range_compactsInclusion]
  exact c.compact_translate g (A.alg.action g a)

theorem isSeparable_centralSet : IsSeparable c.centralSet := by
  have : SeparableSpace A.alg.carrier := inferInstance
  exact (isSeparable_range c.continuous_representation).union
    (isSeparable_range (c.continuous_representation.mul continuous_const))

theorem continuous_orbit_of_mem_centralSet (m : c.target.module.hilbert.adjointable)
    (hm : m ∈ c.centralSet) :
    Continuous fun g : G => multiplierAction c.target.module g m := by
  rcases hm with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact c.continuous_orbit_representation a
  · exact c.continuous_orbit_product a

end OddCycle

end Bost.Asymptotic
