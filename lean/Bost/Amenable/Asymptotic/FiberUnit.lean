module

public import Bost.Amenable.Asymptotic.FiberRestriction
public import Bost.Amenable.Asymptotic.EtaModule

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace ModuleFiber

variable {B : Obj.{u} ℂ G} {P : HilbertObj B.path} {t : I} {E : HilbertObj B}
  (F : ModuleFiber P t E)

theorem compactsInclusion_compactsHom (k : P.compacts.alg.carrier) :
    E.compactsInclusion (F.compactsHom k) = F.operatorHom (P.compactsInclusion k) := rfl

theorem continuous_compactsHom : Continuous F.compactsHom :=
  AddMonoidHomClass.continuous_of_bound F.compactsHom 1 fun T =>
    (F.norm_compactsHom_le T).trans_eq (one_mul _).symm

def quasicentralUnit {S : Set P.module.hilbert.adjointable}
    (w : QuasicentralUnit P.compacts.alg.action P.compactsInclusion S)
    {S' : Set E.module.hilbert.adjointable} (hS : S' ⊆ F.operatorHom '' S) :
    QuasicentralUnit E.compacts.alg.action E.compactsInclusion S' where
  unit t := F.compactsHom (w.unit t)
  continuous_unit := F.continuous_compactsHom.comp w.continuous_unit
  positive t := by
    obtain ⟨b, hb⟩ := w.positive t
    exact ⟨F.compactsHom b, by rw [hb, map_mul, map_star]⟩
  norm_le_one t := (F.norm_compactsHom_le _).trans (w.norm_le_one t)
  approximate := F.tendsto_compactsHom_mul w.unit w.norm_le_one w.approximate
  central y hy := by
    obtain ⟨x, hx, hxy⟩ := hS hy
    have e (i : Set.Ici (1 : ℝ)) : F.operatorHom
        (P.compactsInclusion (w.unit i) * x - x * P.compactsInclusion (w.unit i)) =
          E.compactsInclusion (F.compactsHom (w.unit i)) * y -
            y * E.compactsInclusion (F.compactsHom (w.unit i)) := by
      rw [← hxy]
      exact (map_sub F.operatorHom _ _).trans (congrArg₂ (fun a b => a - b)
        (map_mul F.operatorHom (P.compactsInclusion (w.unit i)) x)
        (map_mul F.operatorHom x (P.compactsInclusion (w.unit i))))
    have h : Tendsto (fun i => F.operatorHom
        (P.compactsInclusion (w.unit i) * x - x * P.compactsInclusion (w.unit i))) atTop (𝓝 0) := by
      have h0 := (F.continuous_operatorHom.tendsto 0).comp (w.central x hx)
      rwa [map_zero] at h0
    exact h.congr e
  invariant K hK := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (w.invariant K hK) ε hε] with t ht g hg
    have h := ht g hg
    rw [dist_zero_left] at h ⊢
    rw [← F.compactsHom_equivariant, ← map_sub]
    exact (F.norm_compactsHom_le _).trans_lt h

end ModuleFiber

end Bost.Asymptotic
