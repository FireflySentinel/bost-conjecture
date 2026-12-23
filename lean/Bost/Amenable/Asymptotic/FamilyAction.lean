module

public import Bost.CrossedProduct.Basic
public import Definitions.LocallyCompact.StronglyContinuous
public import Definitions.Analytic.CrossedInvolution
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace OAI.WeakPureInfiniteness
open scoped unitInterval

namespace Bost.Asymptotic

section Family

variable {G E B : Type*} [Group G] [TopologicalSpace G]

section Comp

variable [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [ContinuousStar E]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [ContinuousStar B]

def compLeftHom (φ : E →⋆ₙₐ[ℂ] B) (hφ : Continuous φ) : C(I,E) →⋆ₙₐ[ℂ] C(I,B) where
  toFun f := ⟨fun s => φ (f s),hφ.comp f.continuous⟩
  map_zero' := ContinuousMap.ext fun _ => map_zero φ
  map_add' f g := ContinuousMap.ext fun s => map_add φ (f s) (g s)
  map_mul' f g := ContinuousMap.ext fun s => map_mul φ (f s) (g s)
  map_smul' c f := ContinuousMap.ext fun s => map_smul φ c (f s)
  map_star' f := ContinuousMap.ext fun s => map_star φ (f s)

theorem compLeftHom_apply (φ : E →⋆ₙₐ[ℂ] B) (hφ : Continuous φ) (f : C(I,E)) (s : I) :
    compLeftHom φ hφ f s=φ (f s) := rfl

end Comp

section Surjective

variable [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra B]

theorem compLeftHom_surjective (φ : E →⋆ₙₐ[ℂ] B) (hc : Continuous φ)
    (hφ : Function.Surjective φ) : Function.Surjective (compLeftHom φ hc) := by
  have hd : DenseRange (compLeftHom φ hc) := by
    refine Metric.denseRange_iff.mpr fun f ε hε => ?_
    let U (s : I) : Set E := {e | ‖φ e-f s‖<ε/2}
    have hU (s : I) : Convex ℝ (U s) := by
      intro a ha b hb u v hu hv huv
      change ‖φ (u • a+v • b)-f s‖<ε/2
      have h : φ (u • a+v • b)=u • φ a+v • φ b := by
        rw [map_add,← Complex.coe_smul u a,← Complex.coe_smul v b,map_smul,map_smul,
          Complex.coe_smul,Complex.coe_smul]
      have hm := (convex_ball (f s) (ε/2)) (x:=φ a) (mem_ball_iff_norm.mpr ha)
        (y:=φ b) (mem_ball_iff_norm.mpr hb) hu hv huv
      rw [h]
      exact mem_ball_iff_norm.mp hm
    have hc (s : I) : ∃ c : E,∀ᶠ y in 𝓝 s,c ∈ U y := by
      obtain ⟨c,hc⟩ := hφ (f s)
      refine ⟨c,?_⟩
      have h := Metric.continuousAt_iff'.mp (f.continuous.continuousAt (x:=s)) (ε/2) (half_pos hε)
      filter_upwards [h] with y hy
      change ‖φ c-f y‖<ε/2
      rw [hc,← dist_eq_norm,dist_comm]
      exact hy
    obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local_const hU hc
    refine ⟨g,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    rw [dist_comm,dist_eq_norm]
    exact (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun s => (hg s).le
  intro f
  have h : f ∈ closure (range (compLeftHom φ hc)) := hd f
  rwa [(nonUnitalStarHom_isClosed_range (compLeftHom φ hc)).closure_eq] at h

end Surjective

section Action

variable [NonUnitalNormedRing E] [NormedSpace ℂ E]

variable (α : I → IsometricAction ℂ G E)
  (hα : Continuous fun p : (I × G) × E => α p.1.1 p.1.2 p.2)

def familyTranslate (g : G) (f : C(I,E)) : C(I,E) :=
  ⟨fun s => α s g (f s),hα.comp ((continuous_id.prodMk continuous_const).prodMk f.continuous)⟩

theorem familyTranslate_one (f : C(I,E)) : familyTranslate α hα 1 f=f :=
  ContinuousMap.ext fun s => (α s).one_apply (f s)

theorem familyTranslate_mul (g h : G) (f : C(I,E)) :
    familyTranslate α hα (g*h) f=familyTranslate α hα g (familyTranslate α hα h f) :=
  ContinuousMap.ext fun s => (α s).mul_apply g h (f s)

def familyAction : IsometricAction ℂ G C(I,E) where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := familyTranslate α hα g
          invFun := familyTranslate α hα g⁻¹
          left_inv := fun f => by
            rw [← familyTranslate_mul,inv_mul_cancel,familyTranslate_one]
          right_inv := fun f => by
            rw [← familyTranslate_mul,mul_inv_cancel,familyTranslate_one]
          map_mul' := fun f h => ContinuousMap.ext fun s => map_mul (α s g) (f s) (h s)
          map_add' := fun f h => ContinuousMap.ext fun s => map_add (α s g) (f s) (h s) }
      map_one' := RingEquiv.ext (familyTranslate_one α hα)
      map_mul' := fun g h => RingEquiv.ext (familyTranslate_mul α hα g h) }
  norm_toMonoidHom g f := by
    change ‖familyTranslate α hα g f‖=‖f‖
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun s =>
        ((α s).norm_apply g (f s)).trans_le (f.norm_coe_le_norm s)
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro s
      exact ((α s).norm_apply g (f s)).symm.trans_le
        ((familyTranslate α hα g f).norm_coe_le_norm s)
  smul_toMonoidHom g r f := ContinuousMap.ext fun s => (α s).map_smul g r (f s)

theorem familyAction_apply (g : G) (f : C(I,E)) (s : I) : familyAction α hα g f s=α s g (f s) := rfl

theorem familyAction_preservesStar [StarRing E] [ContinuousStar E]
    (h : ∀ s,(α s).PreservesStar) :
    (familyAction α hα).PreservesStar :=
  ⟨fun g f => ContinuousMap.ext fun s => (h s).map_star g (f s)⟩

theorem familyAction_stronglyContinuous : (familyAction α hα).StronglyContinuous where
  continuous_orbit f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : G × I => α p.2 p.1 (f p.2)
    exact hα.comp ((continuous_snd.prodMk continuous_fst).prodMk (f.continuous.comp continuous_snd))

end Action

end Family

end Bost.Asymptotic

