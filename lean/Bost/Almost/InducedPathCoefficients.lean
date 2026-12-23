module

public import Bost.Almost.InducedCoefficients
public import Bost.Analytic.KasparovPathAction
public import Bost.Analytic.KasparovCoefficientEquiv

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped BoundedContinuousFunction
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (K : Subgroup G) {B : Type*} [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ K B} [β.PreservesStar]
    {J : Type*} [TopologicalSpace J] [CompactSpace J] [LocallyCompactSpace J]


abbrev pathBeta := sectionAction (J := J) β

def inducedPathAt (f : Induced K (sectionAction (J := J) β)) (t : J) : Induced K β := by
  let F := (f : G →ᵇ C(J,B))
  let u := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => F g t)
    ((ContinuousMap.evalCLM ℂ (M := B) t).continuous.comp F.continuous) ‖f‖
    (fun g => ((F g).norm_coe_le_norm t).trans (f.norm_apply_le g))
  exact ⟨u,fun g k => congrArg (fun v : C(J,B) => v t) (f.apply_mul g k),
    f.vanishes.mono (fun g => (F g).norm_coe_le_norm t)⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [LocallyCompactSpace J] in
@[simp] theorem inducedPathAt_apply (f : Induced K (sectionAction (J := J) β)) (t : J) (g : G) :
    (inducedPathAt K f t : G →ᵇ B) g = (f : G →ᵇ C(J,B)) g t := rfl

theorem inducedPathAt_continuous (f : Induced K (sectionAction (J := J) β)) : Continuous (inducedPathAt K f) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨C,hC,hsmall⟩ := f.vanishes (ε/4) (by positivity)
  obtain ⟨D,hD,hCD⟩ := exists_isCompact_image_superset K hC
  let F := (f : G →ᵇ C(J,B))
  have hF : Continuous fun z : J × G => F z.2 z.1 :=
    continuous_eval.comp ((F.continuous.comp continuous_snd).prodMk continuous_fst)
  have hc : Continuous fun z : J × G => ‖F z.2 z.1-F z.2 t‖ :=
    (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm
  have he : ∀ᶠ w in 𝓝 t, ∀ g ∈ D, ‖F g w-F g t‖ < ε/2 := by
    apply hD.eventually_forall_of_forall_eventually
    intro g hg
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp only [sub_self,norm_zero]; positivity))
  filter_upwards [he] with w hw
  rw [dist_eq_norm]
  refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr (fun g => ?_)).trans_lt (half_lt_self hε)
  change ‖F g w-F g t‖ ≤ ε/2
  by_cases hg : (g:G ⧸ K) ∈ C
  · obtain ⟨y,hy,hyx⟩ := hCD hg
    obtain ⟨k,rfl⟩ : ∃ k : K, g = y*k := ⟨⟨y⁻¹*g,QuotientGroup.eq.1 hyx⟩,by simp⟩
    change ‖(f:G →ᵇ C(J,B)) (y*k) w-(f:G →ᵇ C(J,B)) (y*k) t‖ ≤ ε/2
    rw [f.apply_mul,sectionAction_apply,sectionAction_apply,← map_sub,IsometricAction.norm_apply]
    exact (hw y hy).le
  · have hw := (F g).norm_coe_le_norm w
    have ht := (F g).norm_coe_le_norm t
    exact (norm_sub_le _ _).trans (by linarith [hsmall g hg])

def inducedPathToContinuous (f : Induced K (sectionAction (J := J) β)) : C(J,Induced K β) :=
  ⟨inducedPathAt K f,inducedPathAt_continuous K f⟩

def continuousToInducedPathRaw (f : C(J,Induced K β)) (g : G) : C(J,B) :=
  ⟨fun t => (f t : G →ᵇ B) g, ((BoundedContinuousFunction.evalCLM ℂ g).comp (inducedSubalgebra K β).toSubmodule.subtypeL).continuous.comp f.continuous⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [CompactSpace J] [LocallyCompactSpace J] in
theorem continuousToInducedPathRaw_continuous (f : C(J,Induced K β)) : Continuous (continuousToInducedPathRaw K f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (((continuous_subtype_val.comp f.continuous).comp continuous_snd).prodMk continuous_fst)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [LocallyCompactSpace J] in
theorem continuousToInducedPathRaw_uniformTail (f : C(J,Induced K β)) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Set (G ⧸ K), IsCompact D ∧ ∀ g : G, QuotientGroup.mk g ∉ D → ∀ t : J, ‖(f t : G →ᵇ B) g‖ ≤ ε/2 := by
  classical
  choose D hD hd using fun t => (f t).vanishes (ε/4) (by positivity)
  let U (t : J) := {w : J | dist (f w) (f t) < ε/4}
  have hU (t : J) : IsOpen (U t) := Metric.isOpen_ball.preimage f.continuous
  have hcov : (univ : Set J) ⊆ ⋃ t, U t := fun t _ => mem_iUnion.mpr ⟨t,by simp [U,hε]⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  refine ⟨⋃ t ∈ S, D t, S.finite_toSet.isCompact_biUnion (fun t _ => hD t),?_⟩
  intro g hg t
  obtain ⟨w,hw,htw⟩ := mem_iUnion₂.mp (hS (mem_univ t))
  have hgt : QuotientGroup.mk g ∉ D w := fun h => hg (mem_iUnion₂.mpr ⟨w,hw,h⟩)
  have hclose : ‖(f t:G →ᵇ B) g-(f w:G →ᵇ B) g‖ ≤ dist (f t) (f w) := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist g
  change dist (f t) (f w) < ε/4 at htw
  exact (norm_le_norm_sub_add ((f t:G →ᵇ B) g) ((f w:G →ᵇ B) g)).trans (by linarith [hd w g hgt])

def continuousToInducedPath (f : C(J,Induced K β)) : Induced K (sectionAction (J := J) β) := by
  let F := continuousToInducedPathRaw K f
  let T := BoundedContinuousFunction.ofNormedAddCommGroup F (continuousToInducedPathRaw_continuous K f) ‖f‖
    (fun g => (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (fun t => ((f t).norm_apply_le g).trans (f.norm_coe_le_norm t)))
  refine ⟨T,fun g k => ContinuousMap.ext (fun t => (f t).apply_mul g k),?_⟩
  intro ε hε
  obtain ⟨D,hD,hsmall⟩ := continuousToInducedPathRaw_uniformTail K f ε hε
  exact ⟨D,hD,fun g hg => ((ContinuousMap.norm_le _ (half_pos hε).le).mpr (hsmall g hg)).trans_lt (half_lt_self hε)⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [LocallyCompactSpace J] in
@[simp] theorem continuousToInducedPath_apply (f : C(J,Induced K β)) (g : G) (t : J) :
    (continuousToInducedPath K f : G →ᵇ C(J,B)) g t = (f t : G →ᵇ B) g := rfl

theorem inducedPathToContinuous_norm_le (f : Induced K (sectionAction (J := J) β)) : ‖inducedPathToContinuous K f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun g =>
    (((f:G →ᵇ C(J,B)) g).norm_coe_le_norm t).trans (f.norm_apply_le g)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [LocallyCompactSpace J] in
theorem continuousToInducedPath_norm_le (f : C(J,Induced K β)) : ‖continuousToInducedPath K f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun g => (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t =>
    ((f t).norm_apply_le g).trans (f.norm_coe_le_norm t)

local instance : StarRing (Induced K β) := inferInstance
local instance : ContinuousStar (Induced K β) := inferInstance
local instance : IsTopologicalSemiring (Induced K β) := inferInstance
local instance : StarRing C(J,Induced K β) :=
  { ContinuousMap.starAddMonoid, ContinuousMap.starMul with }

def inducedPathCoefficientEquiv : IsometricStarAlgebraEquiv ℂ (Induced K (sectionAction (J := J) β)) C(J,Induced K β) where
  toLinearIsometryEquiv :=
    { toFun := inducedPathToContinuous K
      invFun := continuousToInducedPath K
      left_inv f := Subtype.ext (BoundedContinuousFunction.ext fun g => ContinuousMap.ext fun t => rfl)
      right_inv f := ContinuousMap.ext fun t => Subtype.ext (BoundedContinuousFunction.ext fun g => rfl)
      map_add' f g := ContinuousMap.ext fun t => Subtype.ext (BoundedContinuousFunction.ext fun x => rfl)
      map_smul' a f := ContinuousMap.ext fun t => Subtype.ext (BoundedContinuousFunction.ext fun x => rfl)
      norm_map' f := le_antisymm (inducedPathToContinuous_norm_le K f) (by
        have h := continuousToInducedPath_norm_le K (inducedPathToContinuous K f)
        have e : continuousToInducedPath K (inducedPathToContinuous K f) = f := Subtype.ext (BoundedContinuousFunction.ext fun g => ContinuousMap.ext fun t => rfl)
        rwa [e] at h) }
  map_mul f g := ContinuousMap.ext fun t => Subtype.ext (BoundedContinuousFunction.ext fun x => rfl)
  map_star f := ContinuousMap.ext fun t => Subtype.ext (BoundedContinuousFunction.ext fun x => rfl)

theorem inducedPathCoefficientEquiv_equivariant (g : G) (f : Induced K (sectionAction (J := J) β)) :
    (inducedPathCoefficientEquiv K).toLinearIsometryEquiv (inducedAction K (sectionAction (J := J) β) g f) =
      sectionAction (inducedAction K β) g ((inducedPathCoefficientEquiv K).toLinearIsometryEquiv f) :=
  ContinuousMap.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

end Bost.Lafforgue.Dirac
