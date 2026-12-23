module

public import Bost.Amenable.HigsonKasparovStageCore
public import Bost.Amenable.HigsonKasparovDeformationStage
public import Bost.Amenable.HigsonKasparovContinuousField
public import Bost.Amenable.HigsonKasparovConjugation

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

local instance : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _

local instance (m : ℕ) : PartialOrder (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrder _
local instance (m : ℕ) : StarOrderedRing (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

local instance (m : ℕ) : PartialOrder (Operators (RealVec m)) :=
  CStarAlgebra.spectralOrder _
local instance (m : ℕ) : StarOrderedRing (Operators (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

theorem continuous_mapDeformationC0_family {T B C : Type*} [TopologicalSpace T]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] (φ : T → B →⋆ₙₐ[ℂ] C)
    (hφ : ∀ y,Continuous fun a => φ a y) (s : C₀(ℝ,B)) :
    Continuous fun a => mapDeformationC0 (X:=ℝ) (φ a) s := by
  refine continuous_iff_continuousAt.mpr fun b => continuousAt_zeroAtInfty_of_eventually _ b
    fun ε hε => ?_
  have htb : TotallyBounded (range s) :=
    ((ZeroAtInftyContinuousMapClass.zero_at_infty s).isCompact_insert_range_of_cocompact
      (map_continuous s)).totallyBounded.subset (subset_insert _ _)
  obtain ⟨t,-,htf,hcov⟩ := finite_approx_of_totallyBounded htb (ε/3) (by positivity)
  have ht : ∀ᶠ a in 𝓝 b,∀ y ∈ t,‖φ a y-φ b y‖<ε/3 := by
    refine htf.eventually_all.mpr fun y _ => ?_
    exact (tendsto_iff_norm_sub_tendsto_zero.mp ((hφ y).tendsto b)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [ht] with a ha x
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov (mem_range_self x))
  rw [mem_ball,dist_eq_norm] at hxy
  have hle (c : T) (u v : B) : ‖φ c u-φ c v‖ ≤ ‖u-v‖ := by
    rw [← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le (φ c) _
  change ‖φ a (s x)-φ b (s x)‖ ≤ ε
  have h₁ : φ a (s x)-φ b (s x)=(φ a (s x)-φ a y)+(φ a y-φ b y)+(φ b y-φ b (s x)) := by abel
  rw [h₁]
  have h₂ : ‖φ b y-φ b (s x)‖ ≤ ε/3 := by
    rw [norm_sub_rev] at hxy
    exact (hle b _ _).trans hxy.le
  refine norm_add₃_le.trans ((add_le_add (add_le_add ((hle a _ _).trans hxy.le) (ha y hy).le)
    h₂).trans_eq ?_)
  ring

theorem continuous_suspendedMatrixOperator_family {T A V I : Type*} [TopologicalSpace T]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I]
    [PartialOrder (V →L[ℂ] V)] [StarOrderedRing (V →L[ℂ] V)] (ev : T → A →⋆ₙₐ[ℂ] (V →L[ℂ] V))
    (hev : ∀ y,Continuous fun a => ev a y) (x : C₀(ℝ,CStarMatrix I I A)) :
    Continuous fun a => suspendedMatrixOperator (ev a) x := by
  refine continuous_mapDeformationC0_family
    (fun a => (matrixOperatorEquiv (I:=I) (V:=V)).toStarAlgHom.toNonUnitalStarAlgHom.comp
      (CStarMatrix.mapₙₐ (ev a))) (fun M => ?_) x
  have h₁ : Continuous fun a => CStarMatrix.mapₙₐ (n:=I) (ev a) M :=
    CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun i => continuous_pi fun j => hev (M i j))
  exact (OAI.WeakPureInfiniteness.nonUnitalStarHom_continuous
    (matrixOperatorEquiv (I:=I) (V:=V)).toStarAlgHom.toNonUnitalStarAlgHom).comp h₁

def toBoundedHom {T A C : Type*} [TopologicalSpace T] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra C] (φ : T → A →⋆ₙₐ[ℂ] C) (hφ : ∀ x,Continuous fun a => φ a x) :
    A →⋆ₙₐ[ℂ] (T →ᵇ C) where
  toFun x := BoundedContinuousFunction.ofNormedAddCommGroup (fun a => φ a x) (hφ x) ‖x‖
    fun a => NonUnitalStarAlgHom.norm_apply_le (φ a) x
  map_smul' c x := BoundedContinuousFunction.ext fun a => map_smul (φ a) c x
  map_zero' := BoundedContinuousFunction.ext fun a => map_zero (φ a)
  map_add' x y := BoundedContinuousFunction.ext fun a => map_add (φ a) x y
  map_mul' x y := BoundedContinuousFunction.ext fun a => map_mul (φ a) x y
  map_star' x := BoundedContinuousFunction.ext fun a => map_star (φ a) x

theorem toBoundedHom_apply {T A C : Type*} [TopologicalSpace T] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra C] (φ : T → A →⋆ₙₐ[ℂ] C) (hφ : ∀ x,Continuous fun a => φ a x) (x : A)
    (a : T) : toBoundedHom φ hφ x a=φ a x := rfl

theorem continuous_family_apply {T A C : Type*} [TopologicalSpace T] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra C] (Φ : T → A →⋆ₙₐ[ℂ] C) (z : T → A) (hz : Continuous z)
    (hΦ : ∀ b,Continuous fun a => Φ a (z b)) : Continuous fun a => Φ a (z a) := by
  refine continuous_iff_continuousAt.mpr fun b => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h₁ : Tendsto (fun a => ‖z a-z b‖) (𝓝 b) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hz.tendsto b)
  have h₂ := h₁.add (tendsto_iff_norm_sub_tendsto_zero.mp ((hΦ b).tendsto b))
  rw [add_zero] at h₂
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Φ a (z b)) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le (Φ a) _

theorem tendsto_norm_of_norm_eq {α E F G K : Type*} [Norm E] [Norm F] [Norm G] [Norm K]
    {l : Filter α} (f : α → E) (g : α → F) (c : G) (d : K) (h₁ : ∀ a,‖f a‖=‖g a‖)
    (h₂ : ‖c‖=‖d‖) (h : Tendsto (fun a => ‖g a‖) l (𝓝 ‖d‖)) :
    Tendsto (fun a => ‖f a‖) l (𝓝 ‖c‖) := by
  rw [h₂]
  exact h.congr fun a => (h₁ a).symm

section PairSection

variable {F A C : Type*} [NonUnitalCStarAlgebra F] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra C] (ψ₀ : F →⋆ₙₐ[ℂ] A) (ψ : Time → F →⋆ₙₐ[ℂ] C)
  (hψ : ∀ x,Continuous fun a => ψ a x) (S : NonUnitalStarSubalgebra ℂ F) [IsClosed (S : Set F)]

def pairSection : S →⋆ₙₐ[ℂ] ContinuousField.Sections A C :=
  (ψ₀.prod (toBoundedHom ψ hψ)).comp (NonUnitalStarSubalgebraClass.subtype S)

omit [IsClosed (S : Set F)] in
theorem pairSection_fst (x : S) : (pairSection ψ₀ ψ hψ S x).1=ψ₀ x.val := rfl

omit [IsClosed (S : Set F)] in
theorem pairSection_snd (x : S) (a : Time) : (pairSection ψ₀ ψ hψ S x).2 a=ψ a x.val := rfl

omit [IsClosed (S : Set F)] in
theorem tendsto_norm_pairSection {l : Filter Time} (x : S)
    (h : Tendsto (fun a => ‖ψ a x.val‖) l (𝓝 ‖ψ₀ x.val‖)) :
    Tendsto (fun a => ‖(pairSection ψ₀ ψ hψ S x).2 a‖) l (𝓝 ‖(pairSection ψ₀ ψ hψ S x).1‖) :=
  h

omit [IsClosed (S : Set F)] in
theorem pairSection_snd_of (p : C → Prop) (x : S) (a : Time) (h : p (ψ a x.val)) :
    p ((pairSection ψ₀ ψ hψ S x).2 a) :=
  h

end PairSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem continuous_stagePositive (x : StageDeformation P) :
    Continuous fun a : Time => deformationStagePositive (finiteAffineDim H P) a x :=
  continuous_suspendedMatrixOperator_family
    (fun a : Time => evaluationTime (E:=RealVec (finiteAffineDim H P)) a)
    (fun y => y.val.2.continuous) x

end Bost.Amenable.HigsonKasparov
