module

public import Bost.Amenable.HigsonKasparovDeformationCommute
public import Bost.Lafforgue.Dirac.CompactOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public noncomputable section

open Filter Topology Set Metric ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov.Deformation

abbrev Time := Set.Ioc (0:ℝ) 1

def zeroFilter : Filter Time :=
  Filter.comap Subtype.val (𝓝 (0:ℝ))

theorem time_ne_zero (a : Time) : (a:ℝ) ≠ 0 := ne_of_gt a.property.1

theorem time_tendsto_zero : Tendsto (fun a : Time => (a:ℝ)) zeroFilter (𝓝 0) :=
  tendsto_comap

theorem time_tendsto_zero_punctured :
    Tendsto (fun a : Time => (a:ℝ)) zeroFilter (𝓝[{0}ᶜ] 0) :=
  tendsto_inf.mpr ⟨time_tendsto_zero,tendsto_principal.mpr (.of_forall time_ne_zero)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev Operators (E : Type*) [MeasureSpace E] := L2 E →L[ℂ] L2 E

abbrev Section (E : Type*) [NormedAddCommGroup E] [MeasureSpace E] :=
  C₀(E × E,ℂ) × (Time →ᵇ Operators E)

local instance sectionCStar : NonUnitalCStarAlgebra (Section E) :=
  inferInstanceAs (NonUnitalCStarAlgebra (C₀(E × E,ℂ) × (Time →ᵇ Operators E)))

local instance sectionAddMonoid : AddMonoid (Section E) :=
  inferInstanceAs (AddMonoid (C₀(E × E,ℂ) × (Time →ᵇ Operators E)))

local instance positiveFieldAddMonoid : AddMonoid (Time →ᵇ Operators E) :=
  (BoundedContinuousFunction.instAddCommGroup (α:=Time) (β:=Operators E)).toAddMonoid

local instance positiveFieldStarAddMonoid : StarAddMonoid (Time →ᵇ Operators E) :=
  BoundedContinuousFunction.instStarAddMonoid

theorem norm_quantizeElementary (f g : C₀(E,ℂ)) (a : ℝ) :
    ‖quantizeElementary f g a‖ ≤ ‖f‖*‖g‖ := by
  change ‖mulOp f.toBCF*frequencyOp g a‖ ≤ _
  exact (norm_mul_le _ _).trans
    (mul_le_mul (mulOp_norm _) (norm_frequencyOp g a) (norm_nonneg _) (norm_nonneg _))

def elementaryField (f g : C₀(E,ℂ)) : Time →ᵇ Operators E :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun a => quantizeElementary f g a,
      continuous_iff_continuousAt.mpr fun a =>
        (continuousAt_quantizeElementary f g a (time_ne_zero a)).comp
          continuous_subtype_val.continuousAt⟩
    (2*(‖f‖*‖g‖)) fun a b => by
      rw [dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_quantizeElementary f g a)
        (norm_quantizeElementary f g b))

theorem elementaryField_apply (f g : C₀(E,ℂ)) (a : Time) :
    elementaryField f g a = quantizeElementary f g a := rfl

def elementarySection (f g : C₀(E,ℂ)) : Section E :=
  (c0Product f g,elementaryField f g)

theorem elementarySection_smul (c : ℂ) (f g : C₀(E,ℂ)) :
    c • elementarySection f g=elementarySection (c • f) g := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    change c • (f z.1*g z.2)=(c • f z.1)*g z.2
    exact (smul_mul_assoc _ _ _).symm
  · apply BoundedContinuousFunction.ext
    intro a
    change c • (mulOp f.toBCF*frequencyOp g a)=mulOp (c • f).toBCF*frequencyOp g a
    have he : (c • f).toBCF=c • f.toBCF := BoundedContinuousFunction.ext fun _ => rfl
    rw [he,mulOp_smul,smul_mul_assoc]

def elementarySpan : Submodule ℂ (Section E) :=
  Submodule.span ℂ (range fun p : C₀(E,ℂ) × C₀(E,ℂ) => elementarySection p.1 p.2)

theorem elementary_mem_span (f g : C₀(E,ℂ)) : elementarySection f g ∈ elementarySpan :=
  Submodule.subset_span ⟨(f,g),rfl⟩

def vanishingSections : Submodule ℂ (Section E) where
  carrier := {x | x.1 = 0 ∧ Tendsto (fun a : Time => x.2 a) zeroFilter (𝓝 0)}
  zero_mem' := ⟨rfl,tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨hx₀,hx⟩ ⟨hy₀,hy⟩
    refine ⟨?_,?_⟩
    · change x.1+y.1=0
      rw [hx₀,hy₀,add_zero]
    · change Tendsto (fun a : Time => x.2 a+y.2 a) zeroFilter (𝓝 0)
      simpa only [add_zero] using hx.add hy
  smul_mem' := by
    rintro c x ⟨hx₀,hx⟩
    refine ⟨?_,?_⟩
    · change c • x.1=0
      rw [hx₀,smul_zero]
    · change Tendsto (fun a : Time => c • x.2 a) zeroFilter (𝓝 0)
      have h := hx.const_smul c
      have hz : c • (0 : Operators E)=0 := by
        apply ContinuousLinearMap.ext
        intro u
        change c • (0 : L2 E)=0
        exact smul_zero c
      rw [hz] at h
      exact h

theorem left_mul_vanishing (x y : Section E) (hy : y ∈ vanishingSections) :
    x*y ∈ vanishingSections := by
  change y.1=0 ∧ Tendsto (fun a : Time => y.2 a) zeroFilter (𝓝 0) at hy
  refine ⟨by change x.1*y.1=0; rw [hy.1,mul_zero],?_⟩
  change Tendsto (fun a => x.2 a*y.2 a) zeroFilter (𝓝 0)
  apply squeeze_zero_norm (a:=fun a => ‖x.2‖*‖y.2 a‖)
  · intro a
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (x.2.norm_coe_le_norm _) (norm_nonneg _))
  · simpa only [norm_zero,mul_zero] using hy.2.norm.const_mul ‖x.2‖

theorem vanishing_mul_right (x y : Section E) (hx : x ∈ vanishingSections) :
    x*y ∈ vanishingSections := by
  change x.1=0 ∧ Tendsto (fun a : Time => x.2 a) zeroFilter (𝓝 0) at hx
  refine ⟨by change x.1*y.1=0; rw [hx.1,zero_mul],?_⟩
  change Tendsto (fun a => x.2 a*y.2 a) zeroFilter (𝓝 0)
  apply squeeze_zero_norm (a:=fun a => ‖x.2 a‖*‖y.2‖)
  · intro a
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (y.2.norm_coe_le_norm _) (norm_nonneg _))
  · simpa only [norm_zero,zero_mul] using hx.2.norm.mul_const ‖y.2‖

theorem star_vanishing (x : Section E) (hx : x ∈ vanishingSections) :
    star x ∈ vanishingSections := by
  change x.1=0 ∧ Tendsto (fun a : Time => x.2 a) zeroFilter (𝓝 0) at hx
  refine ⟨?_,?_⟩
  · change star x.1=0
    rw [hx.1,star_zero]
  · change Tendsto (fun a : Time => star (x.2 a)) zeroFilter (𝓝 0)
    apply squeeze_zero_norm (a:=fun a => ‖x.2 a‖)
    · intro a
      rw [star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
    · simpa only [norm_zero] using hx.2.norm

theorem elementary_mul_diff_vanishing (f g h i : C₀(E,ℂ)) :
    elementarySection f g*elementarySection h i-elementarySection (f*h) (g*i) ∈
      vanishingSections := by
  refine ⟨?_,?_⟩
  · change c0Product f g*c0Product h i-c0Product (f*h) (g*i)=0
    rw [c0Product_mul,sub_self]
  · change Tendsto (fun a : Time => quantizeElementary f g a*quantizeElementary h i a-
      quantizeElementary (f*h) (g*i) a) zeroFilter (𝓝 0)
    exact (quantizeElementary_mul_tendsto f g h i).comp time_tendsto_zero

theorem star_elementary_diff_vanishing (f g : C₀(E,ℂ)) :
    star (elementarySection f g)-elementarySection (star f) (star g) ∈ vanishingSections := by
  refine ⟨?_,?_⟩
  · change star (c0Product f g)-c0Product (star f) (star g)=0
    rw [c0Product_star,sub_self]
  · change Tendsto (fun a : Time => star (quantizeElementary f g a)-
      quantizeElementary (star f) (star g) a) zeroFilter (𝓝 0)
    exact (quantizeElementary_star_tendsto f g).comp time_tendsto_zero

def coreModule : Submodule ℂ (Section E) := elementarySpan ⊔ vanishingSections

theorem span_le_core : (elementarySpan : Submodule ℂ (Section E)) ≤ coreModule := le_sup_left

theorem vanishing_le_core : (vanishingSections : Submodule ℂ (Section E)) ≤ coreModule := le_sup_right

theorem elementary_mem_core (f g : C₀(E,ℂ)) : elementarySection f g ∈ coreModule :=
  span_le_core (elementary_mem_span f g)

theorem elementary_mul_mem_core (f g h i : C₀(E,ℂ)) :
    elementarySection f g*elementarySection h i ∈ coreModule := by
  have hd := vanishing_le_core (elementary_mul_diff_vanishing f g h i)
  have he := (coreModule : Submodule ℂ (Section E)).add_mem hd (elementary_mem_core (f*h) (g*i))
  rwa [sub_add_cancel] at he

theorem star_elementary_mem_core (f g : C₀(E,ℂ)) :
    star (elementarySection f g) ∈ coreModule := by
  have hd := vanishing_le_core (star_elementary_diff_vanishing f g)
  have he := (coreModule : Submodule ℂ (Section E)).add_mem hd (elementary_mem_core (star f) (star g))
  rwa [sub_add_cancel] at he

theorem span_mul_span_mem_core {x y : Section E} (hx : x ∈ elementarySpan) (hy : y ∈ elementarySpan) :
    x*y ∈ coreModule := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨f,g⟩,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨h,i⟩,rfl⟩ := hy
      exact elementary_mul_mem_core f g h i
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem star_span_mem_core {x : Section E} (hx : x ∈ elementarySpan) :
    star x ∈ coreModule := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨f,g⟩,rfl⟩ := hx
    exact star_elementary_mem_core f g
  | zero =>
    have hz : star (0 : Section E)=0 := Prod.ext
      (star_zero (R:=C₀(E × E,ℂ))) (star_zero (R:=Time →ᵇ Operators E))
    rw [hz]
    exact (coreModule (E:=E)).zero_mem
  | add x y _ _ hx hy =>
    rw [star_add]
    exact (coreModule (E:=E)).add_mem hx hy
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ (star c) hx

theorem star_core_mem {x : Section E} (hx : x ∈ coreModule) : star x ∈ coreModule := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [star_add]
  exact (coreModule (E:=E)).add_mem (star_span_mem_core hu) (vanishing_le_core (star_vanishing v hv))

def coreAlgebra : NonUnitalStarSubalgebra ℂ (Section E) where
  carrier := (↑(coreModule (E:=E)) : Set (Section E))
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := fun c {x} hx => (coreModule (E:=E)).smul_mem c (x:=x) hx
  mul_mem' := by
    intro x y hx hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_mul,mul_add,mul_add]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (span_mul_span_mem_core hu hp) (vanishing_le_core (left_mul_vanishing u q hq)))
      (Submodule.add_mem _ (vanishing_le_core (vanishing_mul_right v p hv))
        (vanishing_le_core (vanishing_mul_right v q hv)))
  star_mem' := fun hx => star_core_mem hx

theorem compact_star {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {T : V →L[ℂ] V} (hT : IsCompactOperator T) : IsCompactOperator (star T : V →L[ℂ] V) := by
  apply Bost.Lafforgue.Dirac.isCompactOperator_of_norm_sq_le
    (Bost.Lafforgue.Dirac.isCompactOperator_mul_right hT (star T))
  intro x
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  have he : ⟪(T*star T) x,x⟫_ℂ = ⟪(star T) x,(star T) x⟫_ℂ := by
    rw [mul_apply_eq_comp,← adjoint_inner_right,← star_eq_adjoint]
  rw [← he]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

def compactAlgebra : NonUnitalStarSubalgebra ℂ (Section E) where
  carrier := {x | ∀ a : Time, IsCompactOperator (x.2 a)}
  zero_mem' := fun _ => isCompactOperator_zero
  add_mem' := fun hx hy a => (hx a).add (hy a)
  mul_mem' := fun hx _ a => (hx a).comp_clm _
  smul_mem' := fun c _ hx a => (hx a).smul c
  star_mem' := fun hx a => compact_star (hx a)

theorem compactAlgebra_closed : IsClosed (↑(compactAlgebra (E:=E)) : Set (Section E)) := by
  have he : (↑(compactAlgebra (E:=E)) : Set (Section E)) =
      ⋂ a : Time, {x : Section E | IsCompactOperator (x.2 a)} := by
    ext x
    change (∀ a : Time, IsCompactOperator (x.2 a)) ↔
      x ∈ ⋂ a : Time, {x : Section E | IsCompactOperator (x.2 a)}
    simp only [mem_iInter,mem_ofPred_eq]
  rw [he]
  have hc : IsClosed {T : Operators E | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator (σ₁₂:=RingHom.id ℂ) (M₁:=L2 E) (M₂:=L2 E)
  exact isClosed_iInter fun a => hc.preimage
    (show Continuous fun x : Section E => x.2 a from
      (BoundedContinuousFunction.lipschitz_eval_const a).continuous.comp continuous_snd)

def deformationCore : NonUnitalStarSubalgebra ℂ (Section E) := coreAlgebra ⊓ compactAlgebra

theorem mem_deformationCore_iff {x : Section E} :
    x ∈ deformationCore ↔ x ∈ coreModule ∧ ∀ a : Time, IsCompactOperator (x.2 a) :=
  NonUnitalStarAlgebra.mem_inf (S:=coreAlgebra (E:=E)) (T:=compactAlgebra (E:=E))

def deformationAlgebra : NonUnitalStarSubalgebra ℂ (Section E) :=
  (deformationCore : NonUnitalStarSubalgebra ℂ (Section E)).topologicalClosure

theorem elementary_in_core (f g : C₀(E,ℂ)) : elementarySection f g ∈ deformationCore := by
  exact mem_deformationCore_iff.mpr
    ⟨elementary_mem_core f g,fun a => quantizeElementary_compact f g a (time_ne_zero a)⟩

theorem elementary_in_deformation (f g : C₀(E,ℂ)) : elementarySection f g ∈ deformationAlgebra :=
  subset_closure (elementary_in_core f g)

theorem deformation_compact {x : Section E} (hx : x ∈ deformationAlgebra) (a : Time) :
    IsCompactOperator (x.2 a) := by
  let S : Set (Section E) := ↑(deformationCore (E:=E))
  let T : Set (Section E) := ↑(compactAlgebra (E:=E))
  have hST : S ⊆ T := fun _ hz => hz.2
  have hc : IsClosed T := compactAlgebra_closed (E:=E)
  have hx' : x∈closure S := hx
  have h := closure_minimal hST hc hx'
  change ∀ b : Time, IsCompactOperator (x.2 b) at h
  exact h a

end Bost.Amenable.HigsonKasparov.Deformation
