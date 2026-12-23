module

public import Bost.Criterion.Universal.MoritaTensor
public import Bost.Criterion.Universal.Fixed
public import Bost.KK.Zero

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal.CornerData

open KK Analytic Statement KK.Factorization KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (D : CornerData X)

local instance : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

local notation "Coeff" => X.alg.carrier
local notation "E" => D.E
local notation "M" => D.E.hilbert
local notation "K" => compact (D.E)
local notation "L" => compactObj (D.E)

set_option backward.isDefEq.respectTransparency false

def cornerProjectionCLM : (M).V →L[𝕜] (M).V := (D.create).comp (D.annihilate)

theorem cornerProjection_apply (x : (M).V) : cornerProjectionCLM D x = D.create (D.annihilate x) := rfl

theorem cornerProjection_adjoint : (M).IsAdjoint (cornerProjectionCLM D) (cornerProjectionCLM D) := by
  intro x y
  rw [cornerProjection_apply,cornerProjection_apply,D.adjoint,← (M).inner_star,D.adjoint,star_mul,star_star]

def cornerProjection : (M).adjointable :=
  ⟨cornerProjectionCLM D,cornerProjectionCLM D,cornerProjection_adjoint D⟩

theorem cornerProjection_star : star (cornerProjection D) = cornerProjection D :=
  Subtype.ext (((M).isAdjoint_star _).unique (cornerProjection_adjoint D))

theorem cornerProjection_square : cornerProjection D * cornerProjection D = cornerProjection D := by
  apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
  change cornerProjectionCLM D (cornerProjectionCLM D x) = _
  rw [cornerProjection_apply,cornerProjection_apply,D.annihilate_create]
  rfl

theorem cornerProjection_equivariant (g : G) : (E).translate g (cornerProjection D) = cornerProjection D := by
  apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
  change (E).act g (cornerProjectionCLM D ((E).act g⁻¹ x)) = cornerProjectionCLM D x
  rw [cornerProjection_apply,cornerProjection_apply,D.create_equivariant,← D.annihilate_equivariant,(E).act_inv]

def complementProjection : (M).adjointable := 1-cornerProjection D

theorem complementProjection_square : complementProjection D * complementProjection D = complementProjection D := by
  simp only [complementProjection,mul_sub,sub_mul,mul_one,one_mul,cornerProjection_square]; abel

theorem complementProjection_equivariant (g : G) : (E).translate g (complementProjection D) = complementProjection D := by
  apply Subtype.ext
  change (E).translateMap g (1-(cornerProjection D).val) = 1-(cornerProjection D).val
  rw [map_sub,show (E).translateMap g 1 = 1 from ContinuousLinearMap.ext fun x => (E).act_inv g x,
    show (E).translateMap g (cornerProjection D).val = _ from congrArg Subtype.val (cornerProjection_equivariant D g)]

abbrev complementModule : EquivariantHilbertModule X.alg.action :=
  (E).fixedEquivariant (complementProjection D) (complementProjection_equivariant D)

def complementMap : (M).V →L[𝕜] (complementModule D).hilbert.V :=
  (M).projectToRange (complementProjection D) (complementProjection_square D)

theorem complement_annihilate (x : (complementModule D).hilbert.V) : D.annihilate x.val = 0 := by
  have h := ((M).mem_fixedSubmodule (complementProjection D) x.val).mp x.property
  change x.val - D.create (D.annihilate x.val) = x.val at h
  have h0 := congrArg (D.annihilate) h
  rw [map_sub,D.annihilate_create,sub_self] at h0
  exact h0.symm

def complementCycle : X.Cycle X :=
  compactRepContinuous (complementModule D)
    ((M).fixedModule_countablyGenerated (complementProjection D) (complementProjection_square D)
      (D.countablyGenerated)) 0 (fun _ => by simp) (fun _ _ => by
        apply Subtype.ext; exact map_zero ((complementModule D).translateMap _))
    (fun _ => Submodule.zero_mem _)

local notation "N" => (EquivariantHilbertModule.hilbert (complementModule D))
local notation "S" => (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier))
local notation "W" => (sumModule (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)) (EquivariantHilbertModule.hilbert (complementModule D)))

def decompositionMap : (W).V →L[𝕜] (M).V :=
  ((D.create.comp (ContinuousLinearMap.fst 𝕜 Coeff (N).V)) +
    (((M).fixedSubmodule (complementProjection D)).subtypeL.comp (ContinuousLinearMap.snd 𝕜 Coeff (N).V))).comp
      (sumToProd (S) (N))

theorem decompositionMap_apply (x : (W).V) : decompositionMap D x = D.create x.1 + x.2.val := rfl

def decompositionInv : (M).V →L[𝕜] (W).V :=
  (prodToSum (S) (N)).comp (D.annihilate.prod (complementMap D))

theorem decomposition_left : Function.LeftInverse (decompositionInv D) (decompositionMap D) := by
  intro x
  apply SumSpace.ext
  · change D.annihilate (D.create x.1 + x.2.val) = x.1
    rw [map_add,D.annihilate_create,complement_annihilate,add_zero]
  · apply Subtype.ext
    change D.create x.1 + x.2.val - D.create (D.annihilate (D.create x.1 + x.2.val)) = x.2.val
    rw [map_add,D.annihilate_create,complement_annihilate,add_zero]; abel

theorem decomposition_right : Function.RightInverse (decompositionInv D) (decompositionMap D) := by
  intro x
  change D.create (D.annihilate x) + (x - D.create (D.annihilate x)) = x
  abel

def decompositionEquiv : (W).V ≃L[𝕜] (M).V :=
  ContinuousLinearEquiv.equivOfInverse (decompositionMap D) (decompositionInv D)
    (decomposition_left D) (decomposition_right D)

theorem decomposition_inner (x y : (W).V) :
    (M).inner (decompositionMap D x) (decompositionMap D y) = (W).inner x y := by
  rw [decompositionMap_apply,decompositionMap_apply,(M).inner_add_left,(M).inner_add,(M).inner_add,
    D.create_inner,D.adjoint,complement_annihilate,mul_zero,add_zero]
  have h : (M).inner x.2.val (D.create y.1) = 0 := by
    rw [← (M).inner_star,D.adjoint,complement_annihilate,mul_zero,star_zero]
  rw [h,zero_add]
  rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

local instance : Fact (IsCStar 𝕜 K) := ⟨compact_isCStar E⟩
local instance : SeparableSpace K := compactSeparable E

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem product_of_zero_operators {Y Z T : Obj.{u} 𝕜 G}
    (x : Y.Cycle Z) (y : Z.Cycle T) (z : Y.Cycle T)
    (hx : x.operator=0) (hy : y.operator=0) (hz : z.operator=0)
    (T₀ : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V))
    (hinner : ∀ e e' v v', z.E.hilbert.inner (T₀ e v) (T₀ e' v') =
      y.E.hilbert.inner v (y.representation (x.E.hilbert.inner e e') v'))
    (hdense : Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V => T₀ p.1 p.2) :
      Set z.E.hilbert.V))
    (hrep : ∀ a e v, z.representation a (T₀ e v)=T₀ (x.representation a e) v)
    (hgrade : ∀ e v, z.grading.val (T₀ e v)=T₀ (x.grading.val e) (y.grading.val v))
    (hact : ∀ g e v, z.E.act g (T₀ e v)=T₀ (x.E.act g e) (y.E.act g v)) :
    KasparovCycle.IsKasparovProduct x.toKasparovCycle y.toKasparovCycle z.toKasparovCycle := by
  refine ⟨?_,?_,?_,T₀,hinner,hdense,hrep,hgrade,hact,?_,0,?_,?_⟩
  · change star x.operator=x.operator
    rw [hx,star_zero]
  · change star y.operator=y.operator
    rw [hy,star_zero]
  · change star z.operator=z.operator
    rw [hz,star_zero]
  · intro e
    change (T₀ e).comp y.operator.val - z.operator.val.comp (T₀ (x.grading.val e)) ∈
      y.E.hilbert.mixedCompactOperators z.E.hilbert
    rw [hy,hz]
    simp
  · intro e v
    change (0 : z.E.hilbert.V →L[𝕜] z.E.hilbert.V) (T₀ e v)=T₀ (x.operator.val e) v
    rw [hx]
    simp
  · intro a
    change ∃ k ∈ z.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator
      («M»:=z.E.hilbert) (z.representation a *
        ((0 : z.E.hilbert.V →L[𝕜] z.E.hilbert.V)*z.operator.val+z.operator.val*0) *
        z.representation (star a)+k)
    refine ⟨0, Submodule.zero_mem _, fun v => ⟨0,?_⟩⟩
    simp

theorem morita_right_inverse : cls (moritaCycle D) ≫ ofHom (D.corner) = 𝟙 (L) := by
  let i : EquivHom X (L) := D.corner
  let d := selfCycle i
  let z := selfCycle (EquivHom.id (L))
  have hp : KasparovCycle.IsKasparovProduct (moritaCycle D).toKasparovCycle d.toKasparovCycle z.toKasparovCycle := by
    refine product_of_zero_operators (moritaCycle D) d z rfl rfl rfl (moritaTensor D) ?_ (moritaTensor_dense D) ?_ ?_ ?_
    · intro e e' k k'
      change (M).V at e e'
      change K at k k'
      apply Subtype.ext
      change star (moritaTensor D e k).val * (moritaTensor D e' k').val =
        star k.val * ((i.toHom ((M).inner e e')).val * k'.val)
      calc
        _ = star (vectorAdjointable D e * k.val) * (vectorAdjointable D e' * k'.val) :=
          congrArg₂ (fun a b : (M).adjointable => star a * b)
            (moritaTensor_val D e k) (moritaTensor_val D e' k')
        _ = star k.val * ((star (vectorAdjointable D e)*vectorAdjointable D e')*k'.val) := by
          rw [star_mul]
          simp only [mul_assoc]
        _ = _ := by rw [vector_mul]; rfl
    · intro a e k
      change K at a k
      change (M).V at e
      apply Subtype.ext
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro t
      change a.val.val (vectorOp D e (k.val.val t)) = vectorOp D (a.val.val e) (k.val.val t)
      rw [vectorOp_apply,vectorOp_apply,((M).isAdjoint_star a.val).rightLinear]
    · intro e k
      rfl
    · intro g e k
      change (M).V at e
      change K at k
      apply Subtype.ext
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro t
      change (E).translateMap g (vectorOp D e * k.val.val) t =
        vectorOp D ((E).act g e) ((E).translateMap g k.val.val t)
      rw [(E).translateMap_apply,mul_apply_eq_comp,vectorOp_apply,(E).act_right,
        vectorOp_apply,← D.annihilate_equivariant]
      rfl
  calc
    cls (moritaCycle D) ≫ ofHom D.corner = cls (moritaCycle D) ≫ cls d :=
      congrArg (fun q : X ⟶ L => cls (moritaCycle D) ≫ q) (ofHom_eq_cls_selfCycle i)
    _ = cls z := comp_eq_of_isKasparovProduct _ d z hp
    _ = 𝟙 L := (ofHom_eq_cls_selfCycle (EquivHom.id L)).symm.trans (ofHom_id L)

theorem morita_left_inverse : ofHom D.corner ≫ cls (moritaCycle D) = 𝟙 X := by
  let d := moritaCycle D
  have hd : star d.operator=d.operator := star_zero _
  obtain ⟨z,hz,he⟩ := exists_isKasparovProduct_homCycle (compact_isCStar E) X.admissible.2.1
    X.admissible.2.1 D.corner.toHom D.corner.norm_le D.corner.equivariant d hd
  have hc : ofHom D.corner = cls (homCycle (compact_isCStar E) D.corner.toHom D.corner.norm_le D.corner.equivariant) :=
    ofHom_eq_of_isHomomorphismCycle D.corner _ (isHomomorphismCycle_homCycle _ _ _ _)
  rw [hc, comp_eq_of_isKasparovProduct _ _ _ hz]
  change cls z = _
  rw [show cls z = cls (d.homPullback D.corner.toHom D.corner.norm_le D.corner.equivariant) from he]
  let c := selfCycle (EquivHom.id X)
  have hu : CycleEquiv (sumCycleC c (complementCycle D)).toKasparovCycle
      (d.homPullback D.corner.toHom D.corner.norm_le D.corner.equivariant).toKasparovCycle := by
    refine ⟨decompositionEquiv D,?_,decomposition_inner D,?_,?_,?_,?_⟩
    · intro x b
      change (W).V at x
      change D.create (x.1*b) + (M).right b x.2.val = (M).right b (D.create x.1+x.2.val)
      rw [← D.create_right,map_add]
    · intro g x
      change (W).V at x
      change D.create (X.alg.action g x.1) + (E).act g x.2.val = (E).act g (D.create x.1+x.2.val)
      rw [map_add,D.create_equivariant]
    · intro x
      rfl
    · intro a x
      change (W).V at x
      change D.create (a*x.1) + (0 : (M).V) = cornerOp D a (D.create x.1+x.2.val)
      rw [cornerOp_apply,map_add,D.annihilate_create,complement_annihilate,add_zero,add_zero]
    · intro x
      change decompositionMap D 0 = 0
      exact map_zero _
  have hzero : (complementCycle D).toKasparovCycle.Degenerate := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a
      change _ * (0 : (N).V →L[𝕜] (N).V) = 0 * _
      rw [mul_zero,zero_mul]
    · intro a
      change _ * (0 : (N).V →L[𝕜] (N).V) = 0
      exact mul_zero _
    · intro a
      change _ * (0 : (N).V →L[𝕜] (N).V) = 0
      exact mul_zero _
    · intro g a
      change _ * (0 : (N).V →L[𝕜] (N).V) = 0
      exact mul_zero _
  have hz0 : cls (complementCycle D) = 0 :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨degenerateHomotopy _ hzero⟩)
  have hcl : cls (sumCycleC c (complementCycle D)) = cls (d.homPullback D.corner.toHom D.corner.norm_le D.corner.equivariant) := hu.mk_eq
  rw [← hcl,← cls_add_cls,hz0,add_zero,← ofHom_eq_cls_selfCycle,ofHom_id]

theorem corner_isIso : IsIso (ofHom D.corner) :=
  ⟨cls (moritaCycle D),morita_left_inverse D,morita_right_inverse D⟩

end Bost.Criterion.Universal.CornerData
