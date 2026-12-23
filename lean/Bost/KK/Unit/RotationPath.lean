module

public import Bost.KK.Unit.RotationCompact

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Unit.RotationData

open Analytic Statement Bost.KK.Group


universe w
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {B C : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {d e : ContinuousKasparovCycle.{_, _, _, _, w} β γ} (R : RotationData d e)

local notation "M" => d.E.hilbert
local notation "N" => e.E.hilbert
local notation "D" => SumSpace M N
local notation "H" => sumModule M N
local notation "F" => diagAdj M N (d.operator,e.operator)
local notation "Q" => diagOp M N d.operator.val e.operator.val

def weightLeft (t : I) : ℝ := Real.sqrt (1 - (t : ℝ))
def weightRight (t : I) : ℝ := Real.sqrt (t : ℝ)

theorem weightSquares (t : I) : weightLeft t ^ 2 + weightRight t ^ 2 = 1 := by
  rw [weightLeft,weightRight,Real.sq_sqrt (sub_nonneg.mpr t.property.2),Real.sq_sqrt t.property.1]
  ring

theorem continuous_weightLeft : Continuous weightLeft :=
  Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)

theorem continuous_weightRight : Continuous weightRight :=
  Real.continuous_sqrt.comp continuous_subtype_val

def rotationAt (t : I) : B →ₙₐ[𝕜] (D →L[𝕜] D) :=
  R.rotatedRepresentation (weightLeft t) (weightRight t) (weightSquares t)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem continuous_rotationAt (b : B) : Continuous fun t => R.rotationAt t b := by
  have hu : Continuous fun t => ((weightLeft t : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp continuous_weightLeft
  have hv : Continuous fun t => ((weightRight t : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp continuous_weightRight
  simp only [rotationAt,R.rotatedRepresentation_expansion]
  exact (((hu.mul hu).smul continuous_const).add ((hv.mul hv).smul continuous_const)).add
    ((hu.mul hv).smul continuous_const) |>.add ((hu.mul hv).smul continuous_const)

def pathRepresentation : B →ₙₐ[𝕜] C(I, D →L[𝕜] D) where
  toFun b := ⟨fun t => R.rotationAt t b, R.continuous_rotationAt b⟩
  map_zero' := ContinuousMap.ext fun t => map_zero (R.rotationAt t)
  map_add' b c := ContinuousMap.ext fun t => map_add (R.rotationAt t) b c
  map_mul' b c := ContinuousMap.ext fun t => map_mul (R.rotationAt t) b c
  map_smul' r b := ContinuousMap.ext fun t => map_smul (R.rotationAt t) r b

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_bound (t : I) (b : B) : ‖R.rotationAt t b‖ ≤ ‖b‖ :=
  R.rotatedRepresentation_bound _ _ (weightSquares t) b

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_zero (b : B) : R.rotationAt 0 b = diagOp M N (d.representation b) 0 := by
  unfold rotationAt
  rw [R.rotatedRepresentation_expansion]
  norm_num [weightLeft,weightRight,RCLike.ofReal_zero,RCLike.ofReal_one]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_one (b : B) : R.rotationAt 1 b = diagOp M N 0 (e.representation b) := by
  unfold rotationAt
  rw [R.rotatedRepresentation_expansion]
  norm_num [weightLeft,weightRight,RCLike.ofReal_zero,RCLike.ofReal_one]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_star (t : I) (b : B) : (H).IsAdjoint (R.rotationAt t b) (R.rotationAt t (star b)) :=
  R.rotatedRepresentation_star _ _ (weightSquares t) b

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_even (t : I) (b : B) :
    diagOp M N d.grading.val e.grading.val * R.rotationAt t b =
      R.rotationAt t b * diagOp M N d.grading.val e.grading.val :=
  R.rotatedRepresentation_even _ _ (weightSquares t) b

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_equivariant (t : I) (g : G) (b : B) :
    (sumEquivariant d.E e.E).translateMap g (R.rotationAt t b) = R.rotationAt t (β g b) :=
  R.rotatedRepresentation_equivariant _ _ (weightSquares t) g b

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_compact_commutator (hd : star d.operator = d.operator) (he : star e.operator = e.operator)
    (t : I) (b : B) : Q * R.rotationAt t b - R.rotationAt t b * Q ∈ (H).compactOperators :=
  R.rotatedRepresentation_compact_commutator hd he _ _ (weightSquares t) b

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_compact_square (hB : ∀ b : B, b ∈ closure
    (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * p.2) : Set B)) (t : I) (b : B) :
    (Q * Q - 1) * R.rotationAt t b ∈ (H).compactOperators := by
  have he : Q * Q - 1 =
      diagOp M N (d.operator.val * d.operator.val - 1) (e.operator.val * e.operator.val - 1) := by
    ext z
    exact SumSpace.ext rfl rfl
  rw [he]
  exact R.rotatedRepresentation_compact_mul hB _ _ d.compact_square e.compact_square _ _ (weightSquares t) b

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_compact_adjoint (hd : star d.operator = d.operator) (he : star e.operator = e.operator)
    (t : I) (b : B) :
    (Q - (show D →L[𝕜] D from (star F).val)) * R.rotationAt t b ∈ (H).compactOperators := by
  have hs : star F = F := by rw [← map_star]; exact congrArg (diagAdj M N) (Prod.ext hd he)
  rw [hs]
  change (Q - Q) * R.rotationAt t b ∈ (H).compactOperators
  rw [sub_self,zero_mul]
  exact (H).compactOperators.zero_mem

def diagDefect (g : G) : D →L[𝕜] D :=
  diagOp M N (d.E.translateMap g d.operator.val - d.operator.val)
    (e.E.translateMap g e.operator.val - e.operator.val)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem diagDefect_formula (g : G) :
    (show D →L[𝕜] D from (sumEquivariant d.E e.E).translateMap g Q) - Q = diagDefect (d := d) (e := e) g := by
  rw [sumEquivariant_translateMap_diagOp]
  ext z
  exact SumSpace.ext rfl rfl

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationAt_compact_equivariance (hB : ∀ b : B, b ∈ closure
    (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * p.2) : Set B)) (t : I) (g : G) (b : B) :
    diagDefect (d := d) (e := e) g * R.rotationAt t b ∈ (H).compactOperators :=
  R.rotatedRepresentation_compact_mul hB _ _ (d.compact_equivariance g) (e.compact_equivariance g)
    _ _ (weightSquares t) b

def rotationAtCLM (t : I) : B →L[𝕜] (D →L[𝕜] D) :=
  ({ toFun := R.rotationAt t
     map_add' := map_add _
     map_smul' := map_smul _ } : B →ₗ[𝕜] (D →L[𝕜] D)).mkContinuous 1 fun b => by
       rw [one_mul]
       exact R.rotationAt_bound t b

def rotationDefect (p : G × I) : B →L[𝕜] (D →L[𝕜] D) :=
  (ContinuousLinearMap.mul 𝕜 _ (diagDefect (d := d) (e := e) p.1)).comp (R.rotationAtCLM p.2)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationDefect_apply (p : G × I) (b : B) :
    R.rotationDefect p b = diagDefect (d := d) (e := e) p.1 * R.rotationAt p.2 b := rfl

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem norm_rotationDefect (p : G × I) :
    ‖R.rotationDefect p‖ ≤ ↑(2 * (‖d.operator.val‖₊ + ‖e.operator.val‖₊)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  rw [R.rotationDefect_apply]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (R.rotationAt_bound p.2 b) (norm_nonneg _) (by positivity))
  have hd := (norm_sub_le (d.E.translateMap p.1 d.operator.val) d.operator.val).trans
    (add_le_add (d.E.norm_translateMap_apply_le p.1 d.operator.val) le_rfl)
  have he := (norm_sub_le (e.E.translateMap p.1 e.operator.val) e.operator.val).trans
    (add_le_add (e.E.norm_translateMap_apply_le p.1 e.operator.val) le_rfl)
  exact (norm_diagOp_le M N _ _).trans ((add_le_add hd he).trans_eq (by push_cast; ring))

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationDefect_mul (p : G × I) (b c : B) :
    R.rotationDefect p (b*c) =
      diagOp M N ((d.E.translateMap p.1 d.operator.val - d.operator.val)*d.representation b)
        ((e.E.translateMap p.1 e.operator.val - e.operator.val)*e.representation b) * R.rotationAt p.2 c := by
  rw [R.rotationDefect_apply]
  change diagDefect (d := d) (e := e) p.1 *
      R.rotatedRepresentation _ _ (weightSquares p.2) (b*c) = _
  rw [← R.rotatedRepresentation_factor, ← mul_assoc]
  congr 1

private theorem continuous_family_of_dense {X Y W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (f : X → Y →L[𝕜] W) (K : NNReal) (hK : ∀ x, ‖f x‖ ≤ K)
    {S : Set Y} (hd : Dense S) (hc : ∀ y ∈ S, Continuous fun x => f x y) (y : Y) :
    Continuous fun x => f x y := by
  have h := continuous_prod_of_dense_continuous_lipschitzWith'
    (fun p : X × Y => f p.1 p.2) K hd
    (fun x => (ContinuousLinearMap.opNorm_le_iff_lipschitzWith).mp (hK x)) hc
  exact h.comp (continuous_id.prodMk continuous_const)

private theorem continuous_product_operator {X Y U V W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NonUnitalNormedRing W] [NormedSpace 𝕜 W]
    (L : U × V →L[𝕜] W) {f : X → U} {g : X → V} {k : Y → W}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun p : X × Y => L (f p.1,g p.1) * k p.2 :=
  ((L.continuous.comp (hf.prodMk hg)).comp continuous_fst).mul (hk.comp continuous_snd)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotationDefect_mul_continuous (b c : B) :
    Continuous fun p : G × I => R.rotationDefect p (b*c) := by
  let f (g : G) : (M).V →L[𝕜] (M).V := (d.E.translateMap g d.operator.val - d.operator.val)*d.representation b
  let h (g : G) : (N).V →L[𝕜] (N).V := (e.E.translateMap g e.operator.val - e.operator.val)*e.representation b
  let k (t : I) : D →L[𝕜] D := R.rotationAt t c
  have hf : Continuous f := d.continuous_equivariance_defect b
  have hh : Continuous h := e.continuous_equivariance_defect b
  have hk : Continuous k := R.continuous_rotationAt c
  have hp := continuous_product_operator (diagOpCLM M N) hf hh hk
  exact hp.congr fun p => (R.rotationDefect_mul p b c).symm

private theorem continuous_on_span {X Y W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (f : X → Y →L[𝕜] W) {S : Set Y} (hf : ∀ y ∈ S, Continuous fun x => f x y)
    (y : Y) (hy : y ∈ Submodule.span 𝕜 S) : Continuous fun x => f x y := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact hf y hy
  | zero => simpa only [map_zero] using (continuous_const : Continuous (fun _ : X => (0 : W)))
  | add x y _ _ hx hy => exact (hx.add hy).congr fun z => (map_add (f z) x y).symm
  | smul r x _ hx => exact (hx.const_smul r).congr fun z => (map_smul (f z) r x).symm

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem continuous_rotationDefect (hB : ∀ b : B, b ∈ closure
    (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * p.2) : Set B)) (b : B) :
    Continuous fun p : G × I => R.rotationDefect p b := by
  let S := Set.range (fun p : B × B => p.1 * p.2)
  have hS (b : B) (hb : b ∈ S) : Continuous fun p : G × I => R.rotationDefect p b := by
    obtain ⟨⟨a,c⟩,rfl⟩ := hb
    exact R.rotationDefect_mul_continuous a c
  exact continuous_family_of_dense R.rotationDefect (2 * (‖d.operator.val‖₊ + ‖e.operator.val‖₊))
    R.norm_rotationDefect (S := (Submodule.span 𝕜 S : Set B)) hB
      (continuous_on_span R.rotationDefect hS) b


end Bost.KK.Unit.RotationData
