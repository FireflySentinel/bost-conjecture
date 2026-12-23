module

public import Bost.Amenable.HigsonKasparovDiracEntries
public import Bost.Amenable.HigsonKasparovProperCompact
public import Bost.Amenable.HigsonKasparovMixedCompact
public import Bost.Analytic.HilbertModuleCompact

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (H1 : HilbertModule.{0, u, u} ℂ D.alg.carrier)
  (e : H1.V ≃ₗᵢ[ℂ] essential F hD)
  (d : Frame P)

local notation "A" => P.obj.alg.carrier

local instance mixedOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance mixedStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] in
theorem modelInclusion_symm (z : essential F hD) :
    modelInclusion F hD H1 e (e.symm z) = (z : (stinespring F hD).V) :=
  congrArg (essential F hD).subtypeL (e.apply_symm_apply z)

omit [IsTopologicalGroup G] in
theorem modelInclusion_injective : Function.Injective (modelInclusion F hD H1 e) :=
  fun _ _ h => e.injective (Subtype.ext h)

omit [IsTopologicalGroup G] in
theorem norm_modelInclusion (y : H1.V) : ‖modelInclusion F hD H1 e y‖ = ‖y‖ :=
  e.norm_map y

def cutColumn (N : ℕ) : ((stinespring F hD).V →L[ℂ] (stinespring F hD).V) →L[ℂ]
    (H.module.hilbert.V →L[ℂ] essential F hD) :=
  LinearMap.mkContinuous
    { toFun := fun K : (stinespring F hD).V →L[ℂ] (stinespring F hD).V =>
        ((rep F hD (d.unit N)).val.comp (K.comp (baseIsometry F hD))).codRestrict
          (essential F hD) fun x => rep_mem F hD _ _
      map_add' := fun K L => ContinuousLinearMap.ext fun x => Subtype.ext (by
        change (rep F hD (d.unit N)).val (K (baseIsometry F hD x) + L (baseIsometry F hD x)) =
          (rep F hD (d.unit N)).val (K (baseIsometry F hD x)) +
            (rep F hD (d.unit N)).val (L (baseIsometry F hD x))
        exact map_add _ _ _)
      map_smul' := fun c K => ContinuousLinearMap.ext fun x => Subtype.ext (by
        change (rep F hD (d.unit N)).val (c • K (baseIsometry F hD x)) =
          c • (rep F hD (d.unit N)).val (K (baseIsometry F hD x))
        exact map_smul _ _ _) }
    ‖rep F hD (d.unit N)‖ fun K => by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
      change ‖(rep F hD (d.unit N)).val (K (baseIsometry F hD x))‖ ≤ _
      rw [mul_assoc]
      refine ((rep F hD (d.unit N)).val.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (K.le_opNorm _).trans_eq (congrArg (‖K‖ * ·) (norm_state_inclusion F hD x))

omit [IsTopologicalGroup G] in
theorem cutColumn_value (N : ℕ) (K : (stinespring F hD).V →L[ℂ] (stinespring F hD).V)
    (x : H.module.hilbert.V) :
    (cutColumn (H := H) F hD d N K x : (stinespring F hD).V) =
      (rep F hD (d.unit N)).val (K (baseIsometry F hD x)) := rfl

def cutShrunk (N : ℕ) : ((stinespring F hD).V →L[ℂ] (stinespring F hD).V) →L[ℂ]
    (H.module.hilbert.V →L[ℂ] H1.V) :=
  (ContinuousLinearMap.compL ℂ H.module.hilbert.V (essential F hD) H1.V
    e.symm.toLinearIsometry.toContinuousLinearMap).comp (cutColumn F hD d N)

omit [IsTopologicalGroup G] in
theorem cutShrunk_value (N : ℕ) (K : (stinespring F hD).V →L[ℂ] (stinespring F hD).V)
    (x : H.module.hilbert.V) :
    modelInclusion F hD H1 e (cutShrunk (H := H) F hD H1 e d N K x) =
      (rep F hD (d.unit N)).val (K (baseIsometry F hD x)) :=
  (modelInclusion_symm F hD H1 e (cutColumn F hD d N K x)).trans (cutColumn_value F hD d N K x)

variable (her : ∀ (b : D.alg.carrier) (x : H1.V),
  modelInclusion F hD H1 e (H1.right b x) =
    (stinespring F hD).right b (modelInclusion F hD H1 e x))

include her in
omit [IsTopologicalGroup G] in
theorem cutShrunk_rankOne (N : ℕ) (p q : (stinespring F hD).V) :
    cutShrunk (H := H) F hD H1 e d N ((stinespring F hD).rankOne p q) =
      H.module.hilbert.mixedRankOne H1
        (e.symm ⟨(rep F hD (d.unit N)).val p, rep_mem F hD _ _⟩)
        (baseProjection F hD q) := by
  refine ContinuousLinearMap.ext fun x => modelInclusion_injective F hD H1 e ?_
  have h1 : modelInclusion F hD H1 e (H.module.hilbert.mixedRankOne H1
        (e.symm ⟨(rep F hD (d.unit N)).val p, rep_mem F hD _ _⟩) (baseProjection F hD q) x) =
      (stinespring F hD).right (H.module.hilbert.inner (baseProjection F hD q) x)
        ((rep F hD (d.unit N)).val p) := by
    refine (her _ _).trans (congrArg _ ?_)
    exact modelInclusion_symm F hD H1 e _
  have h2 : modelInclusion F hD H1 e
        (cutShrunk (H := H) F hD H1 e d N ((stinespring F hD).rankOne p q) x) =
      (rep F hD (d.unit N)).val ((stinespring F hD).right
        ((stinespring F hD).inner q (baseIsometry F hD x)) p) :=
    cutShrunk_value F hD H1 e d N _ x
  rw [h1, h2, adjointable_right, base_adjoint']

include her in
omit [IsTopologicalGroup G] in
theorem cutShrunk_compact (N : ℕ) (K : (stinespring F hD).V →L[ℂ] (stinespring F hD).V)
    (hK : K ∈ (stinespring F hD).compactOperators) :
    cutShrunk (H := H) F hD H1 e d N K ∈ H.module.hilbert.mixedCompactOperators H1 := by
  have hs : Submodule.span ℂ (range fun p : (stinespring F hD).V × (stinespring F hD).V =>
        (stinespring F hD).rankOne p.1 p.2) ≤
      (H.module.hilbert.mixedCompactOperators H1).comap
        (cutShrunk (H := H) F hD H1 e d N).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    change cutShrunk F hD H1 e d N ((stinespring F hD).rankOne p q) ∈
      H.module.hilbert.mixedCompactOperators H1
    rw [cutShrunk_rankOne F hD H1 e d her]
    exact H.module.hilbert.mixedRankOne_mem_compact H1 _ _
  exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage
    (cutShrunk (H := H) F hD H1 e d N).continuous) hK

include her in
omit [IsTopologicalGroup G] in
theorem mem_mixed_of_approximable (Y : (stinespring F hD).adjointable)
    (hY : Approximable F hD d Y) (T : H.module.hilbert.V →L[ℂ] H1.V)
    (hT : ∀ x, modelInclusion F hD H1 e (T x) = Y.val (baseIsometry F hD x)) :
    T ∈ H.module.hilbert.mixedCompactOperators H1 := by
  have hYc : Y.val ∈ (stinespring F hD).compactOperators :=
    ((stinespring F hD).mem_compactIdeal _).mp hY.compact
  have hlim : Tendsto (fun N => cutShrunk (H := H) F hD H1 e d N Y.val) atTop (𝓝 T) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h := tendsto_iff_norm_sub_tendsto_zero.mp hY.tendsto
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h1 : modelInclusion F hD H1 e (cutShrunk (H := H) F hD H1 e d N Y.val x - T x) =
        (rep F hD (d.unit N) * Y - Y).val (baseIsometry F hD x) := by
      rw [map_sub, cutShrunk_value, hT]
      rfl
    rw [_root_.sub_apply, ← norm_modelInclusion F hD H1 e, h1]
    refine ((rep F hD (d.unit N) * Y - Y).val.le_opNorm _).trans_eq ?_
    exact congrArg (‖rep F hD (d.unit N) * Y - Y‖ * ·) (norm_state_inclusion F hD x)
  exact (show IsClosed (H.module.hilbert.mixedCompactOperators H1 :
      Set (H.module.hilbert.V →L[ℂ] H1.V)) from
    Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
      (Eventually.of_forall fun N => cutShrunk_compact F hD H1 e d her N Y.val hYc)

def cutSquare (N : ℕ) : ((stinespring F hD).V →L[ℂ] (stinespring F hD).V) →L[ℂ]
    (H1.V →L[ℂ] essential F hD) :=
  LinearMap.mkContinuous
    { toFun := fun K : (stinespring F hD).V →L[ℂ] (stinespring F hD).V =>
        ((rep F hD (d.unit N)).val.comp (K.comp
          ((rep F hD (d.unit N)).val.comp (modelInclusion F hD H1 e)))).codRestrict
          (essential F hD) fun x => rep_mem F hD _ _
      map_add' := fun K L => ContinuousLinearMap.ext fun x => Subtype.ext (by
        change (rep F hD (d.unit N)).val
              (K ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x)) +
                L ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x))) =
          (rep F hD (d.unit N)).val
              (K ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x))) +
            (rep F hD (d.unit N)).val
              (L ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x)))
        exact map_add _ _ _)
      map_smul' := fun c K => ContinuousLinearMap.ext fun x => Subtype.ext (by
        change (rep F hD (d.unit N)).val
              (c • K ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x))) =
          c • (rep F hD (d.unit N)).val
            (K ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x)))
        exact map_smul _ _ _) }
    (‖rep F hD (d.unit N)‖ * ‖rep F hD (d.unit N)‖) fun K => by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) fun x => ?_
      change ‖(rep F hD (d.unit N)).val
        (K ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x)))‖ ≤ _
      refine ((rep F hD (d.unit N)).val.le_opNorm _).trans ?_
      have h1 := (K.le_opNorm ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x))).trans
        (mul_le_mul_of_nonneg_left ((rep F hD (d.unit N)).val.le_opNorm
          (modelInclusion F hD H1 e x)) (norm_nonneg K))
      rw [norm_modelInclusion] at h1
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by
        change ‖rep F hD (d.unit N)‖ * (‖K‖ * (‖rep F hD (d.unit N)‖ * ‖x‖)) =
          ‖rep F hD (d.unit N)‖ * ‖rep F hD (d.unit N)‖ * ‖K‖ * ‖x‖
        ring)

def cutSquareShrunk (N : ℕ) : ((stinespring F hD).V →L[ℂ] (stinespring F hD).V) →L[ℂ]
    (H1.V →L[ℂ] H1.V) :=
  (ContinuousLinearMap.compL ℂ H1.V (essential F hD) H1.V
    e.symm.toLinearIsometry.toContinuousLinearMap).comp (cutSquare F hD H1 e d N)

omit [IsTopologicalGroup G] in
theorem cutSquareShrunk_value (N : ℕ) (K : (stinespring F hD).V →L[ℂ] (stinespring F hD).V)
    (x : H1.V) : modelInclusion F hD H1 e (cutSquareShrunk F hD H1 e d N K x) =
      (rep F hD (d.unit N)).val (K ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x))) :=
  (modelInclusion_symm F hD H1 e (cutSquare F hD H1 e d N K x)).trans rfl

variable (hei : ∀ x y : H1.V, H1.inner x y =
  (stinespring F hD).inner (modelInclusion F hD H1 e x) (modelInclusion F hD H1 e y))

include her hei in
omit [IsTopologicalGroup G] in
theorem cutSquareShrunk_compact (N : ℕ)
    (K : (stinespring F hD).V →L[ℂ] (stinespring F hD).V)
    (hK : K ∈ (stinespring F hD).compactOperators) :
    cutSquareShrunk F hD H1 e d N K ∈ H1.compactOperators := by
  have hrank (p q : (stinespring F hD).V) :
      cutSquareShrunk F hD H1 e d N ((stinespring F hD).rankOne p q) =
        H1.rankOne (e.symm ⟨(rep F hD (d.unit N)).val p, rep_mem F hD _ _⟩)
          (e.symm ⟨(rep F hD (d.unit N)).val q, rep_mem F hD _ _⟩) := by
    refine ContinuousLinearMap.ext fun x => modelInclusion_injective F hD H1 e ?_
    have h0 : H1.inner (e.symm ⟨(rep F hD (d.unit N)).val q, rep_mem F hD _ _⟩) x =
        (stinespring F hD).inner ((rep F hD (d.unit N)).val q) (modelInclusion F hD H1 e x) :=
      (hei _ _).trans (congrArg
        (fun z => (stinespring F hD).inner z (modelInclusion F hD H1 e x))
        (modelInclusion_symm F hD H1 e _))
    have h1 : modelInclusion F hD H1 e (H1.rankOne
          (e.symm ⟨(rep F hD (d.unit N)).val p, rep_mem F hD _ _⟩)
          (e.symm ⟨(rep F hD (d.unit N)).val q, rep_mem F hD _ _⟩) x) =
        (stinespring F hD).right ((stinespring F hD).inner
          ((rep F hD (d.unit N)).val q) (modelInclusion F hD H1 e x))
          ((rep F hD (d.unit N)).val p) := by
      rw [H1.rankOne_apply, her, h0]
      exact congrArg _ (modelInclusion_symm F hD H1 e _)
    rw [h1, cutSquareShrunk_value]
    have h2 : (stinespring F hD).inner ((rep F hD (d.unit N)).val q)
          (modelInclusion F hD H1 e x) =
        (stinespring F hD).inner q
          ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x)) := by
      rw [rep_star_inner, d.unit_star]
    change (rep F hD (d.unit N)).val ((stinespring F hD).right
        ((stinespring F hD).inner q
          ((rep F hD (d.unit N)).val (modelInclusion F hD H1 e x))) p) = _
    rw [adjointable_right, h2]
  have hs : Submodule.span ℂ (range fun p : (stinespring F hD).V × (stinespring F hD).V =>
        (stinespring F hD).rankOne p.1 p.2) ≤
      H1.compactOperators.comap (cutSquareShrunk F hD H1 e d N).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    change cutSquareShrunk F hD H1 e d N ((stinespring F hD).rankOne p q) ∈
      H1.compactOperators
    rw [hrank]
    exact H1.rankOne_mem_compact _ _
  exact closure_minimal hs (H1.isClosed_compactOperators.preimage
    (cutSquareShrunk F hD H1 e d N).continuous) hK

include her hei in
omit [IsTopologicalGroup G] in
theorem compact_of_approximable (Y Y' : (stinespring F hD).adjointable)
    (hY : Approximable F hD d Y) (hY' : Approximable F hD d Y') (R R' : H1.V →L[ℂ] H1.V)
    (hadj : ∀ x y, H1.inner (R x) y = H1.inner x (R' y))
    (hR : ∀ x, modelInclusion F hD H1 e (R x) = Y.val (modelInclusion F hD H1 e x))
    (hR' : ∀ x, modelInclusion F hD H1 e (R' x) = Y'.val (modelInclusion F hD H1 e x)) :
    R ∈ H1.compactOperators := by
  let E (N : ℕ) : H1.V →L[ℂ] H1.V := e.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((rep F hD (d.unit N)).val.comp (modelInclusion F hD H1 e)).codRestrict
      (essential F hD) fun x => rep_mem F hD _ _)
  have hE (N : ℕ) (x : H1.V) : modelInclusion F hD H1 e (E N x) =
      (rep F hD (d.unit N)).val (modelInclusion F hD H1 e x) :=
    (modelInclusion_symm F hD H1 e _).trans rfl
  have hEadj (N : ℕ) (x y : H1.V) : H1.inner (E N x) y = H1.inner x (E N y) := by
    rw [hei, hei, hE, hE, rep_star_inner, d.unit_star]
  have hYc : Y.val ∈ (stinespring F hD).compactOperators :=
    ((stinespring F hD).mem_compactIdeal _).mp hY.compact
  have hunit (N : ℕ) (S : H1.V →L[ℂ] H1.V) (Z : (stinespring F hD).adjointable)
      (hS : ∀ x, modelInclusion F hD H1 e (S x) = Z.val (modelInclusion F hD H1 e x)) :
      ‖(E N).comp S - S‖ ≤ ‖rep F hD (d.unit N) * Z - Z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h1 : modelInclusion F hD H1 e (((E N).comp S - S) x) =
        (rep F hD (d.unit N) * Z - Z).val (modelInclusion F hD H1 e x) := by
      rw [_root_.sub_apply, map_sub]
      change modelInclusion F hD H1 e (E N (S x)) - modelInclusion F hD H1 e (S x) = _
      rw [hE, hS]
      rfl
    rw [← norm_modelInclusion F hD H1 e, h1]
    exact ((rep F hD (d.unit N) * Z - Z).val.le_opNorm _).trans_eq
      (congrArg (‖rep F hD (d.unit N) * Z - Z‖ * ·) (norm_modelInclusion F hD H1 e x))
  have hright (N : ℕ) : ‖R.comp (E N) - R‖ ≤ ‖rep F hD (d.unit N) * Y' - Y'‖ := by
    refine le_trans ?_ (hunit N R' Y' hR')
    refine Join.norm_adjoint_le H1 H1 ((E N).comp R' - R') (R.comp (E N) - R) fun x y => ?_
    change H1.inner (E N (R' x) - R' x) y = H1.inner x (R (E N y) - R y)
    have hflip (u v : H1.V) : H1.inner (R' u) v = H1.inner u (R v) := by
      rw [← H1.inner_star, ← hadj, H1.inner_star]
    have h1 : H1.inner (E N (R' x) - R' x) y =
        H1.inner (E N (R' x)) y - H1.inner (R' x) y := by
      rw [← H1.inner_star, H1.inner_sub_right, star_sub, H1.inner_star, H1.inner_star]
    rw [h1, H1.inner_sub_right, hEadj, hflip, hflip]
  have hlim : Tendsto (fun N => cutSquareShrunk F hD H1 e d N Y.val) atTop (𝓝 R) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp hY'.tendsto).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hY.tendsto)
    rw [add_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h
    have h1 : cutSquareShrunk F hD H1 e d N Y.val =
        (E N).comp (R.comp (E N)) := by
      refine ContinuousLinearMap.ext fun x => modelInclusion_injective F hD H1 e ?_
      change modelInclusion F hD H1 e (cutSquareShrunk F hD H1 e d N Y.val x) =
        modelInclusion F hD H1 e (E N (R (E N x)))
      rw [cutSquareShrunk_value, hE, hR, hE]
    have h2 : (E N).comp (R.comp (E N)) - R =
        (E N).comp (R.comp (E N) - R) + ((E N).comp R - R) := by
      rw [ContinuousLinearMap.comp_sub, sub_add_sub_cancel]
    rw [h1, h2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hunit N R Y hR))
    have h3 : ‖E N‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul, ← norm_modelInclusion F hD H1 e, hE, ← norm_modelInclusion F hD H1 e x]
      refine ((rep F hD (d.unit N)).val.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((norm_rep_le F hD _).trans (d.norm_unit_le N)))
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) h3)).trans (hright N)
  exact H1.isClosed_compactOperators.mem_of_tendsto hlim
    (Eventually.of_forall fun N => cutSquareShrunk_compact F hD H1 e d her hei N Y.val hYc)

end Bost.Amenable.HigsonKasparov.ProperExtension
