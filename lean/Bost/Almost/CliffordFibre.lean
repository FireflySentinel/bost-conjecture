module

public import Bost.Almost.FormGrading
public import Bost.Lafforgue.Dirac.Clifford
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public noncomputable section

open ContinuousLinearMap
open Bost.Lafforgue
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]


local instance cliffordFibreLamNormedAdd : NormedAddCommGroup (Lam V) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordFibreLamComplex : NormedSpace ℂ (Lam V) :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))

theorem lamGrading_extC (v : V) (a : Lam V) :
    lamGrading V (extC v a) = -extC v (lamGrading V a) := by
  apply PiLp.ext
  intro ⟨k,hk⟩
  rcases k with _ | k
  · rw [lamGrading_apply]
    change degreeSign 0 • (0 : Fib V 0) = -0
    simp
  · rw [lamGrading_apply]
    change degreeSign (k+1) • (toFib V (k+1) (extMul v ((toFib V k).symm (a ⟨k, by omega⟩)))) =
      -(toFib V (k+1) (extMul v ((toFib V k).symm ((lamGrading V a) ⟨k, by omega⟩))))
    rw [lamGrading_apply, map_smul, extMul_smul, map_smul, degreeSign_succ, neg_smul]

theorem lamGrading_conj_extC (v : V) :
    (lamGrading V).conjStarAlgEquiv (extC v) = -extC v := by
  ext a
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, lamGrading_extC,
    LinearIsometryEquiv.apply_symm_apply, neg_apply]

theorem map_add_star_of_map_neg {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]
    (u : D ≃⋆ₐ[ℂ] D) (T : D) (h : u T = -T) : u (T + star T) = -(T + star T) := by
  rw [map_add, map_star, h, star_neg, neg_add]

theorem lamGrading_conj_cliff (v : V) :
    (lamGrading V).conjStarAlgEquiv (cliff v) = -cliff v :=
  map_add_star_of_map_neg (lamGrading V).conjStarAlgEquiv (extC v) (lamGrading_conj_extC v)

theorem lamGrading_preserves_ClAlg (T : ↥(ClAlg V)) :
    (lamGrading V).conjStarAlgEquiv T.val ∈ ClAlg V := by
  have h : ClAlg V ≤ (ClAlg V).comap (lamGrading V).conjStarAlgEquiv.toStarAlgHom := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨v,rfl⟩
    change (lamGrading V).conjStarAlgEquiv (cliff v) ∈ ClAlg V
    rw [lamGrading_conj_cliff]
    exact neg_mem (cliff_mem v)
  exact h T.property

def cliffordGrade (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : ↥(ClAlg V) →⋆ₐ[ℂ] ↥(ClAlg V) :=
  ((lamGrading V).conjStarAlgEquiv.toStarAlgHom.comp (ClAlg V).subtype).codRestrict (ClAlg V)
    lamGrading_preserves_ClAlg

theorem cliffordGrade_square (T : ↥(ClAlg V)) : cliffordGrade V (cliffordGrade V T) = T := by
  apply Subtype.ext
  change (lamGrading V).conjStarAlgEquiv ((lamGrading V).conjStarAlgEquiv T.val) = T.val
  have h : (lamGrading V).trans (lamGrading V) = LinearIsometryEquiv.refl ℂ (Lam V) :=
    LinearIsometryEquiv.ext lamGrading_square
  rw [← StarAlgEquiv.trans_apply, ← LinearIsometryEquiv.conjStarAlgEquiv_trans, h,
    LinearIsometryEquiv.conjStarAlgEquiv_refl]
  rfl

abbrev CliffordFibre (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] := ↥(ClAlg V)

instance cliffordFibreCStar (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : CStarAlgebra (CliffordFibre V) :=
  StarSubalgebra.cstarAlgebra (ClAlg V)

local instance cliffordFibreLocalNonUnital : NonUnitalCStarAlgebra (CliffordFibre V) :=
  @CStarAlgebra.toNonUnitalCStarAlgebra (CliffordFibre V) (cliffordFibreCStar V)
local instance cliffordFibreLocalNormedAdd : NormedAddCommGroup (CliffordFibre V) :=
  cliffordFibreLocalNonUnital.toNonUnitalNormedRing.toNormedAddCommGroup
local instance cliffordFibreLocalComplex : NormedSpace ℂ (CliffordFibre V) :=
  cliffordFibreLocalNonUnital.toNormedSpace

instance cliffordFibreRealNormedSpace (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedSpace ℝ (CliffordFibre V) :=
  NormedSpace.complexToReal

def cliffordOrthogonalHom (u : V ≃ₗᵢ[ℝ] V) : CliffordFibre V →⋆ₐ[ℂ] CliffordFibre V :=
  ((lamIso u).conjStarAlgEquiv.toStarAlgHom.comp (ClAlg V).subtype).codRestrict (ClAlg V)
    (fun T => map_ClAlg u T.property)

theorem cliffordOrthogonalHom_norm (u : V ≃ₗᵢ[ℝ] V) (T : CliffordFibre V) :
    ‖cliffordOrthogonalHom u T‖ = ‖T‖ := by
  change ‖(lamIso u).conjStarAlgEquiv T.val‖ = ‖T.val‖
  exact StarAlgEquiv.norm_map (lamIso u).conjStarAlgEquiv T.val

theorem cliffordGrade_norm (T : CliffordFibre V) : ‖cliffordGrade V T‖ = ‖T‖ := by
  change ‖(lamGrading V).conjStarAlgEquiv T.val‖ = ‖T.val‖
  exact StarAlgEquiv.norm_map (lamGrading V).conjStarAlgEquiv T.val

theorem continuous_cliffordGrade : Continuous (cliffordGrade V) :=
  (AddMonoidHomClass.isometry_of_norm (cliffordGrade V) cliffordGrade_norm).continuous

theorem extC_add_left (v w : V) : extC (v+w) = extC v + extC w := by
  apply ContinuousLinearMap.ext
  intro a
  apply PiLp.ext
  intro ⟨k,hk⟩
  rcases k with _ | k
  · change (0 : Fib V 0) = 0+0
    simp
  · change toFib V (k+1) (extMul (v+w) ((toFib V k).symm (a ⟨k, by omega⟩))) =
      toFib V (k+1) (extMul v ((toFib V k).symm (a ⟨k, by omega⟩))) +
        toFib V (k+1) (extMul w ((toFib V k).symm (a ⟨k, by omega⟩)))
    rw [extMul_add_left, map_add]

theorem extC_smul_left (r : ℝ) (v : V) : extC (r • v) = r • extC v := by
  apply ContinuousLinearMap.ext
  intro a
  apply PiLp.ext
  intro ⟨k,hk⟩
  rcases k with _ | k
  · change (0 : Fib V 0) = r • 0
    simp
  · change toFib V (k+1) (extMul (r • v) ((toFib V k).symm (a ⟨k, by omega⟩))) =
      r • toFib V (k+1) (extMul v ((toFib V k).symm (a ⟨k, by omega⟩)))
    rw [extMul_smul_left, map_smul, Complex.coe_smul]

theorem star_add_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a b : H →L[ℂ] H) : star (a+b) = star a + star b := star_add a b

theorem star_real_smul_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : ℝ) (a : H →L[ℂ] H) : star ((r : ℂ) • a) = (r : ℂ) • star a := by
  rw [star_smul, Complex.star_def, Complex.conj_ofReal]

theorem cliff_add (v w : V) : cliff (v+w) = cliff v + cliff w := by
  have h : star (extC v + extC w) = star (extC v) + star (extC w) := star_add_clm (extC v) (extC w)
  simp only [cliff, extC_add_left, h]
  abel

theorem cliff_smul (r : ℝ) (v : V) : cliff (r • v) = r • cliff v := by
  have h : star (r • extC v) = r • star (extC v) := by
    exact star_real_smul_clm r (extC v)
  simp only [cliff,extC_smul_left,h,smul_add]

def cliffVector : V →L[ℝ] CliffordFibre V :=
  ({ toFun := fun v => ⟨cliff v,cliff_mem v⟩
     map_add' := fun v w => Subtype.ext (cliff_add v w)
     map_smul' := fun r v => Subtype.ext (cliff_smul r v) } : V →ₗ[ℝ] CliffordFibre V).toContinuousLinearMap

@[simp] theorem cliffVector_val (v : V) : (cliffVector v).val = cliff v := rfl

theorem cliffVector_grade (v : V) : cliffordGrade V (cliffVector v) = -cliffVector v :=
  Subtype.ext (lamGrading_conj_cliff v)


end Bost.Lafforgue.Dirac
