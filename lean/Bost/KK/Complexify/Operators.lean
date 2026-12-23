module

public import Bost.KK.Complexify.Module
public import Bost.Analytic.HilbertModuleMixedCompact
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public section

noncomputable section

namespace Bost.KK.Complexify

open Complex Bost.Analytic

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B]
  {B' : Type*} [NonUnitalCStarAlgebra B'] {D : CplxData B B'}
  {M N : HilbertModule ℝ B}

def cmapₗ (T : M.V →L[ℝ] N.V) : (hilbert D M).V →ₗ[ℂ] (hilbert D N).V where
  toFun u := hmk (T (hre u)) (T (him u))
  map_add' u w := hext (by simp) (by simp)
  map_smul' c u := hext (by simp) (by simp)

theorem norm_cmap_le (T : M.V →L[ℝ] N.V) (u : (hilbert D M).V) :
    ‖hmk (D := D) (T (hre u)) (T (him u))‖ ≤ (2 * ‖T‖) * ‖u‖ := by
  refine (norm_le_hre_add _).trans ?_
  simp only [hre_hmk, him_hmk]
  have h₁ := (T.le_opNorm (hre u)).trans (mul_le_mul_of_nonneg_left (norm_hre_le u) (norm_nonneg T))
  have h₂ := (T.le_opNorm (him u)).trans (mul_le_mul_of_nonneg_left (norm_him_le u) (norm_nonneg T))
  linarith

def cmap (T : M.V →L[ℝ] N.V) : (hilbert D M).V →L[ℂ] (hilbert D N).V :=
  (cmapₗ T).mkContinuous (2 * ‖T‖) (norm_cmap_le T)

@[simp] theorem hre_cmap (T : M.V →L[ℝ] N.V) (u : (hilbert D M).V) :
    hre (cmap T u) = T (hre u) := rfl

@[simp] theorem him_cmap (T : M.V →L[ℝ] N.V) (u : (hilbert D M).V) :
    him (cmap T u) = T (him u) := rfl

theorem cext {S T : (hilbert D M).V →L[ℂ] (hilbert D N).V}
    (h₁ : ∀ u, hre (S u) = hre (T u)) (h₂ : ∀ u, him (S u) = him (T u)) : S = T :=
  ContinuousLinearMap.ext fun u => hext (h₁ u) (h₂ u)

theorem cmap_hmk (T : M.V →L[ℝ] N.V) (x y : M.V) :
    cmap T (hmk (D := D) x y) = hmk (T x) (T y) := rfl

theorem norm_cmap (T : M.V →L[ℝ] N.V) :
    ‖(cmap T : (hilbert D M).V →L[ℂ] (hilbert D N).V)‖ ≤ 2 * ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem cmap_add (S T : M.V →L[ℝ] N.V) :
    (cmap (S + T) : (hilbert D M).V →L[ℂ] (hilbert D N).V) = cmap S + cmap T :=
  cext (fun u => by simp) (fun u => by simp)

theorem cmap_sub (S T : M.V →L[ℝ] N.V) :
    (cmap (S - T) : (hilbert D M).V →L[ℂ] (hilbert D N).V) = cmap S - cmap T :=
  cext (fun u => by simp) (fun u => by simp)

theorem cmap_neg (T : M.V →L[ℝ] N.V) :
    (cmap (-T) : (hilbert D M).V →L[ℂ] (hilbert D N).V) = -cmap T :=
  cext (fun u => by simp) (fun u => by simp)

theorem cmap_zero : (cmap (0 : M.V →L[ℝ] N.V) : (hilbert D M).V →L[ℂ] (hilbert D N).V) = 0 :=
  cext (fun u => by simp) (fun u => by simp)

theorem cmap_smul (r : ℝ) (T : M.V →L[ℝ] N.V) :
    (cmap (r • T) : (hilbert D M).V →L[ℂ] (hilbert D N).V) = (r : ℂ) • cmap T :=
  cext (fun u => by simp) (fun u => by simp)

theorem cmap_comp {P : HilbertModule ℝ B} (S : N.V →L[ℝ] P.V) (T : M.V →L[ℝ] N.V) :
    (cmap (S.comp T) : (hilbert D M).V →L[ℂ] (hilbert D P).V) = (cmap S).comp (cmap T) := rfl

theorem cmap_mul (S T : M.V →L[ℝ] M.V) :
    (cmap (S * T) : (hilbert D M).V →L[ℂ] (hilbert D M).V) = cmap S * cmap T := rfl

theorem cmap_one : (cmap (1 : M.V →L[ℝ] M.V) : (hilbert D M).V →L[ℂ] (hilbert D M).V) = 1 := rfl

def cmapAdd : (M.V →L[ℝ] N.V) →+ ((hilbert D M).V →L[ℂ] (hilbert D N).V) where
  toFun := cmap
  map_zero' := cmap_zero
  map_add' := cmap_add

theorem continuous_cmap :
    Continuous (cmap : (M.V →L[ℝ] N.V) → ((hilbert D M).V →L[ℂ] (hilbert D N).V)) :=
  AddMonoidHomClass.continuous_of_bound (cmapAdd (D := D) (M := M) (N := N)) 2 (fun T => norm_cmap T)

theorem mapsTo_closure_span {R : Set (M.V →L[ℝ] N.V)}
    (K : Submodule ℂ ((hilbert D M).V →L[ℂ] (hilbert D N).V))
    (hK : IsClosed (K : Set ((hilbert D M).V →L[ℂ] (hilbert D N).V)))
    (hR : ∀ T ∈ R, cmap T ∈ K) {T : M.V →L[ℝ] N.V}
    (hT : T ∈ closure (Submodule.span ℝ R : Set (M.V →L[ℝ] N.V))) : cmap T ∈ K := by
  have hspan : (Submodule.span ℝ R : Set (M.V →L[ℝ] N.V)) ⊆
      (cmap (D := D)) ⁻¹' (K : Set ((hilbert D M).V →L[ℂ] (hilbert D N).V)) := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem x hx => exact hR x hx
    | zero =>
      simp only [Set.mem_preimage, SetLike.mem_coe, cmap_zero]
      exact K.zero_mem
    | add x y _ _ hx hy =>
      simp only [Set.mem_preimage, SetLike.mem_coe, cmap_add] at hx hy ⊢
      exact K.add_mem hx hy
    | smul r x _ hx =>
      simp only [Set.mem_preimage, SetLike.mem_coe, cmap_smul] at hx ⊢
      exact K.smul_mem _ hx
  exact closure_minimal hspan (hK.preimage continuous_cmap) hT

theorem cmap_rankOne (x y : M.V) :
    (cmap (M.rankOne x y) : (hilbert D M).V →L[ℂ] (hilbert D M).V) =
      (hilbert D M).rankOne (hmk x 0) (hmk y 0) :=
  cext (fun u => by simp [hinner_def]) (fun u => by simp [hinner_def])

theorem cmap_mixedRankOne (x : N.V) (y : M.V) :
    (cmap (M.mixedRankOne N x y) : (hilbert D M).V →L[ℂ] (hilbert D N).V) =
      (hilbert D M).mixedRankOne (hilbert D N) (hmk x 0) (hmk y 0) :=
  cext (fun u => by simp [hinner_def]) (fun u => by simp [hinner_def])

theorem cmap_mem_compact {T : M.V →L[ℝ] M.V} (h : T ∈ M.compactOperators) :
    (cmap T : (hilbert D M).V →L[ℂ] (hilbert D M).V) ∈ (hilbert D M).compactOperators := by
  have h' : T ∈ closure (Submodule.span ℝ (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2) :
      Set (M.V →L[ℝ] M.V)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact h
  refine mapsTo_closure_span (hilbert D M).compactOperators (hilbert D M).isClosed_compactOperators
    ?_ h'
  rintro _ ⟨⟨x, y⟩, rfl⟩
  rw [cmap_rankOne]
  exact (hilbert D M).rankOne_mem_compact _ _

theorem cmap_mem_mixedCompact {T : M.V →L[ℝ] N.V} (h : T ∈ M.mixedCompactOperators N) :
    (cmap T : (hilbert D M).V →L[ℂ] (hilbert D N).V) ∈
      (hilbert D M).mixedCompactOperators (hilbert D N) := by
  have h' : T ∈ closure (Submodule.span ℝ
      (Set.range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2) : Set (M.V →L[ℝ] N.V)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact h
  refine mapsTo_closure_span ((hilbert D M).mixedCompactOperators (hilbert D N))
    (Submodule.isClosed_topologicalClosure _) ?_ h'
  rintro _ ⟨⟨x, y⟩, rfl⟩
  rw [cmap_mixedRankOne]
  exact (hilbert D M).mixedRankOne_mem_compact (hilbert D N) _ _

theorem isAdjoint_cmap {T S : M.V →L[ℝ] M.V} (h : M.IsAdjoint T S) :
    (hilbert D M).IsAdjoint (cmap T) (cmap S) := by
  intro u w
  simp only [hinner_def, hre_cmap, him_cmap, h (hre u), h (him u)]

variable [StarModule ℝ B]

def cadj (T : M.adjointable) : (hilbert D M).adjointable :=
  ⟨cmap T.val, cmap (star T).val, isAdjoint_cmap (M.isAdjoint_star T)⟩

@[simp] theorem cadj_val (T : M.adjointable) : (cadj (D := D) T).val = cmap T.val := rfl

theorem cadj_mul (S T : M.adjointable) : cadj (D := D) (S * T) = cadj S * cadj T :=
  Subtype.ext (cmap_mul S.val T.val)

theorem cadj_one : cadj (D := D) (1 : M.adjointable) = 1 := Subtype.ext cmap_one

theorem cadj_add (S T : M.adjointable) : cadj (D := D) (S + T) = cadj S + cadj T :=
  Subtype.ext (cmap_add S.val T.val)

theorem cadj_sub (S T : M.adjointable) : cadj (D := D) (S - T) = cadj S - cadj T :=
  Subtype.ext (cmap_sub S.val T.val)

theorem cadj_neg (T : M.adjointable) : cadj (D := D) (-T) = -cadj T :=
  Subtype.ext (cmap_neg T.val)

theorem cadj_zero : cadj (D := D) (0 : M.adjointable) = 0 := Subtype.ext cmap_zero

theorem star_cadj (T : M.adjointable) : star (cadj (D := D) T) = cadj (star T) :=
  Subtype.ext (((hilbert D M).isAdjoint_star (cadj T)).unique (isAdjoint_cmap (M.isAdjoint_star T)))

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℝ A]
  {A' : Type*} [NonUnitalCStarAlgebra A'] (DA : CplxData A A')

def crepFun (π : A →ₙₐ[ℝ] (M.V →L[ℝ] M.V)) (z : A') : (hilbert D M).V →L[ℂ] (hilbert D M).V :=
  cmap (π (DA.re z)) + I • cmap (π (DA.im z))

omit [StarModule ℝ B] in
theorem crepFun_mul (π : A →ₙₐ[ℝ] (M.V →L[ℝ] M.V)) (z w : A') :
    crepFun (D := D) DA π (z * w) = crepFun DA π z * crepFun DA π w := by
  simp only [crepFun, DA.re_mul, DA.im_mul, map_sub, map_add, map_mul, cmap_sub, cmap_add,
    cmap_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I, neg_one_smul,
    smul_add]
  abel

def crep (π : A →ₙₐ[ℝ] (M.V →L[ℝ] M.V)) : A' →ₙₐ[ℂ] ((hilbert D M).V →L[ℂ] (hilbert D M).V) where
  toFun := crepFun DA π
  map_smul' c z := by
    simp only [crepFun, DA.re_smul, DA.im_smul, map_sub, map_add, map_smul, cmap_sub, cmap_add,
      cmap_smul, MonoidHom.id_apply, smul_add, smul_smul]
    conv_rhs => rw [← Complex.re_add_im c]
    simp only [add_smul, mul_smul]
    match_scalars <;> ring_nf ; rw [Complex.I_sq] ; ring
  map_zero' := by simp [crepFun, cmap_zero]
  map_add' z w := by
    simp only [crepFun, map_add, cmap_add, smul_add]
    abel
  map_mul' := crepFun_mul DA π

omit [StarModule ℝ B] in
@[simp] theorem crep_apply (π : A →ₙₐ[ℝ] (M.V →L[ℝ] M.V)) (z : A') :
    crep (D := D) DA π z = cmap (π (DA.re z)) + I • cmap (π (DA.im z)) := rfl

omit [StarModule ℝ B] in
theorem crep_j (π : A →ₙₐ[ℝ] (M.V →L[ℝ] M.V)) (a : A) :
    crep (D := D) DA π (DA.j a) = cmap (π a) := by
  simp [cmap_zero]

omit [StarModule ℝ B] in
theorem isAdjoint_crep {π : A →ₙₐ[ℝ] (M.V →L[ℝ] M.V)} (hπ : ∀ a, M.IsAdjoint (π a) (π (star a)))
    (z : A') : (hilbert D M).IsAdjoint (crep DA π z) (crep DA π (star z)) := by
  have h := (isAdjoint_cmap (D := D) (hπ (DA.re z))).add
    ((hilbert D M).isAdjoint_smul (isAdjoint_cmap (D := D) (hπ (DA.im z))) I)
  have e : crep (D := D) DA π (star z) =
      cmap (π (star (DA.re z))) + star I • cmap (π (star (DA.im z))) := by
    rw [crep_apply, DA.re_star, DA.im_star, map_neg, cmap_neg, Complex.star_def, Complex.conj_I,
      smul_neg, neg_smul]
  rw [e]
  exact h

def crepAdj {π : A →ₙₐ[ℝ] (M.V →L[ℝ] M.V)} (hπ : ∀ a, M.IsAdjoint (π a) (π (star a))) :
    A' →⋆ₙₐ[ℂ] (hilbert D M).adjointable where
  toFun z := ⟨crep DA π z, crep DA π (star z), isAdjoint_crep DA hπ z⟩
  map_smul' c z := Subtype.ext (map_smul (crep (D := D) DA π) c z)
  map_zero' := Subtype.ext (map_zero (crep (D := D) DA π))
  map_add' z w := Subtype.ext (map_add (crep (D := D) DA π) z w)
  map_mul' z w := Subtype.ext (map_mul (crep (D := D) DA π) z w)
  map_star' z := Subtype.ext
    (((hilbert D M).isAdjoint_star _).unique (isAdjoint_crep (D := D) DA hπ z)).symm

omit [StarModule ℝ B] in
theorem norm_crep_le {π : A →ₙₐ[ℝ] (M.V →L[ℝ] M.V)} (hπ : ∀ a, M.IsAdjoint (π a) (π (star a)))
    (z : A') : ‖crep (D := D) DA π z‖ ≤ ‖z‖ :=
  NonUnitalStarAlgHom.norm_apply_le (crepAdj (D := D) DA hπ) z

end Bost.KK.Complexify
