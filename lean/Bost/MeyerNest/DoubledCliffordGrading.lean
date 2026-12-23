module

public import Bost.Almost.CliffordRelations
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

@[expose] public noncomputable section

open Bost.Lafforgue Bost.Lafforgue.Dirac
open scoped InnerProductSpace

namespace Bost.MeyerNest

local instance (priority := 2000) cliffordFibreRing {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Ring (CliffordFibre E) :=
  (cliffordFibreCStar E).toNormedRing.toRing

section LinearAlgebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

private theorem anticommute_linear {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (T : R) (L : V →ₗ[ℝ] R)
    (h : ∀ i, T * L (b i) = -(L (b i) * T)) (v : V) : T * L v = -(L v * T) := by
  have he : L v = ∑ i, ⟪b i,v⟫_ℝ • L (b i) := by
    simp only [← map_smul,← map_sum,b.sum_repr']
  rw [he,Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
  simp only [mul_smul_comm,smul_mul_assoc,← smul_neg]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a => ⟪b i,v⟫_ℝ • a) (h i)

omit [Algebra ℝ R] in
private theorem anticommute_add (T a b : R) (ha : T*a = -(a*T)) (hb : T*b = -(b*T)) :
    T*(a+b) = -((a+b)*T) := by rw [mul_add,add_mul,ha,hb,neg_add]

omit [Algebra ℝ R] in
private theorem anticommute_conjugation (T a : R) (ha : T*a = -(a*T)) (hT : T*T = 1) :
    T*a*T = -a := by rw [ha,neg_mul,mul_assoc,hT,mul_one]

private theorem conjugation_of_anticommutator (a b : R) (r : ℝ) (ha : a*a = 1)
    (h : a*b+b*a = r • (1 : R)) : r • a - b = a*b*a := by
  have hw := eq_sub_of_add_eq h
  calc
    r • a - b = (r • (1 : R)-b*a)*a := by rw [sub_mul,smul_mul_assoc,one_mul,mul_assoc,ha,mul_one]
    _ = _ := congrArg (fun x => x*a) hw.symm

end LinearAlgebra

section Algebraic

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

def pairedGenerator (a b : R) : R := Complex.I • (a*b)

private theorem pairedGenerator_star (a b : R) (ha : star a = a) (hb : star b = b)
    (hab : a*b = -(b*a)) : star (pairedGenerator a b) = pairedGenerator a b := by
  rw [pairedGenerator,star_smul,Complex.star_def,Complex.conj_I,star_mul,ha,hb,hab,neg_smul,smul_neg]

omit [StarRing R] [StarModule ℂ R] in
private theorem pairedGenerator_square (a b : R) (ha : a*a=1) (hb : b*b=1) (hba : b*a = -(a*b)) :
    pairedGenerator a b * pairedGenerator a b = 1 := by
  have h : (a*b)*(a*b) = -(a*a*(b*b)) := by
    calc
      _ = a*(b*a)*b := by noncomm_ring
      _ = _ := by rw [hba]; noncomm_ring
  rw [pairedGenerator,smul_mul_smul_comm,Complex.I_mul_I,h,ha,hb,mul_one,neg_smul,smul_neg,one_smul,neg_neg]

omit [StarRing R] [StarModule ℂ R] in
private theorem pairedGenerator_commute (a b c d : R) (hac : a*c = -(c*a))
    (hbd : b*d = -(d*b)) (had : a*d = -(d*a)) (hbc : b*c = -(c*b)) :
    Commute (pairedGenerator a b) (pairedGenerator c d) := by
  show (pairedGenerator a b)*(pairedGenerator c d) = _
  unfold pairedGenerator
  rw [smul_mul_smul_comm,smul_mul_smul_comm]
  congr 1
  calc
    _ = a*(b*c)*d := by noncomm_ring
    _ = -(a*c)*(b*d) := by rw [hbc]; noncomm_ring
    _ = -(c*(a*d)*b) := by rw [hac,hbd]; noncomm_ring
    _ = _ := by rw [had]; noncomm_ring

omit [StarRing R] [StarModule ℂ R] in
private theorem pairedGenerator_anticommute_left (a b : R) (hba : b*a = -(a*b)) :
    pairedGenerator a b*a = -(a*pairedGenerator a b) := by
  rw [pairedGenerator,smul_mul_assoc,mul_smul_comm,← smul_neg]
  congr 1
  rw [mul_assoc,hba,mul_neg]

omit [StarRing R] [StarModule ℂ R] in
private theorem pairedGenerator_anticommute_right (a b : R) (hba : b*a = -(a*b)) :
    pairedGenerator a b*b = -(b*pairedGenerator a b) := by
  rw [pairedGenerator,smul_mul_assoc,mul_smul_comm,← smul_neg]
  congr 1
  rw [← mul_assoc b,hba,neg_mul,neg_neg]

omit [StarRing R] [StarModule ℂ R] in
private theorem pairedGenerator_commute_vector (a b c : R) (hac : a*c = -(c*a))
    (hbc : b*c = -(c*b)) : Commute (pairedGenerator a b) c := by
  show (pairedGenerator a b)*c = _
  rw [pairedGenerator,smul_mul_assoc,mul_smul_comm,mul_assoc,hbc,mul_neg,← mul_assoc,hac,neg_mul,neg_neg,mul_assoc]

omit [StarRing R] [Algebra ℂ R] [StarModule ℂ R] in
private theorem add_square_cross (a b z w : R)
    (h : (a+b)*(a+b) = a*a+z+b*b) (hz : z=w) : a*b+b*a = w := by
  calc
    _ = (a+b)*(a+b)-a*a-b*b := by noncomm_ring
    _ = w := by rw [h,hz]; abel

omit [Algebra ℂ R] [StarModule ℂ R] in
private theorem product_selfAdjoint_involution (a b : R) (h : Commute a b)
    (ha : star a = a) (hb : star b = b) (ha' : a*a = 1) (hb' : b*b = 1) :
    star (a*b) = a*b ∧ (a*b)*(a*b) = 1 := by
  refine ⟨by rw [star_mul,ha,hb,h.eq],?_⟩
  calc
    _ = a*(b*a)*b := by noncomm_ring
    _ = a*a*(b*b) := by rw [← h.eq]; noncomm_ring
    _ = 1 := by rw [ha',hb',mul_one]

omit [StarRing R] [Algebra ℂ R] [StarModule ℂ R] in
private theorem rotate_anticommuting_product (a c r : R)
    (har : a*c = -(c*a)) (hcr : Commute c r) : (a*r)*c = -(c*(a*r)) := by
  rw [mul_assoc,← hcr.eq,← mul_assoc,har,neg_mul,mul_assoc]

section Product

variable {ι : Type*} (f : ι → R) (h : ∀ i j, Commute (f i) (f j))

def commutingProduct (s : Finset ι) : R := s.noncommProd f fun i _ j _ _ => h i j

omit [Algebra ℂ R] [StarModule ℂ R] in
private theorem commutingProduct_selfAdjoint_involution (s : Finset ι)
    (hstar : ∀ i, star (f i) = f i) (hsquare : ∀ i, f i * f i = 1) :
    star (commutingProduct f h s) = commutingProduct f h s ∧
      commutingProduct f h s * commutingProduct f h s = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : commutingProduct f h (∅ : Finset ι) = (1 : R) :=
      Finset.noncommProd_empty f _
    rw [he,star_one,one_mul]
    exact ⟨rfl,rfl⟩
  | @insert i s hi hs =>
    have he : commutingProduct f h (insert i s) = f i * commutingProduct f h s :=
      Finset.noncommProd_insert_of_notMem s i f _ hi
    rw [he]
    exact product_selfAdjoint_involution _ _ (Finset.noncommProd_commute s f _ _ fun j _ => h i j)
      (hstar i) hs.1 (hsquare i) hs.2

omit [StarRing R] [Algebra ℂ R] [StarModule ℂ R] in
private theorem commutingProduct_anticommute [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (c : R)
    (hc : f i * c = -(c*f i)) (hc' : ∀ j, j ≠ i → Commute (f j) c) :
    commutingProduct f h s * c = -(c * commutingProduct f h s) := by
  have hr : Commute c (commutingProduct f h (s.erase i)) :=
    Finset.noncommProd_commute _ _ _ _ fun j hj => (hc' j (Finset.mem_erase.mp hj).1).symm
  have hp : f i * commutingProduct f h (s.erase i) = commutingProduct f h s :=
    Finset.mul_noncommProd_erase s hi f _
  rw [← hp]
  exact rotate_anticommuting_product _ _ _ hc hr

end Product

end Algebraic

section CliffordLinear

variable {R : Type*} [Ring R] [Module ℝ R]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem cliffordLinear_anticommutator (c : E →ₗ[ℝ] R)
    (h : ∀ v, c v*c v=‖v‖^2 • (1:R)) (v w : E) :
    c v*c w+c w*c v = (2*⟪v,w⟫_ℝ) • (1:R) := by
  have hs := h (v+w)
  rw [map_add,norm_add_sq_real,add_smul,add_smul,← h v,← h w] at hs
  exact add_square_cross _ _ _ _ hs rfl

private theorem cliffordLinear_anticommute (c : E →ₗ[ℝ] R)
    (h : ∀ v, c v*c v=‖v‖^2 • (1:R)) {v w : E} (hvw : ⟪v,w⟫_ℝ=0) :
    c v*c w = -(c w*c v) := by
  have he := cliffordLinear_anticommutator c h v w
  rw [hvw,mul_zero,zero_smul] at he
  exact eq_neg_of_add_eq_zero_left he

end CliffordLinear

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev CliffordDouble (V : Type) := WithLp 2 (V × V)

instance doubledFiniteDimensional : FiniteDimensional ℝ (CliffordDouble V) :=
  LinearEquiv.finiteDimensional (WithLp.linearEquiv 2 ℝ (V × V)).symm

private theorem cliffVector_star {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) : star (cliffVector v) = cliffVector v :=
  Subtype.ext (isSelfAdjoint_cliff v).star_eq

private theorem cliffVector_square {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    cliffVector v * cliffVector v = ‖v‖^2 • (1 : CliffordFibre E) := Subtype.ext (cliff_sq v)

private theorem cliffVector_anticommutator {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v w : E) :
    cliffVector v * cliffVector w + cliffVector w * cliffVector v =
      (2 * ⟪v,w⟫_ℝ) • (1 : CliffordFibre E) :=
  cliffordLinear_anticommutator (R := CliffordFibre E) (cliffVector (V:=E)).toLinearMap
    (cliffVector_square (E:=E)) v w

private theorem cliffVector_anticommute {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v w : E} (h : ⟪v,w⟫_ℝ = 0) :
    cliffVector v * cliffVector w = -(cliffVector w * cliffVector v) :=
  cliffordLinear_anticommute (R := CliffordFibre E) (cliffVector (V:=E)).toLinearMap
    (cliffVector_square (E:=E)) h

section Doubled

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (e : CliffordDouble V ≃ₗᵢ[ℝ] E)

def doubleLeftLinear (u : CliffordDouble V ≃ₗᵢ[ℝ] E) : V →ₗ[ℝ] E where
  toFun v := u (WithLp.toLp 2 (v,0))
  map_add' v w := by
    rw [← map_add]
    congr 1
    apply WithLp.ofLp_injective 2
    simp
  map_smul' t v := by
    rw [← map_smul]
    congr 1
    apply WithLp.ofLp_injective 2
    simp

def doubleRightLinear (u : CliffordDouble V ≃ₗᵢ[ℝ] E) : V →ₗ[ℝ] E where
  toFun v := u (WithLp.toLp 2 (0,v))
  map_add' v w := by
    rw [← map_add]
    congr 1
    apply WithLp.ofLp_injective 2
    simp
  map_smul' t v := by
    rw [← map_smul]
    congr 1
    apply WithLp.ofLp_injective 2
    simp

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
private theorem doubleLeft_apply (v : V) : doubleLeftLinear e v = e (WithLp.toLp 2 (v,0)) := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
private theorem doubleRight_apply (v : V) : doubleRightLinear e v = e (WithLp.toLp 2 (0,v)) := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
private theorem left_inner (v w : V) : ⟪doubleLeftLinear e v,doubleLeftLinear e w⟫_ℝ = ⟪v,w⟫_ℝ := by
  rw [doubleLeft_apply,doubleLeft_apply,e.inner_map_map]
  simp

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
private theorem right_inner (v w : V) : ⟪doubleRightLinear e v,doubleRightLinear e w⟫_ℝ = ⟪v,w⟫_ℝ := by
  rw [doubleRight_apply,doubleRight_apply,e.inner_map_map]
  simp

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
private theorem cross_inner (v w : V) : ⟪doubleLeftLinear e v,doubleRightLinear e w⟫_ℝ = 0 := by
  rw [doubleLeft_apply,doubleRight_apply,e.inner_map_map]
  simp

omit [FiniteDimensional ℝ V] in
private theorem cliffDouble_anticommute (v w : V) :
    cliffVector (V := E) (doubleLeftLinear e v) * cliffVector (V := E) (doubleRightLinear e w) = -(cliffVector (V := E) (doubleRightLinear e w) * cliffVector (V := E) (doubleLeftLinear e v)) :=
  cliffVector_anticommute (cross_inner e v w)

omit [FiniteDimensional ℝ V] in
private theorem cliffDouble_left_square {v : V} (hv : ‖v‖ = 1) :
    cliffVector (V := E) (doubleLeftLinear e v) * cliffVector (V := E) (doubleLeftLinear e v) = 1 := by
  rw [cliffVector_square,doubleLeft_apply,e.norm_map]
  simp [hv]

omit [FiniteDimensional ℝ V] in
private theorem cliffDouble_right_square {v : V} (hv : ‖v‖ = 1) :
    cliffVector (V := E) (doubleRightLinear e v) * cliffVector (V := E) (doubleRightLinear e v) = 1 := by
  rw [cliffVector_square,doubleRight_apply,e.norm_map]
  simp [hv]

def cliffordPair (v : V) : CliffordFibre E :=
  pairedGenerator (cliffVector (V := E) (doubleLeftLinear e v)) (cliffVector (V := E) (doubleRightLinear e v))

omit [FiniteDimensional ℝ V] in
private theorem cliffordPair_star (v : V) : star (cliffordPair e v) = cliffordPair e v :=
  pairedGenerator_star _ _ (cliffVector_star _) (cliffVector_star _) (cliffDouble_anticommute e v v)

omit [FiniteDimensional ℝ V] in
private theorem cliffDouble_anticommute_rev (v w : V) :
    cliffVector (V := E) (doubleRightLinear e w) * cliffVector (V := E) (doubleLeftLinear e v) = -(cliffVector (V := E) (doubleLeftLinear e v) * cliffVector (V := E) (doubleRightLinear e w)) :=
  cliffVector_anticommute (by rw [real_inner_comm,cross_inner])

omit [FiniteDimensional ℝ V] in
private theorem cliffordPair_square {v : V} (h : ‖v‖ = 1) :
    cliffordPair e v * cliffordPair e v = 1 :=
  pairedGenerator_square _ _ (cliffDouble_left_square e h) (cliffDouble_right_square e h)
    (cliffDouble_anticommute_rev e v v)

omit [FiniteDimensional ℝ V] in
private theorem cliffordPair_commute {v w : V} (h : ⟪v,w⟫_ℝ = 0) :
    Commute (cliffordPair e v) (cliffordPair e w) :=
  pairedGenerator_commute (cliffVector (V := E) (doubleLeftLinear e v)) (cliffVector (V := E) (doubleRightLinear e v)) (cliffVector (V := E) (doubleLeftLinear e w)) (cliffVector (V := E) (doubleRightLinear e w))
    (cliffVector_anticommute ((left_inner e v w).trans h))
    (cliffVector_anticommute ((right_inner e v w).trans h))
    (cliffDouble_anticommute e v w) (cliffDouble_anticommute_rev e w v)

omit [FiniteDimensional ℝ V] in
private theorem cliffordPair_anticommute_left (v : V) :
    cliffordPair e v * cliffVector (V := E) (doubleLeftLinear e v) = -(cliffVector (V := E) (doubleLeftLinear e v) * cliffordPair e v) :=
  pairedGenerator_anticommute_left _ _ (cliffDouble_anticommute_rev e v v)

omit [FiniteDimensional ℝ V] in
private theorem cliffordPair_anticommute_right (v : V) :
    cliffordPair e v * cliffVector (V := E) (doubleRightLinear e v) = -(cliffVector (V := E) (doubleRightLinear e v) * cliffordPair e v) :=
  pairedGenerator_anticommute_right _ _ (cliffDouble_anticommute_rev e v v)

omit [FiniteDimensional ℝ V] in
private theorem cliffordPair_commute_left {v w : V} (h : ⟪v,w⟫_ℝ = 0) :
    Commute (cliffordPair e v) (cliffVector (V := E) (doubleLeftLinear e w)) :=
  pairedGenerator_commute_vector (cliffVector (V := E) (doubleLeftLinear e v)) (cliffVector (V := E) (doubleRightLinear e v)) (cliffVector (V := E) (doubleLeftLinear e w))
    (cliffVector_anticommute ((left_inner e v w).trans h)) (cliffDouble_anticommute_rev e w v)

omit [FiniteDimensional ℝ V] in
private theorem cliffordPair_commute_right {v w : V} (h : ⟪v,w⟫_ℝ = 0) :
    Commute (cliffordPair e v) (cliffVector (V := E) (doubleRightLinear e w)) :=
  pairedGenerator_commute_vector (cliffVector (V := E) (doubleLeftLinear e v)) (cliffVector (V := E) (doubleRightLinear e v)) (cliffVector (V := E) (doubleRightLinear e w))
    (cliffDouble_anticommute e v w) (cliffVector_anticommute ((right_inner e v w).trans h))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem cliffordPair_basis_commute (i j : ι) :
    Commute (cliffordPair e (b i)) (cliffordPair e (b j)) := by
  classical
  by_cases h : i=j
  · subst j
    exact Commute.refl _
  · exact cliffordPair_commute e (b.inner_eq_zero h)

def pairedProduct (s : Finset ι) : CliffordFibre E :=
  commutingProduct (fun i => cliffordPair e (b i)) (cliffordPair_basis_commute e b) s

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
private theorem pairedProduct_unitary (s : Finset ι) :
    star (pairedProduct e b s) = pairedProduct e b s ∧ pairedProduct e b s * pairedProduct e b s = 1 :=
  commutingProduct_selfAdjoint_involution _ _ s (fun _ => cliffordPair_star e _)
    (fun i => cliffordPair_square e (b.norm_eq_one i))

def doubledCliffordGradingOn (iso : CliffordDouble V ≃ₗᵢ[ℝ] E) : CliffordFibre E :=
  pairedProduct iso (stdOrthonormalBasis ℝ V) Finset.univ

theorem doubledCliffordGradingOn_star :
    star (doubledCliffordGradingOn e) = doubledCliffordGradingOn e :=
  (pairedProduct_unitary e (stdOrthonormalBasis ℝ V) Finset.univ).1

theorem doubledCliffordGradingOn_square :
    doubledCliffordGradingOn e * doubledCliffordGradingOn e = 1 :=
  (pairedProduct_unitary e (stdOrthonormalBasis ℝ V) Finset.univ).2

omit [FiniteDimensional ℝ V] in
private theorem pairedProduct_anticommute_at (i : ι) (x : CliffordFibre E)
    (h : cliffordPair e (b i) * x = -(x * cliffordPair e (b i)))
    (hc : ∀ j, j ≠ i → Commute (cliffordPair e (b j)) x) :
    pairedProduct e b Finset.univ * x = -(x * pairedProduct e b Finset.univ) :=
  commutingProduct_anticommute _ _ (Finset.mem_univ i) x h hc

omit [FiniteDimensional ℝ V] in
private theorem pairedProduct_anticommute_left (i : ι) :
    pairedProduct e b Finset.univ * cliffVector (V := E) (doubleLeftLinear e (b i)) =
      -(cliffVector (V := E) (doubleLeftLinear e (b i)) * pairedProduct e b Finset.univ) :=
  pairedProduct_anticommute_at e b i _ (cliffordPair_anticommute_left e _) fun _ hj =>
    cliffordPair_commute_left e (b.inner_eq_zero hj)

omit [FiniteDimensional ℝ V] in
private theorem pairedProduct_anticommute_right (i : ι) :
    pairedProduct e b Finset.univ * cliffVector (V := E) (doubleRightLinear e (b i)) =
      -(cliffVector (V := E) (doubleRightLinear e (b i)) * pairedProduct e b Finset.univ) :=
  pairedProduct_anticommute_at e b i _ (cliffordPair_anticommute_right e _) fun _ hj =>
    cliffordPair_commute_right e (b.inner_eq_zero hj)

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
private theorem pairedProduct_anticommute_linear (L : V →ₗ[ℝ] E)
    (h : ∀ i, pairedProduct e b Finset.univ * cliffVector (V := E) (L (b i)) =
      -(cliffVector (V := E) (L (b i)) * pairedProduct e b Finset.univ)) (v : V) :
    pairedProduct e b Finset.univ * cliffVector (V := E) (L v) =
      -(cliffVector (V := E) (L v) * pairedProduct e b Finset.univ) :=
  anticommute_linear b (pairedProduct e b Finset.univ) ((cliffVector (V:=E)).toLinearMap.comp L) h v

theorem doubledCliffordGradingOn_anticommute (v : E) :
    doubledCliffordGradingOn e * cliffVector (V := E) v = -(cliffVector (V := E) v * doubledCliffordGradingOn e) := by
  let b := stdOrthonormalBasis ℝ V
  let w := e.symm v
  have hl := pairedProduct_anticommute_linear e b (doubleLeftLinear e) (pairedProduct_anticommute_left e b) w.fst
  have hr := pairedProduct_anticommute_linear e b (doubleRightLinear e) (pairedProduct_anticommute_right e b) w.snd
  change doubledCliffordGradingOn e * cliffVector (V := E) (doubleLeftLinear e w.fst) = _ at hl
  change doubledCliffordGradingOn e * cliffVector (V := E) (doubleRightLinear e w.snd) = _ at hr
  have hcoords : w = (WithLp.toLp 2 (w.fst,0) + WithLp.toLp 2 (0,w.snd) : CliffordDouble V) := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by change w.fst = w.fst+0; rw [add_zero]) (by change w.snd = 0+w.snd; rw [zero_add])
  have hv : v = doubleLeftLinear e w.fst + doubleRightLinear e w.snd := by
    calc
      v = e w := (e.apply_symm_apply v).symm
      _ = e (WithLp.toLp 2 (w.fst,0) + WithLp.toLp 2 (0,w.snd)) := congrArg e hcoords
      _ = doubleLeftLinear e w.fst + doubleRightLinear e w.snd := map_add e _ _
  let c := cliffVector (V:=E)
  have he : c v = c (doubleLeftLinear e w.fst) + c (doubleRightLinear e w.snd) :=
    (congrArg c hv).trans (map_add c _ _)
  exact (congrArg (fun x : CliffordFibre E => doubledCliffordGradingOn e * x) he).trans
    ((anticommute_add _ _ _ hl hr).trans
      (congrArg (fun x : CliffordFibre E => -(x * doubledCliffordGradingOn e)) he.symm))

end Doubled

section Orthogonal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def cliffordConjugation (a : CliffordFibre E) (hstar : star a = a) (hsq : a*a = 1) :
    CliffordFibre E →⋆ₐ[ℂ] CliffordFibre E :=
  (Unitary.conjStarAlgAut ℂ (CliffordFibre E)
    ⟨a,Unitary.mem_iff.mpr ⟨by rw [hstar,hsq],by rw [hstar,hsq]⟩⟩).toStarAlgHom

private theorem cliffordConjugation_apply (a : CliffordFibre E) (hstar : star a = a) (hsq : a*a = 1)
    (x : CliffordFibre E) : cliffordConjugation a hstar hsq x = a*x*a := by
  change a*x*star a = _
  rw [hstar]

private theorem orthogonalHom_vector (u : E ≃ₗᵢ[ℝ] E) (v : E) :
    cliffordOrthogonalHom u (cliffVector v) = cliffVector (u v) :=
  Subtype.ext (lamIso_cliff u v)

private theorem cliffordOrthogonalHom_ext {f g : CliffordFibre E →⋆ₐ[ℂ] CliffordFibre E}
    (h : ∀ v : E, f (cliffVector v) = g (cliffVector v)) : f = g := by
  apply StarAlgHom.ext_adjoin
  intro a ha
  obtain ⟨v,hv⟩ := ha
  have : a = cliffVector v := Subtype.ext hv.symm
  rw [this]
  exact h v

theorem doubledCliffordGradingOn_implements (e : CliffordDouble V ≃ₗᵢ[ℝ] E) (x : CliffordFibre E) :
    (doubledCliffordGradingOn e) * x * (doubledCliffordGradingOn e) = cliffordGrade E x := by
  let w := doubledCliffordGradingOn e
  let f := cliffordConjugation w (doubledCliffordGradingOn_star e) (doubledCliffordGradingOn_square e)
  have hf (a : CliffordFibre E) : f a = w*a*w :=
    cliffordConjugation_apply w (doubledCliffordGradingOn_star e) (doubledCliffordGradingOn_square e) a
  have he : f = cliffordGrade E := by
    apply cliffordOrthogonalHom_ext
    intro v
    have hc : w*cliffVector v = -(cliffVector v*w) := doubledCliffordGradingOn_anticommute e v
    have hs : w*w = 1 := doubledCliffordGradingOn_square e
    calc
      _ = w*cliffVector v*w := hf _
      _ = -cliffVector v := anticommute_conjugation w (cliffVector v) hc hs
      _ = _ := (cliffVector_grade v).symm
  exact (hf x).symm.trans (DFunLike.congr_fun he x)

private theorem orthogonalHom_singleton_reflection (v : E) (hv : ‖v‖ = 1) :
    cliffordOrthogonalHom (Submodule.reflection (ℝ ∙ v)) =
      cliffordConjugation (cliffVector v) (cliffVector_star v)
        (by rw [cliffVector_square, hv, one_pow, one_smul]) := by
  apply cliffordOrthogonalHom_ext
  intro w
  have hs : cliffVector v * cliffVector v = 1 := by rw [cliffVector_square, hv, one_pow, one_smul]
  have he : cliffVector ((ℝ ∙ v).reflection w) = cliffVector v * cliffVector w * cliffVector v := by
    have hr : (ℝ ∙ v).reflection w = (2 * ⟪v,w⟫_ℝ) • v - w := by
      rw [Submodule.reflection_singleton_apply,hv,RCLike.ofReal_one,one_pow,div_one]
      simp only [two_nsmul,← two_smul ℝ,smul_smul]
    calc
      _ = cliffVector ((2 * ⟪v,w⟫_ℝ) • v - w) := congrArg (cliffVector (V:=E)) hr
      _ = (2 * ⟪v,w⟫_ℝ) • cliffVector v - cliffVector w := by rw [map_sub,map_smul]
      _ = _ := conjugation_of_anticommutator (cliffVector v) (cliffVector w) _ hs (cliffVector_anticommutator v w)
  exact (orthogonalHom_vector _ w).trans (he.trans ((cliffordConjugation_apply (cliffVector v)
    (cliffVector_star v) hs (cliffVector w)).symm))

private theorem orthogonalHom_reflection_fixes (e : CliffordDouble V ≃ₗᵢ[ℝ] E) (v : E) (hv : ‖v‖ = 1) :
    cliffordOrthogonalHom ((ℝ ∙ v).reflection) (doubledCliffordGradingOn e) = -(doubledCliffordGradingOn e) := by
  let w := doubledCliffordGradingOn e
  let a := cliffVector v
  have hs : a*a=1 := (cliffVector_square v).trans (by rw [hv,one_pow,one_smul])
  have hc : w*a = -(a*w) := doubledCliffordGradingOn_anticommute e v
  have ha : a*w = -(w*a) := neg_eq_iff_eq_neg.mp hc.symm
  calc
    _ = cliffordConjugation a (cliffVector_star v) hs w :=
      DFunLike.congr_fun (orthogonalHom_singleton_reflection v hv) w
    _ = a*w*a := cliffordConjugation_apply a (cliffVector_star v) hs w
    _ = -w := anticommute_conjugation a w ha hs

private theorem orthogonalHom_trans (u v : E ≃ₗᵢ[ℝ] E) :
    cliffordOrthogonalHom (u.trans v) = (cliffordOrthogonalHom v).comp (cliffordOrthogonalHom u) := by
  apply cliffordOrthogonalHom_ext
  intro w
  calc
    _ = cliffVector (v (u w)) := orthogonalHom_vector (u.trans v) w
    _ = cliffordOrthogonalHom v (cliffVector (u w)) := (orthogonalHom_vector v (u w)).symm
    _ = _ := congrArg (cliffordOrthogonalHom v) (orthogonalHom_vector u w).symm

private theorem orthogonalHom_one :
    cliffordOrthogonalHom (1 : E ≃ₗᵢ[ℝ] E) = StarAlgHom.id ℂ (CliffordFibre E) := by
  apply cliffordOrthogonalHom_ext
  intro v
  rw [orthogonalHom_vector]
  rfl

private theorem orthogonalHom_neg : cliffordOrthogonalHom (LinearIsometryEquiv.neg ℝ (E:=E)) =
    cliffordGrade E := by
  apply cliffordOrthogonalHom_ext
  intro v
  exact (orthogonalHom_vector _ v).trans
    ((map_neg (cliffVector (V:=E)) v).trans (cliffVector_grade v).symm)

private theorem grading_of_grading (e : CliffordDouble V ≃ₗᵢ[ℝ] E) : cliffordGrade E (doubledCliffordGradingOn e) = (doubledCliffordGradingOn e) := by
  calc
    _ = (doubledCliffordGradingOn e * doubledCliffordGradingOn e) * doubledCliffordGradingOn e :=
      (doubledCliffordGradingOn_implements e (doubledCliffordGradingOn e)).symm
    _ = _ := by rw [doubledCliffordGradingOn_square,one_mul]

private theorem refl_hyperplane_action (e : CliffordDouble V ≃ₗᵢ[ℝ] E) (v : E) :
    cliffordOrthogonalHom ((ℝ ∙ v)ᗮ.reflection) (doubledCliffordGradingOn e) =
      (↑(↑((ℝ ∙ v)ᗮ.reflection.det) : ℝ) : ℂ) • (doubledCliffordGradingOn e) := by
  by_cases hv : v = 0
  · have h : (ℝ ∙ v)ᗮ.reflection = 1 := by
      apply LinearIsometryEquiv.ext
      intro w
      change (ℝ ∙ v)ᗮ.reflection w = w
      have hv₀ : (ℝ ∙ v)ᗮ = ⊤ := by simp [hv]
      exact Submodule.reflection_mem_subspace_eq_self (by rw [hv₀]; exact Submodule.mem_top)
    rw [h,orthogonalHom_one]
    change (doubledCliffordGradingOn e) = (↑(↑((LinearEquiv.refl ℝ E).det) : ℝ) : ℂ) • (doubledCliffordGradingOn e)
    simp
  · let w := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
    have hspan : ℝ ∙ w = ℝ ∙ v :=
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) _
    have hd : (↑((ℝ ∙ v)ᗮ.reflection.det) : ℝ) = -1 := by
      rw [Submodule.linearEquiv_det_reflection,Submodule.orthogonal_orthogonal]
      simp [finrank_span_singleton hv]
    rw [hd,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
    have href : (ℝ ∙ v)ᗮ.reflection = ((ℝ ∙ w).reflection).trans (LinearIsometryEquiv.neg ℝ) := by
      exact (congrArg (fun p : Submodule ℝ E => pᗮ.reflection) hspan.symm).trans
        (Submodule.reflection_orthogonal (ℝ ∙ w))
    let a := doubledCliffordGradingOn e
    have hcomp : cliffordOrthogonalHom ((ℝ ∙ v)ᗮ.reflection) =
        (cliffordGrade E).comp (cliffordOrthogonalHom ((ℝ ∙ w).reflection)) :=
      (congrArg cliffordOrthogonalHom href).trans
        ((orthogonalHom_trans ((ℝ ∙ w).reflection) (LinearIsometryEquiv.neg ℝ)).trans
          (congrArg (fun f => f.comp (cliffordOrthogonalHom ((ℝ ∙ w).reflection))) orthogonalHom_neg))
    calc
      cliffordOrthogonalHom ((ℝ ∙ v)ᗮ.reflection) a =
          cliffordGrade E (cliffordOrthogonalHom ((ℝ ∙ w).reflection) a) := DFunLike.congr_fun hcomp a
      _ = cliffordGrade E (-a) := congrArg (cliffordGrade E) (orthogonalHom_reflection_fixes e w hw)
      _ = -a := (map_neg (cliffordGrade E) a).trans (congrArg Neg.neg (grading_of_grading e))

theorem doubledCliffordGradingOn_orthogonal (e : CliffordDouble V ≃ₗᵢ[ℝ] E) (u : E ≃ₗᵢ[ℝ] E) :
    cliffordOrthogonalHom u (doubledCliffordGradingOn e) =
      (↑(↑u.det : ℝ) : ℂ) • (doubledCliffordGradingOn e) := by
  obtain ⟨l,hl,he⟩ := u.reflections_generate_dim
  subst u
  clear hl
  induction l with
  | nil =>
    change cliffordOrthogonalHom 1 (doubledCliffordGradingOn e) =
      (↑(↑((LinearEquiv.refl ℝ E).det) : ℝ) : ℂ) • (doubledCliffordGradingOn e)
    rw [orthogonalHom_one]
    simp
  | cons v l ih =>
    simp only [List.map_cons,List.prod_cons]
    let a := (ℝ ∙ v)ᗮ.reflection
    let b := (l.map fun x => (ℝ ∙ x)ᗮ.reflection).prod
    change cliffordOrthogonalHom (b.trans a) (doubledCliffordGradingOn e) =
      (↑(↑(a.toLinearEquiv * b.toLinearEquiv).det : ℝ) : ℂ) • (doubledCliffordGradingOn e)
    let c := doubledCliffordGradingOn e
    calc
      cliffordOrthogonalHom (b.trans a) c =
          cliffordOrthogonalHom a (cliffordOrthogonalHom b c) :=
        DFunLike.congr_fun (orthogonalHom_trans b a) c
      _ = cliffordOrthogonalHom a ((↑(↑b.det : ℝ) : ℂ) • c) :=
        congrArg (cliffordOrthogonalHom a) ih
      _ = (↑(↑b.det : ℝ) : ℂ) • ((↑(↑a.det : ℝ) : ℂ) • c) :=
        (map_smul (cliffordOrthogonalHom a) _ _).trans
          (congrArg (fun x : CliffordFibre E => (↑(↑b.det : ℝ) : ℂ) • x) (refl_hyperplane_action e v))
      _ = _ := by rw [smul_smul,map_mul,Units.val_mul,Complex.ofReal_mul,mul_comm]

theorem doubledCliffordGradingOn_fixed (e : CliffordDouble V ≃ₗᵢ[ℝ] E) {u : E ≃ₗᵢ[ℝ] E}
    (hu : (↑u.det : ℝ) = 1) :
    cliffordOrthogonalHom u (doubledCliffordGradingOn e) = doubledCliffordGradingOn e := by
  rw [doubledCliffordGradingOn_orthogonal,hu,Complex.ofReal_one,one_smul]

end Orthogonal

theorem withLpProdCongr_det (u v : V ≃ₗᵢ[ℝ] V) :
    (↑(u.withLpProdCongr 2 v).det : ℝ) = (↑u.det : ℝ) * (↑v.det : ℝ) := by
  let t := WithLp.linearEquiv 2 ℝ (V × V)
  simp only [LinearEquiv.coe_det]
  have h' : (u.withLpProdCongr 2 v).toLinearEquiv.toLinearMap =
      t.symm.toLinearMap ∘ₗ (u.toLinearEquiv.toLinearMap.prodMap v.toLinearEquiv.toLinearMap) ∘ₗ t.toLinearMap := rfl
  rw [h', ← LinearMap.det_prodMap]
  exact LinearMap.det_conj _ t.symm

end Bost.MeyerNest
