import Challenge.BottIdempotent

/-! # Spaces of idempotents over the ℓ¹ transport groupoid -/

/-! ### `Bost/MatTrans.lean` -/

noncomputable section
open scoped unitInterval Matrix.Norms.Operator
namespace Bost

abbrev Mat (𝕜 : Type) [RCLike 𝕜] (G : Type*) (ι : Type*) := Matrix ι ι (Ell1 G 𝕜)

end Bost

end

/-! ### `Bost/IdemFix.lean` -/

noncomputable section
open scoped BigOperators Matrix Topology
namespace Bost

section Ctrl

variable {G : Type*} [Group G] {X : Type*} [MulAction G X] {R : Type*} [NormedRing R]
variable {ι : Type*}

theorem Ctrl.smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (c : 𝕜) {l : ι → X}
    {A : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) : Ctrl l (c • A) := by
  intro i j g h
  refine hA i j g fun h2 => h ?_
  rw [Matrix.smul_apply, Ell1.smul_apply, h2, smul_zero]

variable [CompleteSpace R]

theorem Ctrl.mul [Fintype ι] {l : ι → X} {A B : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A)
    (hB : Ctrl l B) : Ctrl l (A * B) := by
  intro i j g h
  rw [Matrix.mul_apply, Ell1.coe_sum] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Ell1.mul_apply] at hk
  have : ∃ a, A i k a * B k j (a⁻¹ * g) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hk (by simp [hcon])
  obtain ⟨a, ha⟩ := this
  rw [hA i k a (left_ne_zero_of_mul ha), hB k j _ (right_ne_zero_of_mul ha), smul_smul,
    mul_inv_cancel_left]

end Ctrl

end Bost

end

/-! ### `Bost/Spec/Shear.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Matrix

/-- Matrices over `ℓ¹(G; 𝕜)`. -/
abbrev Mat (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) :=
  Matrix ι ι (Ell1 G 𝕜)

section Algebra

variable {A : Type*} [Ring A]

/-- The block matrix `[[1, x], [0, 1]]`. -/
def upper (x : Matrix ι ι A) : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks 1 x 0 1

/-- The block matrix `[[1, 0], [x, 1]]`. -/
def lower (x : Matrix ι ι A) : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks 1 0 x 1

/-- The product of three shears. It is `[[0, -1], [1, 0]]` at `x = 1`. -/
def turn (x : Matrix ι ι A) := upper (-x) * lower x * upper (-x)

@[simp] theorem upper_cancel (x : Matrix ι ι A) : upper x * upper (-x) = 1 := by
  simp [upper,fromBlocks_multiply,fromBlocks_one]

@[simp] theorem lower_cancel (x : Matrix ι ι A) : lower x * lower (-x) = 1 := by
  simp [lower,fromBlocks_multiply,fromBlocks_one]

@[simp] theorem turn_cancel (x : Matrix ι ι A) : turn x * turn (-x) = 1 := by
  have hu := upper_cancel (-x)
  rw [neg_neg] at hu
  unfold turn
  rw [neg_neg,mul_assoc (upper x),← mul_assoc _ (upper x),
      mul_assoc _ (upper (-x)),hu,mul_one,mul_assoc _ (lower x),
      ← mul_assoc (lower x),lower_cancel,one_mul,hu]

theorem comp_idem {q : Matrix ι ι A} (hq : q * q = q) : (1-q)*(1-q) = 1-q := by
  rw [sub_mul,one_mul,mul_sub,mul_one,hq,sub_self,sub_zero]

theorem turn_idem {x : Matrix ι ι A} (h : x*x=x) :
    turn x = fromBlocks (1-x) (-x) x (1-x) := by
  simp [turn,upper,lower,fromBlocks_multiply,h,sub_eq_add_neg,add_mul,add_comm]

/-- The projection `diag(1, 0)`, the reference idempotent. -/
def base (ι : Type) [DecidableEq ι] (A : Type*) [Ring A] : Matrix (ι ⊕ ι) (ι ⊕ ι) A :=
  fromBlocks (1 : Matrix ι ι A) 0 0 0

end Algebra

/-- The conjugate of `diag(p, 1 - q)` by `turn (s • (1 - q))`. At `s = 1` it represents the difference
`[p] - [q]`, and it is the reference idempotent when `p = q`. -/
def conjugate (s : ℝ) (p q : Mat 𝕜 G ι) :=
  turn (s • (1-q)) * fromBlocks p 0 0 (1-q) * turn (-(s • (1-q)))

theorem conjugate_idem {p q : Mat 𝕜 G ι} (hp : p*p=p) (hq : q*q=q) (s : ℝ) :
    conjugate s p q * conjugate s p q = conjugate s p q := by
  let x := s • (1-q)
  let m := fromBlocks p (0 : Mat 𝕜 G ι) (0 : Mat 𝕜 G ι) (1-q)
  have hm : m * m = m := by simp [m,fromBlocks_multiply,hp,comp_idem hq]
  have ht := turn_cancel (-x)
  rw [neg_neg] at ht
  change turn x * m * turn (-x) * (turn x * m * turn (-x)) = _
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (turn (-x)),ht,mul_one,mul_assoc (turn x) m m,hm]
  rfl

theorem conjugate_self {q : Mat 𝕜 G ι} (hq : q*q=q) :
    conjugate 1 q q = base ι (Ell1 G 𝕜) := by
  have ht := turn_idem (comp_idem hq)
  rw [sub_sub_cancel] at ht
  have h₁ : q*(1-q) = 0 := by rw [mul_sub,mul_one,hq,sub_self]
  have h₂ : (1-q)*q = 0 := by rw [sub_mul,one_mul,hq,sub_self]
  have h' : turn (-(1-q)) = fromBlocks q (1-q) (-(1-q)) q := by
    simp only [turn,upper,lower,fromBlocks_multiply,neg_neg,mul_one,one_mul,mul_zero,
      add_zero,zero_add,mul_neg,comp_idem hq,← sub_eq_add_neg,sub_sub_cancel,h₁]
    rw [zero_sub,neg_mul,comp_idem hq,add_comm (-(1-q)),← sub_eq_add_neg,sub_sub_cancel]
  rw [conjugate,one_smul,ht,h',fromBlocks_multiply,fromBlocks_multiply]
  simp only [base,mul_zero,zero_mul,zero_add,add_zero,h₁,h₂,hq,neg_mul,mul_neg,comp_idem hq,
    neg_neg,add_sub_cancel]
  simp only [neg_zero]

end Bost.Spec

end

/-! ### `Bost/Spec/Normalize.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Matrix

omit [TopologicalSpace X] [Fintype ι] [DecidableEq ι] in
theorem ctrl_blocks {l : ι → X} {a b c d : Mat 𝕜 G ι} (ha : Ctrl l a) (hb : Ctrl l b)
    (hc : Ctrl l c) (hd : Ctrl l d) : Ctrl (Sum.elim l l) (fromBlocks a b c d) := by
  rintro (i|i) (j|j) g h
  · exact ha i j g h
  · exact hb i j g h
  · exact hc i j g h
  · exact hd i j g h

omit [TopologicalSpace X] in
theorem ctrl_turn {l : ι → X} {x : Mat 𝕜 G ι} (h : Ctrl l x) :
    Ctrl (Sum.elim l l) (turn x) := by
  have hu := ctrl_blocks (Ctrl.one l) h.neg (Ctrl.zero l) (Ctrl.one l)
  have hl := ctrl_blocks (Ctrl.one l) (Ctrl.zero l) h (Ctrl.one l)
  exact (hu.mul hl).mul hu

omit [TopologicalSpace X] in
theorem ctrl_conjugate {l : ι → X} {p q : Mat 𝕜 G ι} (hp : Ctrl l p) (hq : Ctrl l q) (s : ℝ) :
    Ctrl (Sum.elim l l) (conjugate s p q) := by
  have h := (Ctrl.one l).sub hq
  exact ((ctrl_turn (h.smul s)).mul (hp.fromBlocks h)).mul (ctrl_turn (h.smul s).neg)

section

variable {Z : Type*} [TopologicalSpace Z]

theorem cont_turn {x : Z → Mat 𝕜 G ι} (h : Continuous x) :
    Continuous fun z => turn (x z) := by
  have hu : Continuous fun z => upper (-(x z)) :=
    continuous_const.matrix_fromBlocks h.neg continuous_const continuous_const
  have hl : Continuous fun z => lower (x z) :=
    continuous_const.matrix_fromBlocks continuous_const h continuous_const
  exact (hu.mul hl).mul hu

theorem cont_conjugate {p q : Z → Mat 𝕜 G ι} {s : Z → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hs : Continuous s) :
    Continuous fun z => conjugate (s z) (p z) (q z) := by
  have hn : Continuous fun z => 1 - q z := continuous_const.sub hq
  exact ((cont_turn (hs.smul hn)).mul
    (hp.matrix_fromBlocks continuous_const continuous_const hn)).mul (cont_turn (hs.smul hn).neg)

end

end Bost.Spec

end

/-! ### `Bost/Spec/Comparison.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Matrix

omit [TopologicalSpace X] [Fintype ι] in
theorem ctrl_base (l : ι ⊕ ι → X) : Ctrl l (base ι (Ell1 G 𝕜)) := by
  rintro (i|i) (j|j) g h
  · exact Ctrl.one (R := 𝕜) (fun i => l (.inl i)) i j g h
  all_goals exact (h rfl).elim

theorem base_mul : base ι (Ell1 G 𝕜) * base ι (Ell1 G 𝕜) = base ι (Ell1 G 𝕜) := by
  simp [base,fromBlocks_multiply]

end Bost.Spec

end

/-! ### `Bost/Spec/Cube.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

/-- The space `ℝ^N`. -/
abbrev Euclid (N : Type) := N → ℝ

/-- The affine map from the cube `I^N` onto `[-r, r]^N`. -/
def expand (r : ℝ) (x : I^N) (i : N) := (2 * (x i : ℝ) - 1) * r

omit [Fintype N] in
theorem cont_expand {r : V → ℝ} {x : V → (I^N)} (hr : Continuous r) (hx : Continuous x) :
    Continuous fun z => expand (r z) (x z) := by
  unfold expand
  fun_prop

theorem expand_boundary {r : ℝ} (hr : 0 ≤ r) {x : I^N} (hx : x ∈ Cube.boundary N) :
    r ≤ ‖expand r x‖ := by
  obtain ⟨i,hi⟩ := hx
  apply le_trans _ (norm_le_pi_norm _ i)
  rcases hi with hi|hi <;> simp [expand,hi,abs_of_nonneg hr]; norm_num

/-! ### `Bost/Spec/Loop.lean` -/

section

variable (𝕜 G X ι)

/-- Idempotent matrices over the ℓ¹ transport groupoid of the `G`-set `X`. Every index carries a label
in `X`, and the coefficient at `g` of the entry from `j` to `i` vanishes unless `l i = g • l j`. -/
abbrev Idems := { y : ((ι ⊕ ι → X) × Matrix (ι ⊕ ι) (ι ⊕ ι) (Ell1 G 𝕜)) //
    y.2 * y.2 = y.2 ∧ Ctrl y.1 y.2 }

end

end Bost.Spec

end
