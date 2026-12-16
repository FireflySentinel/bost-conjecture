import Challenge.Idempotents

/-! # Products with the Bott class and loops -/

/-! ### `Bost/Spec/Formula.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Matrix

def double (p q : Mat 𝕜 G ι) :=
  fromBlocks (q*p*q + (1-q)) (q*p*(1-q)) ((1-q)*p*q) ((1-q)*p*(1-q))

theorem conjugate_formula (p q : Mat 𝕜 G ι) (hq : q*q=q) :
    conjugate 1 p q = double p q := by
  have ht := turn_idem (comp_idem hq)
  rw [sub_sub_cancel] at ht
  have h₁ : q*(1-q) = 0 := by rw [mul_sub,mul_one,hq,sub_self]
  have h₂ : (1-q)*q = 0 := by rw [sub_mul,one_mul,hq,sub_self]
  have h' : turn (-(1-q)) = fromBlocks q (1-q) (-(1-q)) q := by
    simp only [turn,upper,lower,fromBlocks_multiply,neg_neg,mul_one,one_mul,mul_zero,
      add_zero,zero_add,mul_neg,comp_idem hq,← sub_eq_add_neg,sub_sub_cancel,h₁]
    rw [zero_sub,neg_mul,comp_idem hq,add_comm (-(1-q)),← sub_eq_add_neg,sub_sub_cancel]
  rw [conjugate,one_smul,ht,h',fromBlocks_multiply,fromBlocks_multiply]
  simp only [double,mul_zero,zero_mul,zero_add,add_zero,h₁,h₂,neg_mul,mul_neg,comp_idem hq,
    neg_neg,neg_zero]

end Bost.Spec

end

/-! ### `Bost/Spec/Structure.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]
open Cyc
variable [BottData 𝕜]

/-- The coordinates of the Bott class. Their number is the period. -/
abbrev B (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] := Fin (BottData.d 𝕜) ⊕ Unit

/-- The identification of `ℝ^(d+1)` with `ℝ^d × ℝ`, scaled by two. -/
def coord (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] : Euclid (B 𝕜) ≃ₜ BR 𝕜 :=
  (Homeomorph.sumArrowHomeomorphProdArrow.trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.funUnique Unit ℝ))).trans
      (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero)

theorem large_coord {v : Euclid (B 𝕜)} (h : 1/2 ≤ ‖v‖) : 1 ≤ ‖coord 𝕜 v‖ := by
  change 1 ≤ ‖(2 : ℝ) • ((fun i => v (.inl i)),v (.inr ()))‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2),Prod.norm_def]
  have e : ‖v‖ ≤ max ‖fun i => v (.inl i)‖ ‖v (.inr ())‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    rintro (i|⟨⟩)
    · exact le_trans (norm_le_pi_norm (fun i => v (.inl i)) i) (le_max_left _ _)
    · exact le_max_right _ _
  linarith

/-- The index set of the product of a matrix with the Bott class. -/
abbrev Next (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (ι : Type) := (ι ⊕ ι) × BI 𝕜

/-- The index of the original matrix under an index of the product. -/
def rootIdx (i : Next 𝕜 ι ⊕ Next 𝕜 ι) : ι ⊕ ι := Sum.elim Prod.fst Prod.fst i

/-- The difference of the products of `y` and of the reference idempotent with the Bott class. -/
def tensor (y : Idems 𝕜 G X ι) (v : Euclid (B 𝕜)) :=
  conjugate 1 (bottMat y.val.2 (coord 𝕜 v)) (bottMat (base ι (Ell1 G 𝕜)) (coord 𝕜 v))

omit [TopologicalSpace X] in
theorem tensor_outer (y : Idems 𝕜 G X ι) {v : Euclid (B 𝕜)} (h : 1/2 ≤ ‖v‖) :
    tensor y v = base (Next 𝕜 ι) _ := by
  unfold tensor
  rw [bottMat_of_large y.val.2 (large_coord h),← bottMat_of_large (base ι (Ell1 G 𝕜)) (large_coord h)]
  exact conjugate_self (bottMat_idem base_mul _)

/-! ### `Bost/Spec/Chart.lean` -/

/-- The coordinates of the cube at level `a`. Their number is `j + b|j| + ab`, where `b` is the
period. -/
def axis (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) : ℕ → Type
  | 0 => Fin (j + (bdim 𝕜 : ℤ) * |j|).toNat
  | a+1 => axis 𝕜 j a ⊕ B 𝕜

end Bost.Spec

end

/-! ### `Bost/Spec/Join.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

/-- The bijection `(ι ⊕ κ) ⊕ (ι ⊕ κ) ≃ (ι ⊕ ι) ⊕ (κ ⊕ κ)`. -/
def interleave (ι κ : Type) := Equiv.sumSumSumComm ι κ ι κ

/-- The block sum of two labelled idempotents. -/
def block (y : Idems 𝕜 G X ι) (z : Idems 𝕜 G X κ) : Idems 𝕜 G X (ι ⊕ κ) :=
  ⟨(fun i => Sum.elim y.val.1 z.val.1 (interleave ι κ i),
    (fromBlocks y.val.2 0 0 z.val.2).submatrix (interleave ι κ) (interleave ι κ)),by
      rw [submatrix_mul_equiv]
      simp [fromBlocks_multiply,y.property.1,z.property.1],
    fun i j g h => y.property.2.fromBlocks z.property.2 _ _ g h⟩

omit [Fintype ι] [Fintype κ] in
theorem base_sum (A : Type*) [Ring A] :
    (fromBlocks (base ι A) 0 0 (base κ A)).submatrix (interleave ι κ) (interleave ι κ) =
      base (ι ⊕ κ) A := by
  unfold base
  rw [← fromBlocks_one (l := ι) (m := κ)]
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

end Bost.Spec

end

/-! ### `Bost/Spec/Universal.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]
open Cyc
variable [BottData 𝕜]
open scoped Classical

instance (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) (a : ℕ) :
    Nonempty (axis 𝕜 j (a+1)) := ⟨(Sum.inr (Sum.inr ()) : axis 𝕜 j a ⊕ B 𝕜)⟩

end Bost.Spec

end

/-! ### `Bost/Spec/Post.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

section

variable {U U' : Type*} [TopologicalSpace U] [TopologicalSpace U'] {u : U} {v : U'}

/-- The composition of a generalized loop with a based map. -/
def post (f : U → U') (hf : Continuous f) (e : f u = v) (p : Ω^ N U u) : Ω^ N U' v :=
  ⟨⟨fun x => f (p x),hf.comp p.val.continuous⟩,fun x hx => (congrArg f (p.property x hx)).trans e⟩

omit [Fintype N] in
theorem post_congr (f : U → U') (hf : Continuous f) (e : f u = v)
    {p q : Ω^ N U u} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (post f hf e p) (post f hf e q) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨⟨⟨fun z => f (H z),hf.comp H.continuous⟩,
    fun x => congrArg f (H.apply_zero x),fun x => congrArg f (H.apply_one x)⟩,
    fun t x hx => congrArg f (H.prop' t x hx)⟩⟩

/-- The map of homotopy groups induced by a based map. -/
def onPi (N : Type) (f : U → U') (hf : Continuous f) (e : f u = v) :
    HomotopyGroup N U u → HomotopyGroup N U' v :=
  Quotient.map (post f hf e) (fun _ _ h => post_congr _ _ _ h)

omit [Fintype N] in
theorem post_hom {p q : Ω^ N U u} (F : I × (I^N) → U)
    (hc : Continuous F) (h0 : ∀ x, F (0,x) = p x) (h1 : ∀ x, F (1,x) = q x)
    (hb : ∀ t x, x ∈ Cube.boundary N → F (t,x) = u) :
    GenLoop.Homotopic p q :=
  ⟨⟨⟨⟨F,hc⟩,h0,h1⟩,fun t x hx => (hb t x hx).trans (p.property x hx).symm⟩⟩

end

end Bost.Spec

end
