import Challenge.Homology

/-! # Homotopy groups of the spaces of idempotents over a Banach algebra -/

/-! ### `Bost/TopK/Relative.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

section

variable {A : Type*} [Ring A]

/-- The space of idempotents of size twice the cardinality of ι. -/
abbrev Proj (A : Type*) [Ring A] (ι : Type) [Fintype ι] :=
  {p : Matrix (ι ⊕ ι) (ι ⊕ ι) A // p * p = p}

/-- The projection onto the first summand. -/
def reference (A : Type*) [Ring A] (ι : Type) [Fintype ι] [DecidableEq ι] : Proj A ι :=
  ⟨base ι A,by simp [base,fromBlocks_multiply]⟩

/-- A representative for the difference of two idempotents. -/
def difference (p q : Matrix ι ι A) :=
  turn (1-q) * fromBlocks p 0 0 (1-q) * turn (-(1-q))

theorem difference_idem {p q : Matrix ι ι A} (hp : p*p=p) (hq : q*q=q) :
    difference p q * difference p q = difference p q := by
  let m := fromBlocks p (0 : Matrix ι ι A) (0 : Matrix ι ι A) (1-q)
  have hm : m * m = m := by simp [m,fromBlocks_multiply,hp,comp_idem hq]
  have ht := turn_cancel (-(1-q))
  rw [neg_neg] at ht
  unfold difference
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (turn (-(1-q))),ht,mul_one,mul_assoc (turn (1-q)) m m,hm]

theorem difference_self {q : Matrix ι ι A} (hq : q*q=q) :
    difference q q = base ι A := by
  have ht := turn_idem (comp_idem hq)
  rw [sub_sub_cancel] at ht
  have h₁ : q*(1-q) = 0 := by rw [mul_sub,mul_one,hq,sub_self]
  have h₂ : (1-q)*q = 0 := by rw [sub_mul,one_mul,hq,sub_self]
  have h' : turn (-(1-q)) = fromBlocks q (1-q) (-(1-q)) q := by
    simp only [turn,upper,lower,fromBlocks_multiply,neg_neg,mul_one,one_mul,mul_zero,
      add_zero,zero_add,mul_neg,comp_idem hq,← sub_eq_add_neg,sub_sub_cancel,h₁]
    rw [zero_sub,neg_mul,comp_idem hq,add_comm (-(1-q)),← sub_eq_add_neg,sub_sub_cancel]
  rw [difference,ht,h',fromBlocks_multiply,fromBlocks_multiply]
  simp only [base,mul_zero,zero_mul,zero_add,add_zero,h₁,h₂,hq,neg_mul,mul_neg,comp_idem hq,
    neg_neg,add_sub_cancel,neg_zero]

end

variable {A : Type*} [NormedRing A]

theorem continuous_turn {x : Z → Matrix ι ι A} (h : Continuous x) :
    Continuous fun z => turn (x z) := by
  have hu : Continuous fun z => upper (-(x z)) :=
    continuous_const.matrix_fromBlocks h.neg continuous_const continuous_const
  have hl : Continuous fun z => lower (x z) :=
    continuous_const.matrix_fromBlocks continuous_const h continuous_const
  exact (hu.mul hl).mul hu

theorem continuous_difference {p q : Z → Matrix ι ι A} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun z => difference (p z) (q z) := by
  have hn : Continuous fun z => 1 - q z := continuous_const.sub hq
  exact ((continuous_turn hn).mul
    (hp.matrix_fromBlocks continuous_const continuous_const hn)).mul (continuous_turn hn.neg)

end Bost.TopK

end

/-! ### `Bost/TopK/Product.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}
variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

def product (v : Euclid (B 𝕜)) (p : Proj A ι) : Matrix (Next 𝕜 ι) (Next 𝕜 ι) A :=
  skron p.val (bottE 𝕜 (coord 𝕜 v)) + skron (1-p.val) (bottE0 𝕜)

theorem product_idem (v : Euclid (B 𝕜)) (p : Proj A ι) :
    product v p * product v p = product v p := by
  have h₁ : p.val * (1-p.val) = 0 := by rw [mul_sub,mul_one,p.property,sub_self]
  have h₂ : (1-p.val) * p.val = 0 := by rw [sub_mul,one_mul,p.property,sub_self]
  simp only [product,mul_add,add_mul,skron_mul,p.property,comp_idem p.property,h₁,h₂,
    bottE_idem,bottE0_idem,skron_zero,add_zero,zero_add]

theorem product_outer {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (p : Proj A ι) :
    product v p = skron 1 (bottE0 𝕜) := by
  rw [product,bottE_eq_of_large 𝕜 _ (large_coord (by linarith)),← skron_add,add_sub_cancel]

theorem continuous_product {p : Z → Proj A ι} {v : Z → Euclid (B 𝕜)}
    (hp : Continuous p) (hv : Continuous v) : Continuous fun z => product (v z) (p z) := by
  refine continuous_matrix fun x y => ?_
  have h₁ := hp.subtype_val.matrix_elem x.1 y.1
  have h₂ := ((continuous_bottE 𝕜).comp ((coord 𝕜).continuous.comp hv)).matrix_elem x.2 y.2
  have h₃ : Continuous fun z => (1 - (p z).val) x.1 y.1 :=
    (continuous_const.sub hp.subtype_val).matrix_elem x.1 y.1
  exact (h₂.smul h₁).add (h₃.const_smul (bottE0 𝕜 x.2 y.2))

/-- Exterior product of the virtual projection [p] − [reference] with the Bott class. -/
def bott (v : Euclid (B 𝕜)) (p : Proj A ι) : Proj A (Next 𝕜 ι) :=
  ⟨difference (product v p) (product v (reference A ι)),
    difference_idem (product_idem _ _) (product_idem _ _)⟩

theorem continuous_bott {p : Z → Proj A ι} {v : Z → Euclid (B 𝕜)}
    (hp : Continuous p) (hv : Continuous v) : Continuous fun z => bott (v z) (p z) :=
  (continuous_difference (continuous_product hp hv) (continuous_product continuous_const hv)).subtype_mk _

theorem bott_ref (v : Euclid (B 𝕜)) :
    bott v (reference A ι) = reference A (Next 𝕜 ι) :=
  Subtype.ext (difference_self (product_idem _ _))

theorem bott_outer {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (p : Proj A ι) :
    bott v p = reference A (Next 𝕜 ι) := by
  apply Subtype.ext
  have h : product v p = product v (reference A ι) :=
    (product_outer hv p).trans (product_outer hv _).symm
  change difference (product v p) _ = _
  rw [h]
  exact difference_self (product_idem _ _)

end Bost.TopK

end

/-! ### `Bost/TopK/MatrixMap.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}
variable {A D : Type*} [NormedRing A] [NormedRing D] [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D]
    (f : A →A[𝕜] D)

abbrev onMatrix {ι : Type} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι A →+* Matrix ι ι D := f.toAlgHom.toRingHom.mapMatrix

def onProj (p : Proj A ι) : Proj D ι := ⟨onMatrix f p.val,by rw [← map_mul,p.property]⟩

omit [BottData 𝕜] in
theorem onProj_continuous : Continuous (onProj (ι:=ι) f) := by
  apply Continuous.subtype_mk
  exact continuous_matrix fun i j => f.continuous.comp (continuous_subtype_val.matrix_elem i j)

omit [BottData 𝕜] in
theorem onBlocks (x y z w : Matrix ι ι A) :
    onMatrix f (fromBlocks x y z w) =
      fromBlocks (onMatrix f x) (onMatrix f y) (onMatrix f z) (onMatrix f w) :=
  fromBlocks_map x y z w f

omit [BottData 𝕜] in
theorem onBase : onMatrix f (base ι A) = base ι D := by
  rw [base,onBlocks,map_one,map_zero]
  rfl

omit [BottData 𝕜] in
theorem onProj_ref : onProj f (reference A ι) = reference D ι := Subtype.ext (onBase f)

omit [BottData 𝕜] in
theorem onTurn (p : Matrix ι ι A) : onMatrix f (turn p) = turn (onMatrix f p) := by
  simp only [turn,upper,lower,map_mul,onBlocks,map_one,map_zero,map_neg]

omit [BottData 𝕜] in
theorem onDifference (p q : Matrix ι ι A) :
    onMatrix f (difference p q) = difference (onMatrix f p) (onMatrix f q) := by
  simp only [difference,map_mul,onTurn,onBlocks,map_zero,map_neg,map_sub,map_one]

omit [BottData 𝕜] in
theorem onSkron (p : Matrix ι ι A) (e : Matrix κ κ 𝕜) :
    onMatrix f (skron p e) = skron (onMatrix f p) e :=
  Matrix.ext fun _ _ => f.map_smul _ _

theorem onProduct (v : Euclid (B 𝕜)) (p : Proj A ι) :
    onMatrix f (product v p) = product v (onProj f p) := by
  rw [product,map_add,onSkron,onSkron,map_sub,map_one]
  rfl

theorem onBott (v : Euclid (B 𝕜)) (p : Proj A ι) :
    onProj f (bott v p) = bott v (onProj f p) := by
  apply Subtype.ext
  change onMatrix f (difference (product v p) (product v (reference A ι))) = _
  rw [onDifference,onProduct,onProduct,onProj_ref]
  rfl

end Bost.TopK

end

/-! ### `Bost/TopK/Structure.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}
open Telescope GenLoop
variable {A : Type*} [NormedRing A]

/-- Block sum with a reference projection of the same size. -/
def pad (p : Proj A ι) : Proj A (ι ⊕ ι) :=
  ⟨(fromBlocks p.val 0 0 (base ι A)).submatrix (interleave ι ι) (interleave ι ι),by
    rw [submatrix_mul_equiv]
    have h : base ι A * base ι A = base ι A := (reference A ι).property
    simp [fromBlocks_multiply,p.property,h]⟩

theorem pad_ref : pad (reference A ι) = reference A (ι ⊕ ι) := by
  apply Subtype.ext
  change (fromBlocks (base ι A) 0 0 (base ι A)).submatrix _ _ = base (ι ⊕ ι) _
  unfold base
  rw [← fromBlocks_one (l:=ι) (m:=ι)]
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

theorem continuous_pad : Continuous (pad (ι:=ι) (A:=A)) :=
  ((continuous_subtype_val.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_submatrix
    (interleave ι ι) (interleave ι ι)).subtype_mk _

variable [NormedAlgebra 𝕜 A]

/-- The product with the Bott class, followed by a reference block of the same size. -/
def structureMap (v : Euclid (B 𝕜)) (p : Proj A ι) : Proj A (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
  pad (bott v p)

theorem structure_base (v : Euclid (B 𝕜)) :
    structureMap v (reference A ι) = reference A _ := by
  rw [structureMap,bott_ref,pad_ref]

theorem structure_outer {v : Euclid (B 𝕜)} (h : 1 ≤ ‖v‖) (p : Proj A ι) :
    structureMap v p = reference A _ := by rw [structureMap,bott_outer h,pad_ref]

theorem continuous_structure :
    Continuous fun z : Euclid (B 𝕜) × Proj A ι => structureMap z.1 z.2 :=
  continuous_pad.comp (continuous_bott continuous_snd continuous_fst)

/-- The loops of idempotents at level `a`. -/
abbrev Family (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (A : Type*) [NormedRing A] (j : ℤ) (a : ℕ) :=
  Ω^ (axis 𝕜 j (a+1)) (Proj A (Width 𝕜 a)) (reference A (Width 𝕜 a))

/-- The structure map from level `a` to level `a + 1`. -/
def advance {a : ℕ} (p : Family 𝕜 A j a) : Family 𝕜 A j (a+1) :=
  Strict.smash (𝕜:=𝕜) structureMap continuous_structure structure_base structure_outer p

theorem advance_hom {a : ℕ} {p q : Family 𝕜 A j a} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (advance p) (advance q) :=
  Strict.smash_hom (𝕜:=𝕜) structureMap continuous_structure structure_base structure_outer h

end Bost.TopK

end

/-! ### `Bost/TopK/Groups.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}
open Telescope GenLoop
variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {a : ℕ}

theorem advance_trans (i : axis 𝕜 j (a+1)) (p q : Family 𝕜 A j a) :
    advance (transAt i p q) =
      transAt (N:=axis 𝕜 j (a+2)) (Sum.inl i) (advance p) (advance q) := by
  refine (Strict.smash_trans (𝕜:=𝕜) structureMap continuous_structure
    structure_base structure_outer i p q).trans ?_
  exact congrArg (fun d : DecidableEq (axis 𝕜 j (a+1) ⊕ B 𝕜) =>
    @transAt _ _ _ _ d (Sum.inl i) (advance p) (advance q)) (Subsingleton.elim _ _)

/-- The homotopy group of the space of idempotents at level `a`. -/
abbrev Stage (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (A : Type*) [NormedRing A] (j : ℤ) (a : ℕ) :=
  Additive (HomotopyGroup (axis 𝕜 j (a+1)) (Proj A (Width 𝕜 a)) (reference A (Width 𝕜 a)))

def element (p : Family 𝕜 A j a) : Stage 𝕜 A j a := Additive.ofMul (Quotient.mk _ p)

omit [NormedAlgebra 𝕜 A] in
theorem represents (x : Stage 𝕜 A j a) : ∃ p, x = element p := by
  obtain ⟨p,h⟩ := Quotient.exists_rep x.toMul
  exact ⟨p,congrArg Additive.ofMul h.symm⟩

omit [NormedAlgebra 𝕜 A] in
theorem element_eq (p q : Family 𝕜 A j a) :
    element p = element q ↔ GenLoop.Homotopic p q :=
  ⟨fun h => Quotient.exact (congrArg Additive.toMul h),
    fun h => congrArg Additive.ofMul (Quotient.sound h)⟩

variable [NeZero (BottData.d 𝕜)]

omit [NormedAlgebra 𝕜 A] in
theorem element_add (i : axis 𝕜 j (a+1)) (p q : Family 𝕜 A j a) :
    element (transAt i p q) = element p + element q := by
  rw [add_comm (element p) (element q)]
  exact congrArg Additive.ofMul (HomotopyGroup.mul_spec (i:=i)).symm

/-- The homomorphism of homotopy groups given by the structure map. -/
def step (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A] (j : ℤ) (a : ℕ) : Stage 𝕜 A j a →+ Stage 𝕜 A j (a+1) :=
  AddMonoidHom.mk'
    (fun x => Quotient.lift (fun p => element (advance p))
      (fun _ _ h => (element_eq _ _).mpr (advance_hom h)) x.toMul) (by
        intro x y
        obtain ⟨p,rfl⟩ := represents x
        obtain ⟨q,rfl⟩ := represents y
        let i := Classical.arbitrary (axis 𝕜 j (a+1))
        rw [← element_add i p q]
        change element (advance (transAt i p q)) = element (advance p) + element (advance q)
        rw [advance_trans]
        exact element_add (a:=a+1) (.inl i) (advance p) (advance q))

theorem step_element (p : Family 𝕜 A j a) : step 𝕜 A j a (element p) = element (advance p) := rfl

end Bost.TopK

end
