import Challenge.BottProduct

/-! # The balanced smash product over the orbit category -/

/-! ### `Bost/Strict/Entry.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Spec Matrix Cyc

abbrev Slots (ι : Type) := ι ⊕ ι

def Diag {ι κ : Type} (π : ι → κ) (A : Mat 𝕜 G ι) :=
  ∀ i j, π i ≠ π j → A i j = 0

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem Diag.sub {π : ι → κ} {A D : Mat 𝕜 G ι} (ha : Diag π A) (hd : Diag π D) :
    Diag π (A-D) := fun i j h => by rw [Matrix.sub_apply,ha i j h,hd i j h,sub_zero]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem Diag.one (π : ι → κ) : Diag π (1 : Mat 𝕜 G ι) :=
  fun _ _ h => Matrix.one_apply_ne (fun e => h (congrArg π e))

omit [Fintype κ] [DecidableEq ι] in
theorem Diag.sandwich {π : ι → κ} {A D : Mat 𝕜 G ι} (ha : Diag π A) (hd : Diag π D)
    {p q : Mat 𝕜 G ι} {i j : ι} (h : ∀ x y, π x = π i → π y = π j → p x y = q x y) :
    (A*p*D) i j = (A*q*D) i j := by
  rw [mul_apply,mul_apply]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : π y = π j
  · congr 1
    rw [mul_apply,mul_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : π x = π i
    · rw [h _ _ hx hy]
    · rw [ha i x (Ne.symm hx),zero_mul,zero_mul]
  · rw [hd y j hy,mul_zero,mul_zero]

omit [Fintype ι] in
theorem base_off {i j : Slots ι} (h : i ≠ j) : base ι (Ell1 G 𝕜) i j = 0 := by
  rcases i with i|i <;> rcases j with j|j
  · exact Matrix.one_apply_ne (fun he => h (congrArg Sum.inl he))
  all_goals rfl

/-! ### `Bost/Strict/Reduced.lean` -/

/-- The index `i` meets an entry at which `p` differs from the reference idempotent. -/
def Used (p : Mat 𝕜 G (Slots ι)) (i : Slots ι) :=
  ∃ j, p i j ≠ base ι _ i j ∨ p j i ≠ base ι _ j i

/-- Equal matrices whose labels agree at the used indices. -/
def Equal (y z : Idems 𝕜 G X ι) :=
  y.val.2 = z.val.2 ∧ ∀ i, Used y.val.2 i → y.val.1 i = z.val.1 i

instance usedSetoid (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (X : Type*) [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Setoid (Idems 𝕜 G X ι) where
  r := Equal
  iseqv := by
    constructor
    · exact fun _ => ⟨rfl,fun _ _ => rfl⟩
    · exact fun h => ⟨h.1.symm,fun i hi => (h.2 i (by rw [h.1]; exact hi)).symm⟩
    · exact fun h k => ⟨h.1.trans k.1,fun i hi => (h.2 i hi).trans
        (k.2 i (by rw [← h.1]; exact hi))⟩

/-- The space of idempotents over the transport groupoid of `X`, in which the labels at unused
indices are forgotten. The reference idempotent gives one point, the base point. -/
abbrev Reduced (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (X : Type*) [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Quotient (usedSetoid 𝕜 G X ι)

def reduce (y : Idems 𝕜 G X ι) : Reduced 𝕜 G X ι := Quotient.mk _ y

omit [TopologicalSpace X] in
theorem reduce_eq {y z : Idems 𝕜 G X ι} : reduce y = reduce z ↔ Equal y z := Quotient.eq

theorem cont_reduce : Continuous (reduce (𝕜 := 𝕜) (G := G) (X := X) (ι := ι)) :=
  continuous_quotient_mk'

/-- The underlying matrix. -/
def matrix : Reduced 𝕜 G X ι → Mat 𝕜 G (Slots ι) :=
  Quotient.lift (fun y => y.val.2) fun _ _ h => h.1

theorem cont_matrix : Continuous (matrix (𝕜 := 𝕜) (G := G) (X := X) (ι := ι)) :=
  continuous_quot_lift _ continuous_subtype_val.snd

end Bost.Strict

end

/-! ### `Bost/Strict/Orbit.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Spec Matrix Cyc
universe u

/-- An object of the orbit category: a nonempty transitive `G`-set. -/
structure Orbit (G : Type u) [Group G] where
  T : Type u
  [action : MulAction G T]
  [inhabited : Nonempty T]
  trans : ∀ a b : T, ∃ g : G, a = g • b

attribute [instance] Orbit.action Orbit.inhabited

/-- Orbits are discrete. -/
instance (T : Orbit G) : TopologicalSpace T.T := ⊥

/-- The space of equivariant maps `T → X`. For `T = G/H` this is the fixed point space `X^H`. -/
abbrev Weight (T : Orbit G) (X : Type*) [MulAction G X] :=
  {f : T.T → X // ∀ (g : G) t, f (g • t) = g • f t}

/-- The morphisms of the orbit category. -/
abbrev Arrow (T U : Orbit G) := Weight T U.T

/-- The map of labelled idempotents induced by a `G`-map. -/
def push {T U : Type*} [MulAction G T] [MulAction G U]
    (f : T → U) (hf : ∀ (g : G) t, f (g • t) = g • f t)
    (y : Idems 𝕜 G T ι) : Idems 𝕜 G U ι :=
  ⟨(f ∘ y.val.1,y.val.2),y.property.1,fun i j g h =>
    (congrArg f (y.property.2 i j g h)).trans (hf g _)⟩

/-- The map of reduced idempotents induced by a `G`-map. -/
def map {T U : Type*} [MulAction G T] [MulAction G U]
    (f : T → U) (hf : ∀ (g : G) t, f (g • t) = g • f t) :
    Reduced 𝕜 G T ι → Reduced 𝕜 G U ι :=
  Quotient.map (push f hf) (fun _ _ h => ⟨h.1,fun i hi => congrArg f (h.2 i hi)⟩)

/-- Composition with a morphism of orbits. -/
def pull {T U : Orbit G} (a : Arrow T U) (v : Weight U X) : Weight T X :=
  ⟨v.val ∘ a.val,fun g t => (congrArg v.val (a.property g t)).trans (v.property g _)⟩

/-- Pairs of an equivariant map `T → X` and a reduced idempotent over `T`, for all orbits `T`. -/
abbrev Raw (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] [DecidableEq ι] := Σ T : Orbit G, Weight T X × Reduced 𝕜 G T.T ι

/-- The relations of the balanced smash product: a morphism of orbits moves from one factor to the
other, and the pairs with the base point of the coefficients are identified. -/
inductive Rel (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] [DecidableEq ι] : Raw 𝕜 G X ι → Raw 𝕜 G X ι → Prop
  | bal {T U : Orbit G} (a : Arrow T U) (v : Weight U X) (y : Reduced 𝕜 G T.T ι) :
      Rel _ _ _ _ ⟨T,pull a v,y⟩ ⟨U,v,map a.val a.property y⟩
  | pt (a b : Raw 𝕜 G X ι) (ha : matrix a.2.2 = base ι _) (hb : matrix b.2.2 = base ι _) :
      Rel _ _ _ _ a b

/-- The balanced smash product over the orbit category of the spaces of equivariant maps `T → X`
and the spaces of reduced idempotents over `T`. -/
abbrev Coend (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] [DecidableEq ι] := Quot (Rel 𝕜 G X ι)

end Bost.Strict

end

/-! ### `Bost/Strict/Eval.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Spec Matrix Cyc

omit [Fintype ι] in
theorem used_base (i : Slots ι) : ¬Used (base ι (Ell1 G 𝕜)) i :=
  fun ⟨_,h⟩ => h.elim (fun e => e rfl) (fun e => e rfl)

theorem map_matrix {T U : Type*} [MulAction G T] [MulAction G U]
    (f : T → U) (hf : ∀ (g : G) t, f (g • t) = g • f t) (y : Reduced 𝕜 G T ι) :
    matrix (map f hf y) = matrix y := by
  induction y using Quotient.inductionOn with | _ y => rfl

omit [TopologicalSpace X] in
theorem base_eq {y z : Reduced 𝕜 G X ι} (hy : matrix y = base ι _) (hz : matrix z = base ι _) :
    y = z := by
  induction y using Quotient.inductionOn with | _ y =>
    induction z using Quotient.inductionOn with | _ z =>
      change y.val.2 = _ at hy
      exact Quotient.sound ⟨hy.trans hz.symm,fun i hi => (used_base i (hy ▸ hi)).elim⟩

def evalRaw (a : Raw 𝕜 G X ι) := map a.2.1.val a.2.1.property a.2.2

/-- The map from the balanced product to the idempotents over the transport groupoid of `X`. -/
def eval : Coend 𝕜 G X ι → Reduced 𝕜 G X ι :=
  Quot.lift evalRaw (by
    intro a b h
    cases h with
    | bal a v y =>
      induction y using Quotient.inductionOn with | _ y => rfl
    | pt a b ha hb =>
      exact base_eq ((map_matrix _ _ _).trans ha) ((map_matrix _ _ _).trans hb))

def fromOrbit {T : Orbit G} (v : Weight T X) (p : Idems 𝕜 G T.T ι) : Coend 𝕜 G X ι :=
  Quot.mk _ ⟨T,v,reduce p⟩

omit [TopologicalSpace X] in
theorem fromOrbit_surj (z : Coend 𝕜 G X ι) :
    ∃ (T : Orbit G) (v : Weight T X) (p : Idems 𝕜 G T.T ι), z = fromOrbit v p := by
  induction z using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨T,v,u⟩
    induction u using Quotient.inductionOn with
    | _ p => exact ⟨T,v,p,rfl⟩

end Bost.Strict

end

/-! ### `Bost/Strict/Cylinder.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Spec Matrix Cyc
variable [BottData 𝕜]
open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}
namespace Cyl

def left (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (z : I × (I^(N ⊕ B 𝕜))) : I × (I^N) :=
  (z.1,fun i => z.2 (.inl i))

def right (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (z : I × (I^(N ⊕ B 𝕜))) : Euclid (B 𝕜) :=
  expand 1 (fun i => z.2 (.inr i))

omit [Fintype N] in
theorem cont_left : Continuous (left 𝕜 (N := N)) := by unfold left; fun_prop

omit [Fintype N] in
theorem cont_right : Continuous (right 𝕜 (N := N)) := cont_expand continuous_const (by fun_prop)

end Cyl

end Bost.Strict

end

/-! ### `Bost/Strict/Spin.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Spec Matrix Cyc
variable [BottData 𝕜]
open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

/-- The product of a labelled idempotent with the Bott class at the point `v`. -/
def spin (v : Euclid (B 𝕜)) (p : Idems 𝕜 G X ι) : Idems 𝕜 G X (Next 𝕜 ι) :=
  ⟨(fun i => p.val.1 (rootIdx i),tensor p v),
    conjugate_idem (bottMat_idem p.property.1 _) (bottMat_idem base_mul _) _, by
      have hc := ctrl_conjugate (ctrl_bottMat p.property.2 (coord 𝕜 v))
        (ctrl_bottMat (ctrl_base (G := G) (𝕜 := 𝕜) p.val.1) (coord 𝕜 v)) 1
      rintro (i|i) (j|j) g hn <;> exact hc _ _ g hn⟩

theorem spin_cont : Continuous fun z : Euclid (B 𝕜) × Idems 𝕜 G X ι => spin z.1 z.2 := by
  have h := continuous_subtype_val.comp (continuous_snd (X := Euclid (B 𝕜)) (Y := Idems 𝕜 G X ι))
  exact ((continuous_pi fun i => (continuous_apply (rootIdx i)).comp h.fst).prodMk
    (cont_conjugate (continuous_bottMat h.snd ((coord 𝕜).continuous.comp continuous_fst))
      (continuous_bottMat continuous_const ((coord 𝕜).continuous.comp continuous_fst))
      continuous_const)).subtype_mk _

/-! ### `Bost/Strict/Smash.lean` -/

section

variable {A D : Type*} [TopologicalSpace A] [TopologicalSpace D] {a₀ : A} {d₀ : D}
    (f : Euclid (B 𝕜) → A → D)
    (hc : Continuous fun z : Euclid (B 𝕜) × A => f z.1 z.2)
    (hu : ∀ v, f v a₀ = d₀) (ho : ∀ {v}, 1 ≤ ‖v‖ → ∀ x, f v x = d₀)

/-- The loop `(x, y) ↦ f y (p x)` on the product of two cubes. -/
def smash (p : Ω^ N A a₀) : Ω^ (N ⊕ B 𝕜) D d₀ := by
  have hl : Continuous fun x : I^(N ⊕ B 𝕜) => (fun i : N => x (.inl i)) :=
    continuous_pi fun i => continuous_apply _
  have hr : Continuous fun x : I^(N ⊕ B 𝕜) => expand 1 (fun i : B 𝕜 => x (.inr i)) :=
    cont_expand continuous_const (continuous_pi fun i => continuous_apply _)
  refine ⟨⟨fun x => f (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i))),
    hc.comp (hr.prodMk (p.val.continuous.comp hl))⟩,?_⟩
  rintro x ⟨i,hi⟩
  change f (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i))) = _
  cases i with
  | inl i => rw [show p (fun i => x (.inl i)) = a₀ from p.property _ ⟨i,hi⟩,hu]
  | inr i => exact ho (expand_boundary zero_le_one ⟨i,hi⟩) _

omit [Fintype N] in
theorem smash_hom {p q : Ω^ N A a₀} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (smash f hc hu ho p) (smash f hc hu ho q) := by
  obtain ⟨H⟩ := h
  refine post_hom (fun z => f (Cyl.right 𝕜 z) (H (Cyl.left 𝕜 z)))
    (hc.comp (Cyl.cont_right.prodMk (H.continuous.comp Cyl.cont_left))) ?_ ?_ ?_
  · intro x
    exact congrArg (f (Cyl.right 𝕜 (0,x))) (H.apply_zero (fun i => x (.inl i)))
  · intro x
    exact congrArg (f (Cyl.right 𝕜 (1,x))) (H.apply_one (fun i => x (.inl i)))
  · rintro t x ⟨i,hi⟩
    cases i with
    | inl i =>
      have he : H (Cyl.left 𝕜 (t,x)) = a₀ :=
        (H.prop' t (fun k => x (.inl k)) ⟨i,hi⟩).trans (p.property _ ⟨i,hi⟩)
      rw [he,hu]
    | inr i => exact ho (expand_boundary zero_le_one ⟨i,hi⟩) _

end

end Bost.Strict

end

/-! ### `Bost/Strict/Extend.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Spec Matrix Cyc
variable [BottData 𝕜]
open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

omit [DecidableEq ι] [DecidableEq κ] [BottData 𝕜] in
theorem block_continuous {Z : Type*} [TopologicalSpace Z] {y : Z → Idems 𝕜 G X ι}
    {z : Z → Idems 𝕜 G X κ} (hy : Continuous y) (hz : Continuous z) :
    Continuous fun v => block (y v) (z v) := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_pi ?_)
    ((hy.subtype_val.snd.matrix_fromBlocks continuous_const continuous_const hz.subtype_val.snd).matrix_submatrix
      (interleave ι κ) (interleave ι κ))
  intro i
  change Continuous fun v => Sum.elim (y v).val.1 (z v).val.1 (interleave ι κ i)
  cases interleave ι κ i
  · exact (continuous_apply _).comp hy.subtype_val.fst
  · exact (continuous_apply _).comp hz.subtype_val.fst

/-- The reference idempotent with all labels equal to `x`. -/
def idle (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (κ : Type) [Fintype κ]
    [DecidableEq κ] [MulAction G X] (x : X) : Idems 𝕜 G X κ :=
  ⟨(fun _ => x,base κ _),base_mul,ctrl_base _⟩

/-! ### `Bost/Strict/Coefficients.lean` -/

omit [TopologicalSpace X] in
theorem spin_entry {y z : Idems 𝕜 G X ι} (v : Euclid (B 𝕜)) (i j : Slots (Next 𝕜 ι))
    (h : y.val.2 (rootIdx i) (rootIdx j) = z.val.2 (rootIdx i) (rootIdx j)) :
    tensor y v i j = tensor z v i j := by
  let Q := bottMat (base ι (Ell1 G 𝕜)) (coord 𝕜 v)
  have hQ : Diag Prod.fst Q := by
    intro x y he
    simp only [Q,bottMat,Matrix.sub_apply,base_off he,one_apply_ne he,sub_zero,smul_zero,add_zero]
  have hi := (Diag.one _).sub hQ
  have hp : ∀ x y' : Next 𝕜 ι, x.1 = rootIdx i → y'.1 = rootIdx j →
      bottMat y.val.2 (coord 𝕜 v) x y' = bottMat z.val.2 (coord 𝕜 v) x y' := by
    intro x y' hx hy
    simp only [bottMat,Matrix.sub_apply,hx,hy,h]
  unfold tensor
  rw [conjugate_formula _ _ (bottMat_idem base_mul _),conjugate_formula _ _ (bottMat_idem base_mul _)]
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg (· + (1-Q) i j) (hQ.sandwich hQ hp)
  · exact hQ.sandwich hi hp
  · exact hi.sandwich hQ hp
  · exact hi.sandwich hi hp

omit [TopologicalSpace X] in
theorem spin_inactive (p : Idems 𝕜 G X ι) (v : Euclid (B 𝕜)) (i j : Slots (Next 𝕜 ι))
    (h : p.val.2 (rootIdx i) (rootIdx j) = base ι _ (rootIdx i) (rootIdx j)) :
    tensor p v i j = base (Next 𝕜 ι) _ i j := by
  let q : Idems 𝕜 G X ι := ⟨(p.val.1,base ι _),base_mul,ctrl_base _⟩
  exact (spin_entry (z := q) v i j h).trans
    (congrArg (fun a => a i j) (conjugate_self (bottMat_idem base_mul (coord 𝕜 v))))

theorem spin_respects (v : Euclid (B 𝕜)) {p q : Idems 𝕜 G X ι} (h : Equal p q) :
    Equal (spin v p) (spin v q) := by
  refine ⟨Matrix.ext fun i j => spin_entry v i j (by rw [h.1]),?_⟩
  rintro i ⟨j,hj⟩
  refine h.2 (rootIdx i) ⟨rootIdx j,?_⟩
  rcases hj with e|e
  · exact Or.inl fun he => e (spin_inactive p v i j he)
  · exact Or.inr fun he => e (spin_inactive p v j i he)

omit [TopologicalSpace X] [BottData 𝕜] in
theorem used_block {p : Idems 𝕜 G X ι} {q : Idems 𝕜 G X κ} {i : Slots (ι ⊕ κ)}
    (h : Used (block p q).val.2 i) :
    Sum.elim (Used p.val.2) (Used q.val.2) (interleave ι κ i) := by
  obtain ⟨j,hj⟩ := h
  have he (i j : Slots (ι ⊕ κ)) :
      base (ι ⊕ κ) (Ell1 G 𝕜) i j =
      fromBlocks (base ι _) 0 0 (base κ _) (interleave ι κ i) (interleave ι κ j) :=
    congrArg (fun y => y i j) (base_sum (ι := ι) (κ := κ) (Ell1 G 𝕜)).symm
  rw [he,he] at hj
  change fromBlocks p.val.2 0 0 q.val.2 (interleave ι κ i) (interleave ι κ j) ≠ _ ∨
    fromBlocks p.val.2 0 0 q.val.2 (interleave ι κ j) (interleave ι κ i) ≠ _ at hj
  cases hi : interleave ι κ i <;> cases hk : interleave ι κ j <;> rw [hi,hk] at hj
  · exact ⟨_,hj⟩
  · simp at hj
  · simp at hj
  · exact ⟨_,hj⟩

omit [TopologicalSpace X] [BottData 𝕜] in
theorem block_respects {p p' : Idems 𝕜 G X ι} {q q' : Idems 𝕜 G X κ}
    (h : Equal p p') (k : Equal q q') : Equal (block p q) (block p' q') := by
  constructor
  · exact congrArg₂ (fun a b => (fromBlocks a 0 0 b).submatrix (interleave ι κ) (interleave ι κ))
      h.1 k.1
  intro i hi
  have hu := used_block hi
  change Sum.elim p.val.1 q.val.1 (interleave ι κ i) =
    Sum.elim p'.val.1 q'.val.1 (interleave ι κ i)
  cases e : interleave ι κ i <;> rw [e] at hu
  · exact h.2 _ hu
  · exact k.2 _ hu

/-- The product of a reduced idempotent with the Bott class at the point `v`. -/
def spinR (v : Euclid (B 𝕜)) : Reduced 𝕜 G X ι → Reduced 𝕜 G X (Next 𝕜 ι) :=
  Quotient.map (spin v) fun _ _ => spin_respects v

/-- The block sum of a reduced idempotent with the reference idempotent of index set `κ`. -/
def extendRR (κ : Type) [Fintype κ] [DecidableEq κ] (x : X) :
    Reduced 𝕜 G X ι → Reduced 𝕜 G X (ι ⊕ κ) :=
  Quotient.map (fun p => block p (idle 𝕜 G κ x)) fun _ _ h =>
    block_respects h ⟨rfl,fun _ _ => rfl⟩

/-! ### `Bost/Strict/Natural.lean` -/

theorem spinR_cont : Continuous fun z : Euclid (B 𝕜) × Reduced 𝕜 G X ι => spinR z.1 z.2 := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact cont_reduce.comp spin_cont

omit [BottData 𝕜] in
theorem extendRR_cont (x : X) :
    Continuous (extendRR (𝕜 := 𝕜) (G := G) (ι := ι) κ x) := by
  apply continuous_quot_lift
  exact cont_reduce.comp (block_continuous continuous_id continuous_const)

variable {D : Type*} [TopologicalSpace D] [MulAction G D]
variable (f : X → D) (hf : ∀ (g : G) x, f (g • x) = g • f x)

include hf

theorem spinR_map (v : Euclid (B 𝕜)) (p : Reduced 𝕜 G X ι) :
    map f hf (spinR v p) = spinR v (map f hf p) := by
  induction p using Quotient.inductionOn with | _ p =>
    exact congrArg reduce (show push f hf (spin v p) = spin v (push f hf p) from Subtype.ext rfl)

omit [TopologicalSpace X] [DecidableEq ι] [DecidableEq κ] [BottData 𝕜] [TopologicalSpace D] in
theorem push_block_eq (p : Idems 𝕜 G X ι) (q : Idems 𝕜 G X κ) :
    push f hf (block p q) = block (push f hf p) (push f hf q) := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
  rcases i with (i|i)|(i|i) <;> rfl

omit [TopologicalSpace X] [BottData 𝕜] [TopologicalSpace D] in
theorem extendRR_map (x : X) (y : D) (p : Reduced 𝕜 G X ι) :
    map f hf (extendRR κ x p) = extendRR κ y (map f hf p) := by
  induction p using Quotient.inductionOn with | _ p =>
    change reduce (push f hf (block p (idle 𝕜 G κ x))) = reduce (block (push f hf p) (idle 𝕜 G κ y))
    rw [push_block_eq]
    exact reduce_eq.mpr (block_respects ⟨rfl,fun _ _ => rfl⟩ ⟨rfl,fun i hi => (used_base i hi).elim⟩)

end Bost.Strict

end

/-! ### `Bost/Strict/Cell.lean` -/

noncomputable section
open scoped unitInterval Topology
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
open Spec Matrix Cyc
variable [BottData 𝕜]
open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}
variable {T U : Orbit G}

/-- The point of the balanced product given by `v : T → X` and an idempotent over `T`. -/
def cell (v : Weight T X) (p : Reduced 𝕜 G T.T ι) : Coend 𝕜 G X ι :=
  Quot.mk _ ⟨T,v,p⟩

omit [TopologicalSpace X] [BottData 𝕜] in
theorem cell_bal (a : Arrow T U) (v : Weight U X) (p : Reduced 𝕜 G T.T ι) :
    cell (pull a v) p = cell v (map a.val a.property p) := Quot.sound (Rel.bal a v p)

end Bost.Strict

end

/-! ### `Bost/Coeff/Sphere.lean` -/

noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}
open Spec Matrix Strict
open scoped unitInterval
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open ContinuousMap
open scoped Topology.Homotopy
variable [TopologicalSpace T] [BottData 𝕜] {N : Type} [Fintype N] {j : ℤ}

/-- The base point of the space of reduced idempotents. -/
def baseR (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] {T : Type*} [MulAction G T] [TopologicalSpace T] (o : T)
    (ι : Type) [Fintype ι] [DecidableEq ι] : Reduced 𝕜 G T ι := reduce (idle 𝕜 G ι o)

omit [BottData 𝕜] in
theorem right_base : extendRR κ o (baseR 𝕜 G o ι) = baseR 𝕜 G o (ι ⊕ κ) :=
  base_eq (base_sum (Ell1 G 𝕜)) rfl

theorem spin_base (v : Euclid (B 𝕜)) :
    spinR v (baseR 𝕜 G o ι) = baseR 𝕜 G o (Next 𝕜 ι) :=
  base_eq (conjugate_self (Cyc.bottMat_idem base_mul (coord 𝕜 v))) rfl

theorem spin_outer {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (x : Reduced 𝕜 G T ι) :
    spinR v x = baseR 𝕜 G o (Next 𝕜 ι) := by
  induction x using Quotient.inductionOn with
  | _ y => exact base_eq (tensor_outer y (v := v) (by linarith)) rfl

section

open GenLoop
variable {U U' : Type*} [TopologicalSpace U] [TopologicalSpace U'] {u : U} {v : U'}
  [DecidableEq N] [Nonempty N]

def mkPi (p : Ω^ N U u) : HomotopyGroup N U u := Quotient.mk _ p

omit [Fintype N] in
theorem onPi_mul (f : U → U') (hf : Continuous f) (e : f u = v)
    (p q : HomotopyGroup N U u) :
    onPi N f hf e (p*q) = onPi N f hf e p * onPi N f hf e q := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      let i := Classical.arbitrary N
      have h : mkPi p * mkPi q = mkPi (transAt i q p) := HomotopyGroup.mul_spec (i := i)
      change onPi N f hf e (mkPi p * mkPi q) = mkPi (post f hf e p) * mkPi (post f hf e q)
      have h' : mkPi (post f hf e p) * mkPi (post f hf e q) =
          mkPi (transAt i (post f hf e q) (post f hf e p)) := HomotopyGroup.mul_spec (i := i)
      rw [h,h']
      change mkPi (post f hf e (transAt i q p)) = _
      apply congrArg mkPi
      apply GenLoop.ext
      intro x
      change f (transAt i q p x) = _
      simp only [transAt,GenLoop.coe_copy]
      split <;> rfl

end

end Bost.Coeff

end
