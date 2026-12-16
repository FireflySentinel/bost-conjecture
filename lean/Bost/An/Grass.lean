import Mathlib

/-!
# The Grassmann algebra on generators indexed by `ℤ`

`Gr A` is the algebra of formal sums `∑ f_I dv_I` over finite `I ⊂ ℤ`, with coefficients in a ring `A`
placed on the generators in increasing order; no finiteness of the support is required.

* `Gr.instRing`: the ring structure; `Gr.bar` the parity automorphism, `Gr.mapHom` change of coefficients;
* `Gr.even_commute`, `Gr.odd_mul`: graded commutativity for forms with central coefficients;
* `Gr.oneForm`, `Gr.twoForm`, `Gr.dv` and their products;
* `Gr.Reidx`, `Gr.push`: the ring homomorphism `dv_j ↦ dv_{π j}` of a monotone map `π` with finite fibres;
* `Gr.pd`, `Gr.CD`, `Gr.d`: partial derivatives, smoothness in finitely many variables, and the exterior
  derivative of functions `(ℤ → ℝ) → Gr A`: `d_mul`, `d_d`, `d_pull`.
-/

open scoped BigOperators

noncomputable section

namespace Bost.An

/-- Formal Grassmann elements with coefficients in `A`: `f I` is the coefficient of `dv_I`. -/
structure Gr (A : Type*) where
  coeff : Finset ℤ → A

namespace Gr
variable {A : Type*}

instance : CoeFun (Gr A) fun _ => Finset ℤ → A := ⟨coeff⟩

@[simp] theorem mk_apply (c : Finset ℤ → A) (I : Finset ℤ) : (⟨c⟩ : Gr A) I = c I := rfl

@[ext] theorem ext {f g : Gr A} (h : ∀ I, f I = g I) : f = g := by
  cases f; cases g; congr; exact funext h

theorem coeff_injective : Function.Injective (coeff : Gr A → Finset ℤ → A) :=
  fun _ _ h => ext fun I => congrFun h I

section AddCommGroup
variable [AddCommGroup A]

instance : Zero (Gr A) := ⟨⟨0⟩⟩
instance : Add (Gr A) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
instance : Neg (Gr A) := ⟨fun f => ⟨-f.coeff⟩⟩
instance : Sub (Gr A) := ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩
instance {𝕜 : Type*} [SMul 𝕜 A] : SMul 𝕜 (Gr A) := ⟨fun c f => ⟨c • f.coeff⟩⟩

instance : AddCommGroup (Gr A) :=
  coeff_injective.addCommGroup coeff rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The coefficients as an additive homomorphism. -/
def coeffHom : Gr A →+ (Finset ℤ → A) := ⟨⟨coeff, rfl⟩, fun _ _ => rfl⟩

instance {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 A] : Module 𝕜 (Gr A) :=
  coeff_injective.module 𝕜 coeffHom fun _ _ => rfl

@[simp] theorem zero_apply (I : Finset ℤ) : (0 : Gr A) I = 0 := rfl
@[simp] theorem add_apply (f g : Gr A) (I : Finset ℤ) : (f + g) I = f I + g I := rfl
@[simp] theorem neg_apply (f : Gr A) (I : Finset ℤ) : (-f) I = -f I := rfl
@[simp] theorem sub_apply (f g : Gr A) (I : Finset ℤ) : (f - g) I = f I - g I := rfl
omit [AddCommGroup A] in
@[simp] theorem smul_apply {𝕜 : Type*} [SMul 𝕜 A] (c : 𝕜) (f : Gr A) (I : Finset ℤ) :
    (c • f) I = c • f I := rfl

/-- The coefficient of `dv_I`. -/
def coeffAt (I : Finset ℤ) : Gr A →+ A where
  toFun f := f I
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Gr A) (I : Finset ℤ) :
    (∑ i ∈ s, f i) I = ∑ i ∈ s, f i I := map_sum (coeffAt I) f s
end AddCommGroup

/-- The number of inversions between `J` and `K`. -/
def inv (J K : Finset ℤ) : ℕ := ((J ×ˢ K).filter fun p => p.2 < p.1).card

theorem inv_eq_sum (J K : Finset ℤ) : inv J K = ∑ j ∈ J, ∑ k ∈ K, if k < j then 1 else 0 := by
  rw [inv, Finset.card_filter, Finset.sum_product]

@[simp] theorem inv_empty_left (K : Finset ℤ) : inv ∅ K = 0 := by simp [inv]
@[simp] theorem inv_empty_right (K : Finset ℤ) : inv K ∅ = 0 := by simp [inv]

theorem inv_union_left {J J' : Finset ℤ} (h : Disjoint J J') (K : Finset ℤ) :
    inv (J ∪ J') K = inv J K + inv J' K := by
  simp only [inv_eq_sum, Finset.sum_union h]

theorem inv_union_right {K K' : Finset ℤ} (h : Disjoint K K') (J : Finset ℤ) :
    inv J (K ∪ K') = inv J K + inv J K' := by
  simp only [inv_eq_sum, Finset.sum_union h, Finset.sum_add_distrib]

theorem inv_add_inv {J K : Finset ℤ} (h : Disjoint J K) : inv J K + inv K J = J.card * K.card := by
  rw [inv_eq_sum, inv_eq_sum K J, Finset.sum_comm (s := K) (t := J), ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_add_distrib, one_mul, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun k hk => ?_
  have : j ≠ k := fun e => Finset.disjoint_left.1 h hj (e ▸ hk)
  rcases lt_or_gt_of_ne this with h | h
  · simp [h, h.le]
  · simp [h, h.le]

theorem inv_singleton_left (i : ℤ) (K : Finset ℤ) : inv {i} K = (K.filter (· < i)).card := by
  rw [inv_eq_sum, Finset.sum_singleton, Finset.card_filter]

theorem inv_singleton_right (i : ℤ) (K : Finset ℤ) : inv K {i} = (K.filter (i < ·)).card := by
  simp only [inv_eq_sum, Finset.sum_singleton, Finset.card_filter]

/-- A monotone map that is injective on `J ∪ K` keeps the number of inversions. -/
theorem inv_image {π : ℤ → ℤ} (hπ : Monotone π) {J K : Finset ℤ} (h : Disjoint J K)
    (hi : Set.InjOn π (J ∪ K : Finset ℤ)) : inv (J.image π) (K.image π) = inv J K := by
  have hJ : Set.InjOn π J := hi.mono (by simp)
  have hK : Set.InjOn π K := hi.mono (by simp)
  rw [inv_eq_sum, inv_eq_sum, Finset.sum_image hJ]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_image hK]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hne : k ≠ j := fun e => Finset.disjoint_left.1 h hj (e ▸ hk)
  have : π k < π j ↔ k < j := by
    constructor
    · intro hlt
      by_contra hle
      exact absurd (hπ (not_lt.1 hle)) (not_le.2 hlt)
    · intro hlt
      refine lt_of_le_of_ne (hπ hlt.le) fun e => hne (hi ?_ ?_ e)
      · simp [hk]
      · simp [hj]
  simp only [this]

section Ring
variable [Ring A]

instance : Mul (Gr A) where
  mul f g := ⟨fun I => ∑ J ∈ I.powerset, (-1 : ℤ) ^ inv J (I \ J) • (f J * g (I \ J))⟩

theorem mul_apply (f g : Gr A) (I : Finset ℤ) :
    (f * g) I = ∑ J ∈ I.powerset, (-1 : ℤ) ^ inv J (I \ J) • (f J * g (I \ J)) := rfl

instance : One (Gr A) where
  one := ⟨fun I => if I = ∅ then 1 else 0⟩

theorem one_apply (I : Finset ℤ) : (1 : Gr A) I = if I = ∅ then 1 else 0 := rfl

/-- The scalar `a` as an element of degree zero. -/
def scalar (a : A) : Gr A := ⟨fun I => if I = ∅ then a else 0⟩

theorem scalar_apply (a : A) (I : Finset ℤ) : scalar a I = if I = ∅ then a else 0 := rfl

theorem scalar_mul_apply (a : A) (f : Gr A) (I : Finset ℤ) : (scalar a * f) I = a * f I := by
  rw [mul_apply, Finset.sum_eq_single ∅]
  · simp [scalar_apply]
  · intro J _ hJ; simp [scalar_apply, hJ]
  · simp

theorem mul_scalar_apply (a : A) (f : Gr A) (I : Finset ℤ) : (f * scalar a) I = f I * a := by
  rw [mul_apply, Finset.sum_eq_single I]
  · simp [scalar_apply]
  · intro J hJ hne
    have : I \ J ≠ ∅ := fun h => hne (Finset.Subset.antisymm (Finset.mem_powerset.1 hJ)
      (Finset.sdiff_eq_empty_iff_subset.1 h))
    simp [scalar_apply, this]
  · simp

theorem one_eq_scalar : (1 : Gr A) = scalar 1 := rfl

/-- Multiplication at `I` only sees the coefficients at the subsets of `I`. -/
theorem mul_congr {f f' g g' : Gr A} {I : Finset ℤ} (hf : ∀ J ⊆ I, f J = f' J)
    (hg : ∀ J ⊆ I, g J = g' J) : (f * g) I = (f' * g') I := by
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [hf J (Finset.mem_powerset.1 hJ), hg _ Finset.sdiff_subset]

protected theorem mul_assoc (f g h : Gr A) : f * g * h = f * (g * h) := by
  ext I
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun x _ => ⟨x.1 ∪ x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨K, J⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx ⊢
    exact ⟨hx.2.trans hx.1, Finset.sdiff_subset_sdiff hx.1 subset_rfl⟩
  · rintro ⟨J, L⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx ⊢
    exact ⟨Finset.union_subset hx.1 (hx.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨K, J⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    simp [Finset.union_sdiff_of_subset hx.2]
  · rintro ⟨J, L⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    have : Disjoint J L := (Finset.sdiff_disjoint.mono_left hx.2).symm
    simp [Finset.union_sdiff_cancel_left this]
  · rintro ⟨K, J⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    obtain ⟨hK, hJ⟩ := hx
    have h1 : (I \ J) \ (K \ J) = I \ K := by
      ext i; simp only [Finset.mem_sdiff]; constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, fun h => c ⟨h, b⟩⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, fun h => b (hJ h)⟩, fun h => b h.1⟩
    have h2 : inv K (I \ K) = inv J (I \ K) + inv (K \ J) (I \ K) := by
      have := inv_union_left (Finset.disjoint_sdiff (s := J) (t := K)) (I \ K)
      rwa [Finset.union_sdiff_of_subset hJ] at this
    have h3 : inv J (I \ J) = inv J (K \ J) + inv J (I \ K) := by
      have : I \ J = K \ J ∪ I \ K := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
        · rintro ⟨a, b⟩
          by_cases h : i ∈ K
          · exact Or.inl ⟨h, b⟩
          · exact Or.inr ⟨a, h⟩
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact ⟨hK a, b⟩
          · exact ⟨a, fun h => b (hJ h)⟩
      rw [this]
      refine inv_union_right ?_ _
      exact (Finset.disjoint_sdiff (s := K) (t := I)).mono_left Finset.sdiff_subset
    simp only [h1, h2, h3, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, mul_assoc]
    congr 2
    ring

instance instRing : Ring (Gr A) :=
  { (inferInstance : AddCommGroup (Gr A)) with
    mul := (· * ·)
    one := 1
    mul_assoc := Gr.mul_assoc
    one_mul := fun f => by ext I; rw [one_eq_scalar, scalar_mul_apply, one_mul]
    mul_one := fun f => by ext I; rw [one_eq_scalar, mul_scalar_apply, mul_one]
    left_distrib := fun f g h => by
      ext I; simp only [mul_apply, add_apply, mul_add, smul_add, Finset.sum_add_distrib]
    right_distrib := fun f g h => by
      ext I; simp only [mul_apply, add_apply, add_mul, smul_add, Finset.sum_add_distrib]
    zero_mul := fun f => by ext I; simp [mul_apply]
    mul_zero := fun f => by ext I; simp [mul_apply] }

instance {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass ℤ 𝕜 A] :
    IsScalarTower 𝕜 (Gr A) (Gr A) where
  smul_assoc c f g := by
    ext I
    simp only [smul_eq_mul, mul_apply, smul_apply, Finset.smul_sum, smul_mul_assoc]
    exact Finset.sum_congr rfl fun J _ => smul_comm _ _ _

instance {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 A] [SMulCommClass 𝕜 A A] [SMulCommClass ℤ 𝕜 A] :
    SMulCommClass 𝕜 (Gr A) (Gr A) where
  smul_comm c f g := by
    ext I
    simp only [smul_eq_mul, mul_apply, smul_apply, Finset.smul_sum, mul_smul_comm]
    exact Finset.sum_congr rfl fun J _ => smul_comm _ _ _

instance instAlgebra {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 A] : Algebra 𝕜 (Gr A) :=
  Algebra.ofModule (fun c f g => smul_mul_assoc c f g) (fun c f g => mul_smul_comm c f g)

/-- Scalars as a ring homomorphism. -/
def scalarHom : A →+* Gr A where
  toFun := scalar
  map_zero' := by ext I; simp [scalar_apply]
  map_one' := rfl
  map_add' a b := by ext I; simp only [scalar_apply, add_apply]; split_ifs <;> simp
  map_mul' a b := by ext I; rw [scalar_mul_apply]; simp only [scalar_apply]; split_ifs <;> simp

@[simp] theorem scalarHom_apply (a : A) : scalarHom a = scalar a := rfl

theorem scalar_commute {a : A} (ha : ∀ b, Commute a b) (f : Gr A) : Commute (scalar a) f := by
  ext I; rw [scalar_mul_apply, mul_scalar_apply, ha]

theorem smul_eq_scalar_mul {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 A] (c : 𝕜) (f : Gr A) :
    c • f = scalar (algebraMap 𝕜 A c) * f := by
  ext I; rw [scalar_mul_apply, smul_apply, Algebra.smul_def]

/-! ### Parity -/

/-- The underlying function of `bar`. -/
def barFun (f : Gr A) : Gr A := ⟨fun I => (-1 : ℤ) ^ I.card • f I⟩

theorem barFun_apply (f : Gr A) (I : Finset ℤ) : barFun f I = (-1 : ℤ) ^ I.card • f I := rfl

/-- The parity automorphism `dv_I ↦ (-1)^|I| dv_I`. -/
def bar : Gr A →+* Gr A where
  toFun := barFun
  map_zero' := by ext I; rw [barFun_apply]; simp
  map_one' := by
    ext I; rw [barFun_apply, one_apply]; split_ifs with h <;> simp [h]
  map_add' f g := by ext I; simp only [barFun_apply, add_apply, smul_add]
  map_mul' f g := by
    ext I
    rw [barFun_apply, mul_apply, mul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hJ)
    simp only [barFun_apply, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
    congr 2
    omega

theorem bar_apply (f : Gr A) (I : Finset ℤ) : bar f I = (-1 : ℤ) ^ I.card • f I := rfl

@[simp] theorem bar_bar (f : Gr A) : bar (bar f) = f := by
  ext I; rw [bar_apply, bar_apply, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]

/-- All coefficients are central. -/
def Central (f : Gr A) : Prop := ∀ I a, Commute (f I) a

theorem Central.of_comm {A : Type*} [CommRing A] (f : Gr A) : Central f := fun _ _ => Commute.all _ _

theorem mul_comm_aux {f : Gr A} (hf : Central f) (g : Gr A) (I : Finset ℤ) :
    (f * g) I = ∑ J ∈ I.powerset, (-1 : ℤ) ^ inv (I \ J) J • (g J * f (I \ J)) := by
  rw [mul_apply]
  refine Finset.sum_nbij' (fun J => I \ J) (fun J => I \ J) ?_ ?_ ?_ ?_ ?_
  · intro J _; simp
  · intro J _; simp
  · intro J hJ; simpa using Finset.mem_powerset.1 hJ
  · intro J hJ; simpa using Finset.mem_powerset.1 hJ
  · intro J hJ
    have : I \ (I \ J) = J := by simpa using Finset.mem_powerset.1 hJ
    rw [this, (hf J _).eq]

/-- Forms of even degree with central coefficients are central. -/
theorem even_commute {f : Gr A} (hf : Central f) (he : bar f = f) (g : Gr A) : Commute f g := by
  ext I
  rw [mul_comm_aux hf, mul_apply]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hc := inv_add_inv (Finset.disjoint_sdiff (s := J) (t := I))
  have h2 : f (I \ J) = (-1 : ℤ) ^ (I \ J).card • f (I \ J) := by
    conv_lhs => rw [← he, bar_apply]
  rcases Nat.even_or_odd (I \ J).card with h | h
  · have : Even (inv J (I \ J) + inv (I \ J) J) := by rw [hc]; exact h.mul_left _
    rw [show (-1 : ℤ) ^ inv (I \ J) J = (-1) ^ inv J (I \ J) from ?_]
    rw [Nat.even_add] at this
    by_cases h' : Even (inv J (I \ J))
    · rw [h'.neg_one_pow, (this.1 h').neg_one_pow]
    · rw [(Nat.not_even_iff_odd.1 h').neg_one_pow,
        (Nat.not_even_iff_odd.1 (fun h => h' (this.2 h))).neg_one_pow]
  · rcases Nat.even_or_odd (inv J (I \ J)) with h3 | h3 <;>
      rcases Nat.even_or_odd (inv (I \ J) J) with h4 | h4
    · rw [h3.neg_one_pow, h4.neg_one_pow]
    all_goals
      rw [h.neg_one_pow, neg_smul, one_smul] at h2
      simp only [h3.neg_one_pow, h4.neg_one_pow, neg_smul, one_smul]
      try rw [← mul_neg, ← h2]
      try rw [neg_neg]

/-- Forms of odd degree with central coefficients anticommute with forms of odd degree. -/
theorem odd_mul {f : Gr A} (hf : Central f) (ho : bar f = -f) (g : Gr A) : f * g = bar g * f := by
  ext I
  rw [mul_comm_aux hf, mul_apply]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hc := inv_add_inv (Finset.disjoint_sdiff (s := J) (t := I))
  have h2 : -f (I \ J) = (-1 : ℤ) ^ (I \ J).card • f (I \ J) := by
    rw [← bar_apply, ho, neg_apply]
  rw [bar_apply]
  rcases Nat.even_or_odd (I \ J).card with h | h
  · rw [h.neg_one_pow, one_smul] at h2
    rcases Nat.even_or_odd (inv J (I \ J)) with h3 | h3 <;>
      rcases Nat.even_or_odd (inv (I \ J) J) with h4 | h4 <;>
      rcases Nat.even_or_odd J.card with h5 | h5 <;>
      simp only [h3.neg_one_pow, h4.neg_one_pow, h5.neg_one_pow, neg_smul, one_smul, neg_mul] <;>
      simp only [← mul_neg, h2]
  · rw [smul_mul_assoc, smul_smul, ← pow_add]
    congr 1
    have : Even (inv J (I \ J) + inv (I \ J) J + J.card) := by
      rw [hc]
      rw [show J.card * (I \ J).card + J.card = J.card * ((I \ J).card + 1) by ring]
      exact (Odd.add_one h).mul_left _
    rcases Nat.even_or_odd (inv (I \ J) J) with h4 | h4
    · rw [h4.neg_one_pow, Even.neg_one_pow]
      have h' : Even (inv J (I \ J) + J.card + inv (I \ J) J) := by convert this using 1; ring
      exact (Nat.even_add.1 h').2 h4
    · rw [h4.neg_one_pow, Odd.neg_one_pow]
      have h' : Even (inv J (I \ J) + J.card + inv (I \ J) J) := by convert this using 1; ring
      exact Nat.not_even_iff_odd.1 fun h => Nat.not_even_iff_odd.2 h4 ((Nat.even_add.1 h').1 h)

theorem odd_sq [IsAddTorsionFree A] {f : Gr A} (hf : Central f) (ho : bar f = -f) : f * f = 0 := by
  have h : f * f = -(f * f) := by
    conv_lhs => rw [odd_mul hf ho, ho, neg_mul]
  ext I
  have h1 : (f * f) I = -(f * f) I := congrArg (fun f : Gr A => f I) h
  exact self_eq_neg.1 h1

/-! ### Change of coefficients -/

/-- The underlying function of `mapHom`. -/
def mapFun {B : Type*} [Ring B] (φ : A →+* B) (f : Gr A) : Gr B := ⟨fun I => φ (f I)⟩

theorem mapFun_apply {B : Type*} [Ring B] (φ : A →+* B) (f : Gr A) (I : Finset ℤ) :
    mapFun φ f I = φ (f I) := rfl

/-- Change of coefficients. -/
def mapHom {B : Type*} [Ring B] (φ : A →+* B) : Gr A →+* Gr B where
  toFun := mapFun φ
  map_zero' := by ext I; simp [mapFun_apply]
  map_one' := by ext I; simp only [mapFun_apply, one_apply]; split_ifs <;> simp
  map_add' f g := by ext I; simp [mapFun_apply]
  map_mul' f g := by ext I; simp only [mapFun_apply, mul_apply, map_sum, map_zsmul, map_mul]

@[simp] theorem mapHom_apply {B : Type*} [Ring B] (φ : A →+* B) (f : Gr A) (I : Finset ℤ) :
    mapHom φ f I = φ (f I) := rfl

theorem bar_mapHom {B : Type*} [Ring B] (φ : A →+* B) (f : Gr A) :
    bar (mapHom φ f) = mapHom φ (bar f) := by
  ext I; simp only [bar_apply, mapHom_apply, map_zsmul]

theorem central_mapHom {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 A] (f : Gr 𝕜) :
    Central (mapHom (algebraMap 𝕜 A) f) := fun I a => Algebra.commutes (f I) a

end Ring

/-! ### One-forms and two-forms -/

section Forms
variable [Ring A]

/-- The generator `dv_i`. -/
def dv (i : ℤ) : Gr A := ⟨fun I => if I = {i} then 1 else 0⟩

theorem dv_apply (i : ℤ) (I : Finset ℤ) : (dv i : Gr A) I = if I = {i} then 1 else 0 := rfl

theorem dv_mul_apply (i : ℤ) (f : Gr A) (I : Finset ℤ) :
    (dv i * f : Gr A) I = if i ∈ I then (-1 : ℤ) ^ (I.filter (· < i)).card • f (I.erase i) else 0 := by
  rw [mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single {i}]
    · rw [dv_apply, ite_eq_left rfl, one_mul, inv_singleton_left, Finset.sdiff_singleton_eq_erase]
      congr 3
      ext j; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
    · intro J _ hJ; rw [dv_apply, ite_eq_right hJ]; simp
    · intro h'; exact absurd (by simpa using h) h'
  · refine Finset.sum_eq_zero fun J hJ => ?_
    have : J ≠ {i} := by rintro rfl; exact h (by simpa using hJ)
    rw [dv_apply, ite_eq_right this]; simp

theorem mul_dv_apply (i : ℤ) (f : Gr A) (I : Finset ℤ) :
    (f * dv i : Gr A) I = if i ∈ I then (-1 : ℤ) ^ (I.filter (i < ·)).card • f (I.erase i) else 0 := by
  rw [mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (I.erase i)]
    · have : I \ I.erase i = {i} := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨a, b⟩; by_contra hne; exact b ⟨hne, a⟩
        · rintro rfl; exact ⟨h, fun h => h.1 rfl⟩
      rw [this, dv_apply, ite_eq_left rfl, mul_one, inv_singleton_right]
      congr 3
      ext j; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
    · intro J hJ hne
      have : I \ J ≠ {i} := by
        intro e
        apply hne
        ext j
        have h1 : j ∈ I \ J ↔ j = i := by rw [e]; simp
        have h2 := Finset.mem_powerset.1 hJ
        simp only [Finset.mem_sdiff] at h1
        simp only [Finset.mem_erase]
        constructor
        · intro hj; exact ⟨fun e => (h1.2 e).2 hj, h2 hj⟩
        · rintro ⟨a, b⟩; by_contra hj; exact a (h1.1 ⟨b, hj⟩)
      rw [dv_apply, ite_eq_right this]; simp
    · intro h'; exact absurd (by simp [Finset.erase_subset]) h'
  · refine Finset.sum_eq_zero fun J hJ => ?_
    have : I \ J ≠ {i} := by
      intro e; have : i ∈ I \ J := by rw [e]; simp
      exact h (Finset.mem_sdiff.1 this).1
    rw [dv_apply, ite_eq_right this]; simp

theorem central_dv (i : ℤ) : Central (dv i : Gr A) := by
  intro I a; rw [dv_apply]; split_ifs
  · exact Commute.one_left a
  · exact Commute.zero_left a

@[simp] theorem bar_dv (i : ℤ) : bar (dv i : Gr A) = -dv i := by
  ext I; rw [bar_apply, neg_apply, dv_apply]; split_ifs with h <;> simp [h]

theorem dv_mul (i : ℤ) (f : Gr A) : dv i * f = bar f * dv i := odd_mul (central_dv i) (bar_dv i) f

theorem bar_mul_dv (i : ℤ) (f : Gr A) : bar f * dv i = dv i * f := (dv_mul i f).symm

@[simp] theorem dv_mul_self (i : ℤ) : (dv i : Gr A) * dv i = 0 := by
  ext I; rw [dv_mul_apply]
  split_ifs with h
  · have : I.erase i ≠ {i} := fun e => by
      have : i ∈ I.erase i := by rw [e]; simp
      simp at this
    rw [dv_apply, ite_eq_right this]; simp
  · rfl

theorem dv_mul_dv (i j : ℤ) : (dv i : Gr A) * dv j = -(dv j * dv i) := by
  rw [dv_mul, bar_dv, neg_mul]

theorem scalar_commute_dv (a : A) (i : ℤ) : Commute (scalar a) (dv i) := by
  ext I; rw [scalar_mul_apply, mul_scalar_apply, (central_dv i I a).eq]

theorem dv_mul_dv_apply {i j : ℤ} (h : i < j) (I : Finset ℤ) :
    (dv i * dv j : Gr A) I = if I = {i, j} then 1 else 0 := by
  rw [dv_mul_apply]
  by_cases hI : I = {i, j}
  · have h1 : i ∈ I := by simp [hI]
    have h2 : I.erase i = {j} := by
      ext k; simp only [hI, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, b | b⟩
        · exact absurd b a
        · exact b
      · rintro rfl; exact ⟨h.ne', Or.inr rfl⟩
    have h3 : I.filter (· < i) = ∅ := by
      ext k; simp only [hI, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hk⟩
      · exact lt_irrefl _ hk
      · exact lt_asymm h hk
    rw [ite_eq_left h1, ite_eq_left hI, h2, h3, dv_apply, ite_eq_left rfl]; simp
  · rw [ite_eq_right hI]
    split_ifs with h1
    · have : I.erase i ≠ {j} := fun e => hI (by rw [← Finset.insert_erase h1, e])
      rw [dv_apply, ite_eq_right this, smul_zero]
    · rfl

/-- `∑ c_i dv_i`. -/
def oneForm (c : ℤ → A) : Gr A := ⟨fun I => ∑ i ∈ I, if I = {i} then c i else 0⟩

/-- `∑_{i<j} M i j dv_i dv_j`. -/
def twoForm (M : ℤ → ℤ → A) : Gr A :=
  ⟨fun I => ∑ i ∈ I, ∑ j ∈ I, if i < j ∧ I = {i, j} then M i j else 0⟩

theorem oneForm_apply (c : ℤ → A) (I : Finset ℤ) :
    oneForm c I = ∑ i ∈ I, if I = {i} then c i else 0 := rfl

theorem twoForm_apply (M : ℤ → ℤ → A) (I : Finset ℤ) :
    twoForm M I = ∑ i ∈ I, ∑ j ∈ I, if i < j ∧ I = {i, j} then M i j else 0 := rfl

/-- `oneForm c` is the sum of the `c_i dv_i`; at `I` only the terms with `i ∈ I` contribute. -/
theorem oneForm_eq_sum (c : ℤ → A) {I S : Finset ℤ} (h : I ⊆ S) :
    oneForm c I = (∑ i ∈ S, scalar (c i) * dv i : Gr A) I := by
  rw [sum_apply, oneForm, ← Finset.sum_subset h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [scalar_mul_apply, dv_apply]; split_ifs <;> simp
  · intro i _ hi
    have : I ≠ {i} := by rintro rfl; simp at hi
    rw [scalar_mul_apply, dv_apply, ite_eq_right this, mul_zero]

@[simp] theorem oneForm_singleton (c : ℤ → A) (i : ℤ) : oneForm c {i} = c i := by
  simp [oneForm]

theorem oneForm_of_card_ne (c : ℤ → A) {I : Finset ℤ} (h : I.card ≠ 1) : oneForm c I = 0 := by
  refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
  rintro rfl; simp at h

/-- `twoForm M` is the sum of the `M_ij dv_i dv_j`, `i < j`. -/
theorem twoForm_eq_sum (M : ℤ → ℤ → A) {I S : Finset ℤ} (h : I ⊆ S) :
    twoForm M I =
      (∑ i ∈ S, ∑ j ∈ S, if i < j then scalar (M i j) * (dv i * dv j) else 0 : Gr A) I := by
  have key : ∀ i j, (if i < j then scalar (M i j) * (dv i * dv j) else 0 : Gr A) I =
      if i < j ∧ I = {i, j} then M i j else 0 := by
    intro i j
    by_cases hij : i < j
    · rw [ite_eq_left hij, scalar_mul_apply, dv_mul_dv_apply hij]
      by_cases hI : I = {i, j} <;> simp [hij, hI]
    · simp [hij]
  simp only [sum_apply, key, twoForm]
  rw [← Finset.sum_subset h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_subset h fun j _ hj => ite_eq_right ?_
    rintro ⟨_, rfl⟩; simp at hj
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
    rintro ⟨_, rfl⟩; simp at hi

theorem twoForm_pair (M : ℤ → ℤ → A) {i j : ℤ} (h : i < j) : twoForm M {i, j} = M i j := by
  have h1 : ∀ a ∈ ({i, j} : Finset ℤ), ∀ b ∈ ({i, j} : Finset ℤ),
      (if a < b ∧ ({i, j} : Finset ℤ) = {a, b} then M a b else 0) =
        if a = i ∧ b = j then M i j else 0 := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [h.ne]
    · simp [h]
    · simp [h.ne', not_lt.2 h.le]
    · simp [h.ne']
  rw [twoForm, mk_apply, Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb]
  simp [Finset.sum_pair h.ne, h.ne, h.ne']

theorem twoForm_of_card_ne (M : ℤ → ℤ → A) {I : Finset ℤ} (h : I.card ≠ 2) : twoForm M I = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right ?_
  rintro ⟨hij, rfl⟩; exact h (Finset.card_pair hij.ne)

@[simp] theorem bar_oneForm (c : ℤ → A) : bar (oneForm c) = -oneForm c := by
  ext I; rw [bar_apply, neg_apply]
  by_cases h : I.card = 1
  · rw [h]; simp
  · rw [oneForm_of_card_ne c h]; simp

@[simp] theorem bar_twoForm (M : ℤ → ℤ → A) : bar (twoForm M) = twoForm M := by
  ext I; rw [bar_apply]
  by_cases h : I.card = 2
  · rw [h]; simp
  · rw [twoForm_of_card_ne M h]; simp

@[simp] theorem bar_scalar (a : A) : bar (scalar a) = scalar a := by
  ext I; rw [bar_apply, scalar_apply]; split_ifs with h <;> simp [h]

theorem oneForm_add (c c' : ℤ → A) : oneForm (fun i => c i + c' i) = oneForm c + oneForm c' := by
  ext I; simp only [oneForm, add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem oneForm_sub (c c' : ℤ → A) : oneForm (fun i => c i - c' i) = oneForm c - oneForm c' := by
  ext I; simp only [oneForm, sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem oneForm_neg (c : ℤ → A) : oneForm (fun i => -c i) = -oneForm c := by
  ext I; simp only [oneForm, neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem twoForm_add (M M' : ℤ → ℤ → A) :
    twoForm (fun i j => M i j + M' i j) = twoForm M + twoForm M' := by
  ext I; simp only [twoForm, add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem twoForm_sub (M M' : ℤ → ℤ → A) :
    twoForm (fun i j => M i j - M' i j) = twoForm M - twoForm M' := by
  ext I; simp only [twoForm, sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

@[simp] theorem oneForm_zero : oneForm (fun _ => (0 : A)) = 0 := by
  ext I; simp [oneForm_apply]

@[simp] theorem twoForm_zero : twoForm (fun _ _ => (0 : A)) = 0 := by
  ext I; simp [twoForm_apply]

theorem oneForm_sum {ι : Type*} (S : Finset ι) (c : ι → ℤ → A) :
    oneForm (fun i => ∑ p ∈ S, c p i) = ∑ p ∈ S, oneForm (c p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp only [Finset.sum_insert ha, oneForm_add, ih]

theorem twoForm_sum {ι : Type*} (S : Finset ι) (M : ι → ℤ → ℤ → A) :
    twoForm (fun i j => ∑ p ∈ S, M p i j) = ∑ p ∈ S, twoForm (M p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp only [Finset.sum_insert ha, twoForm_add, ih]

theorem oneForm_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 A] (a : 𝕜) (c : ℤ → A) :
    oneForm (fun i => a • c i) = a • oneForm c := by
  ext I; simp only [oneForm_apply, smul_apply, Finset.smul_sum, smul_ite, smul_zero]

theorem twoForm_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 A] (a : 𝕜) (M : ℤ → ℤ → A) :
    twoForm (fun i j => a • M i j) = a • twoForm M := by
  ext I; simp only [twoForm_apply, smul_apply, Finset.smul_sum, smul_ite, smul_zero]

/-- A two-form only sees the entries above the diagonal. -/
theorem twoForm_congr {M M' : ℤ → ℤ → A} {I : Finset ℤ}
    (h : ∀ i ∈ I, ∀ j ∈ I, i < j → M i j = M' i j) : twoForm M I = twoForm M' I := by
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  split_ifs with hij
  · exact h i hi j hj hij.1
  · rfl

/-- The full double sum over a finite set is the two-form of the antisymmetrisation. -/
theorem sum_dv_dv (M : ℤ → ℤ → A) {I S : Finset ℤ} (h : I ⊆ S) :
    (∑ i ∈ S, ∑ j ∈ S, scalar (M i j) * (dv i * dv j) : Gr A) I =
      twoForm (fun i j => M i j - M j i) I := by
  rw [twoForm_eq_sum _ h]
  congr 1
  have h1 : ∀ i j, (scalar (M i j) * (dv i * dv j) : Gr A) =
      (if i < j then scalar (M i j) * (dv i * dv j) else 0) -
        (if j < i then scalar (M i j) * (dv j * dv i) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.le.not_gt]
    · simp [h]
    · rw [ite_eq_right h.le.not_gt, ite_eq_left h, dv_mul_dv i j, mul_neg, zero_sub]
  have h2 : ∀ i j, (if i < j then scalar (M i j - M j i) * (dv i * dv j) else 0 : Gr A) =
      (if i < j then scalar (M i j) * (dv i * dv j) else 0) -
        (if i < j then scalar (M j i) * (dv i * dv j) else 0) := by
    intro i j
    split_ifs
    · rw [← scalarHom_apply, map_sub, sub_mul]; rfl
    · simp
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j]
  simp only [Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

theorem oneForm_mul_oneForm (c c' : ℤ → A) :
    oneForm c * oneForm c' = twoForm fun i j => c i * c' j - c j * c' i := by
  ext I
  rw [mul_congr (fun J hJ => oneForm_eq_sum c hJ) (fun J hJ => oneForm_eq_sum c' hJ),
    ← sum_dv_dv (fun i j => c i * c' j) subset_rfl]
  congr 1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← scalarHom_apply, ← scalarHom_apply, ← scalarHom_apply, map_mul]
  simp only [scalarHom_apply, mul_assoc]
  rw [← mul_assoc (dv i), ← (scalar_commute_dv (c' j) i).eq, mul_assoc]

theorem oneForm_mul_apply (c : ℤ → A) (f : Gr A) (I : Finset ℤ) :
    (oneForm c * f) I = ∑ i ∈ I, (-1 : ℤ) ^ (I.filter (· < i)).card • (c i * f (I.erase i)) := by
  rw [mul_congr (fun J hJ => oneForm_eq_sum c hJ) (fun J _ => rfl), Finset.sum_mul, sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_assoc, scalar_mul_apply, dv_mul_apply, ite_eq_left hi, mul_smul_comm]

theorem mul_oneForm_apply (c : ℤ → A) (f : Gr A) (I : Finset ℤ) :
    (f * oneForm c) I = ∑ i ∈ I, (-1 : ℤ) ^ (I.filter (i < ·)).card • (f (I.erase i) * c i) := by
  rw [mul_congr (fun J _ => rfl) (fun J hJ => oneForm_eq_sum c hJ), Finset.mul_sum, sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(scalar_commute_dv (c i) i).eq, ← mul_assoc, mul_scalar_apply, mul_dv_apply, ite_eq_left hi,
    smul_mul_assoc]

theorem central_oneForm {c : ℤ → A} (hc : ∀ i a, Commute (c i) a) : Central (oneForm c) := by
  intro I a
  refine Commute.sum_left _ _ _ fun i _ => ?_
  split_ifs
  · exact hc i a
  · exact Commute.zero_left a

theorem central_twoForm {M : ℤ → ℤ → A} (hM : ∀ i j a, Commute (M i j) a) : Central (twoForm M) := by
  intro I a
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  split_ifs
  · exact hM i j a
  · exact Commute.zero_left a

theorem mapHom_oneForm {B : Type*} [Ring B] (φ : A →+* B) (c : ℤ → A) :
    mapHom φ (oneForm c) = oneForm fun i => φ (c i) := by
  ext I; simp only [mapHom_apply, oneForm, map_sum]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem mapHom_twoForm {B : Type*} [Ring B] (φ : A →+* B) (M : ℤ → ℤ → A) :
    mapHom φ (twoForm M) = twoForm fun i j => φ (M i j) := by
  ext I; simp only [mapHom_apply, twoForm, map_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

@[simp] theorem mapHom_scalar {B : Type*} [Ring B] (φ : A →+* B) (a : A) :
    mapHom φ (scalar a) = scalar (φ a) := by
  ext I; simp only [mapHom_apply, scalar_apply]; split_ifs <;> simp

@[simp] theorem mapHom_dv {B : Type*} [Ring B] (φ : A →+* B) (i : ℤ) :
    mapHom φ (dv i) = dv i := by
  ext I; simp only [mapHom_apply, dv_apply]; split_ifs <;> simp

end Forms

/-! ### Push-forward along monotone maps of the index set -/

/-- A monotone map of `ℤ` with finite fibres. -/
structure Reidx where
  toFun : ℤ → ℤ
  mono : Monotone toFun
  fib : ℤ → Finset ℤ
  mem_fib : ∀ i j, i ∈ fib j ↔ toFun i = j

namespace Reidx
instance : CoeFun Reidx fun _ => ℤ → ℤ := ⟨toFun⟩

/-- The finite sets that `π` maps bijectively onto `K`. -/
def lifts (π : Reidx) (K : Finset ℤ) : Finset (Finset ℤ) :=
  (K.biUnion π.fib).powerset.filter fun I => I.card = K.card ∧ I.image π = K

theorem mem_lifts {π : Reidx} {I K : Finset ℤ} :
    I ∈ π.lifts K ↔ I.card = K.card ∧ I.image π = K := by
  simp only [lifts, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, rfl⟩ i hi
  simp only [Finset.mem_biUnion, π.mem_fib]
  exact ⟨_, Finset.mem_image_of_mem _ hi, rfl⟩

theorem subset_of_mem_lifts {π : Reidx} {I K : Finset ℤ} (h : I ∈ π.lifts K) :
    I ⊆ K.biUnion π.fib := Finset.mem_powerset.1 (Finset.mem_filter.1 h).1

theorem injOn_of_mem_lifts {π : Reidx} {I K : Finset ℤ} (h : I ∈ π.lifts K) : Set.InjOn π I :=
  Finset.card_image_iff.1 (by rw [(mem_lifts.1 h).2, (mem_lifts.1 h).1])

/-- The identity. -/
def id : Reidx := ⟨fun i => i, monotone_id, fun j => {j}, fun i j => by simp⟩

/-- Composition. -/
def comp (π ρ : Reidx) : Reidx where
  toFun i := π (ρ i)
  mono := π.mono.comp ρ.mono
  fib j := (π.fib j).biUnion ρ.fib
  mem_fib i j := by simp [π.mem_fib, ρ.mem_fib]

/-- The shift `j ↦ j + m`. -/
def shift (m : ℤ) : Reidx :=
  ⟨fun i => i + m, fun _ _ h => by simpa using h, fun j => {j - m}, fun i j => by
    rw [Finset.mem_singleton]; omega⟩

/-- The degeneracy `π_k`: `j ↦ j` for `j < k` and `j ↦ j - 1` for `j ≥ k`. -/
def degen (k : ℤ) : Reidx where
  toFun i := if i < k then i else i - 1
  mono i j h := by dsimp only; split_ifs <;> omega
  fib j := (if j < k then {j} else ∅) ∪ (if k ≤ j + 1 then {j + 1} else ∅)
  mem_fib i j := by
    by_cases h1 : j < k <;> by_cases h2 : k ≤ j + 1 <;> by_cases h3 : i < k <;>
      simp [h1, h2, h3] <;> omega

@[simp] theorem id_apply (i : ℤ) : Reidx.id i = i := rfl
@[simp] theorem comp_apply (π ρ : Reidx) (i : ℤ) : π.comp ρ i = π (ρ i) := rfl
@[simp] theorem shift_apply (m i : ℤ) : shift m i = i + m := rfl
theorem degen_apply (k i : ℤ) : degen k i = if i < k then i else i - 1 := rfl

end Reidx

section Push
variable [Ring A]

/-- The underlying function of `push`. -/
def pushFun (π : Reidx) (f : Gr A) : Gr A := ⟨fun K => ∑ I ∈ π.lifts K, f I⟩

theorem pushFun_apply (π : Reidx) (f : Gr A) (K : Finset ℤ) :
    pushFun π f K = ∑ I ∈ π.lifts K, f I := rfl

theorem pushFun_mul (π : Reidx) (f g : Gr A) : pushFun π (f * g) = pushFun π f * pushFun π g := by
  ext K
  simp only [pushFun_apply, mul_apply, Finset.sum_mul_sum, Finset.smul_sum]
  simp only [← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2.image π, (x.2, x.1 \ x.2)⟩)
    (fun x _ => ⟨x.2.1 ∪ x.2.2, x.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, J⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, Reidx.mem_lifts] at hx ⊢
    obtain ⟨hI, hJ⟩ := hx
    have hinj := Reidx.injOn_of_mem_lifts (Reidx.mem_lifts.2 hI)
    refine ⟨hI.2 ▸ Finset.image_subset_image hJ, ⟨?_, trivial⟩, ?_, ?_⟩
    · exact (Finset.card_image_of_injOn (hinj.mono hJ)).symm
    · rw [← hI.2, ← Finset.image_sdiff_of_injOn hinj hJ]
      exact (Finset.card_image_of_injOn (hinj.mono (by simp))).symm
    · rw [← hI.2, ← Finset.image_sdiff_of_injOn hinj hJ]
  · rintro ⟨L, J, J'⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, Reidx.mem_lifts] at hx ⊢
    obtain ⟨hL, hJ, hJ'⟩ := hx
    have hd : Disjoint J J' := by
      rw [Finset.disjoint_left]; intro i hi hi'
      have h1 : π i ∈ L := hJ.2 ▸ Finset.mem_image_of_mem _ hi
      have h2 : π i ∈ K \ L := hJ'.2 ▸ Finset.mem_image_of_mem _ hi'
      exact (Finset.mem_sdiff.1 h2).2 h1
    refine ⟨⟨?_, ?_⟩, Finset.subset_union_left⟩
    · rw [Finset.card_union_of_disjoint hd, hJ.1, hJ'.1, add_comm,
        Finset.card_sdiff_add_card_eq_card hL]
    · rw [Finset.image_union, hJ.2, hJ'.2, Finset.union_sdiff_of_subset hL]
  · rintro ⟨I, J⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    simp [Finset.union_sdiff_of_subset hx.2]
  · rintro ⟨L, J, J'⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, Reidx.mem_lifts] at hx
    obtain ⟨hL, hJ, hJ'⟩ := hx
    have hd : Disjoint J J' := by
      rw [Finset.disjoint_left]; intro i hi hi'
      have h1 : π i ∈ L := hJ.2 ▸ Finset.mem_image_of_mem _ hi
      have h2 : π i ∈ K \ L := hJ'.2 ▸ Finset.mem_image_of_mem _ hi'
      exact (Finset.mem_sdiff.1 h2).2 h1
    simp [Finset.union_sdiff_cancel_left hd, hJ.2]
  · rintro ⟨I, J⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset, Reidx.mem_lifts] at hx
    obtain ⟨hI, hJ⟩ := hx
    have hinj := Reidx.injOn_of_mem_lifts (Reidx.mem_lifts.2 hI)
    dsimp only
    rw [← hI.2, ← Finset.image_sdiff_of_injOn hinj hJ,
      inv_image π.mono Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hJ])]

/-- The ring homomorphism `dv_j ↦ dv_{π j}`. -/
def push (π : Reidx) : Gr A →+* Gr A where
  toFun := pushFun π
  map_zero' := by ext K; simp [pushFun_apply]
  map_one' := by
    ext K; rw [pushFun_apply, one_apply]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single ∅]
      · simp [one_apply]
      · intro I hI h
        exact absurd (Finset.card_eq_zero.1 (by simpa using (Reidx.mem_lifts.1 hI).1)) h
      · intro h; exact absurd (Reidx.mem_lifts.2 (by simp)) h
    · refine Finset.sum_eq_zero fun I hI => ?_
      rw [one_apply, ite_eq_right]
      rintro rfl
      exact h (by simpa using (Reidx.mem_lifts.1 hI).2.symm)
  map_add' f g := by ext K; simp [pushFun_apply, Finset.sum_add_distrib]
  map_mul' := pushFun_mul π

theorem push_apply (π : Reidx) (f : Gr A) (K : Finset ℤ) : push π f K = ∑ I ∈ π.lifts K, f I := rfl

/-- `push` at `K` only sees the coefficients at the subsets of the preimage of `K`. -/
theorem push_congr (π : Reidx) {f f' : Gr A} {K : Finset ℤ}
    (h : ∀ I ⊆ K.biUnion π.fib, f I = f' I) : push π f K = push π f' K :=
  Finset.sum_congr rfl fun _ hI => h _ (Reidx.subset_of_mem_lifts hI)

theorem push_comp (π ρ : Reidx) (f : Gr A) : push (π.comp ρ) f = push π (push ρ f) := by
  ext K
  simp only [push_apply]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun J => ⟨J.image ρ, J⟩) (fun x => x.2) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    rw [Reidx.mem_lifts] at hJ
    have h1 : (J.image ρ).image π = K := by
      rw [Finset.image_image]; exact hJ.2
    have h2 : K.card ≤ (J.image ρ).card := by rw [← h1]; exact Finset.card_image_le
    have h3 : (J.image ρ).card ≤ J.card := Finset.card_image_le
    simp only [Finset.mem_sigma, Reidx.mem_lifts]
    refine ⟨⟨by omega, h1⟩, by omega, trivial⟩
  · rintro ⟨I, J⟩ hx
    simp only [Finset.mem_sigma, Reidx.mem_lifts] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    refine ⟨by omega, ?_⟩
    rw [← h2, ← h4, Finset.image_image]; rfl
  · intro J _; rfl
  · rintro ⟨I, J⟩ hx
    simp only [Finset.mem_sigma, Reidx.mem_lifts] at hx
    simp [hx.2.2]
  · intro J _; rfl

theorem push_ext {π ρ : Reidx} (h : ∀ i, π i = ρ i) (f : Gr A) : push π f = push ρ f := by
  ext K
  rw [push_apply, push_apply]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext I
  rw [Reidx.mem_lifts, Reidx.mem_lifts, funext h]

@[simp] theorem push_id (f : Gr A) : push Reidx.id f = f := by
  have hid : ∀ I : Finset ℤ, I.image Reidx.id = I := fun I => Finset.image_id
  ext K
  rw [push_apply, Finset.sum_eq_single K]
  · intro I hI h
    have := (Reidx.mem_lifts.1 hI).2
    exact absurd ((hid I).symm.trans this) h
  · intro h; exact absurd (Reidx.mem_lifts.2 ⟨rfl, hid K⟩) h

theorem push_shift_apply (m : ℤ) (f : Gr A) (K : Finset ℤ) :
    push (Reidx.shift m) f K = f (K.image (· - m)) := by
  rw [push_apply, Finset.sum_eq_single (K.image (· - m))]
  · intro I hI h
    refine absurd ?_ h
    rw [← (Reidx.mem_lifts.1 hI).2, Finset.image_image]
    ext i; simp
  · intro h
    refine absurd (Reidx.mem_lifts.2 ⟨?_, ?_⟩) h
    · exact Finset.card_image_of_injective _ fun a b h => by simpa using h
    · rw [Finset.image_image]; ext i; simp

theorem bar_push (π : Reidx) (f : Gr A) : bar (push π f) = push π (bar f) := by
  ext K
  rw [bar_apply, push_apply, push_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [bar_apply, (Reidx.mem_lifts.1 hI).1]

theorem push_mapHom {B : Type*} [Ring B] (φ : A →+* B) (π : Reidx) (f : Gr A) :
    push π (mapHom φ f) = mapHom φ (push π f) := by
  ext K; simp only [push_apply, mapHom_apply, map_sum]

@[simp] theorem push_scalar (π : Reidx) (a : A) : push π (scalar a) = scalar a := by
  ext K
  rw [push_apply, scalar_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single ∅]
    · simp [scalar_apply]
    · intro I hI h
      exact absurd (Finset.card_eq_zero.1 (by simpa using (Reidx.mem_lifts.1 hI).1)) h
    · intro h; exact absurd (Reidx.mem_lifts.2 (by simp)) h
  · refine Finset.sum_eq_zero fun I hI => ?_
    rw [scalar_apply, ite_eq_right]
    rintro rfl
    exact h (by simpa using (Reidx.mem_lifts.1 hI).2.symm)

@[simp] theorem push_dv (π : Reidx) (i : ℤ) : push π (dv i : Gr A) = dv (π i) := by
  ext K
  rw [push_apply, dv_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single {i}]
    · simp [dv_apply]
    · intro I _ h; rw [dv_apply, ite_eq_right h]
    · intro h; exact absurd (Reidx.mem_lifts.2 (by simp)) h
  · refine Finset.sum_eq_zero fun I hI => ?_
    rw [dv_apply, ite_eq_right]
    rintro rfl
    exact h (by simpa using (Reidx.mem_lifts.1 hI).2.symm)

theorem push_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 A] (π : Reidx) (c : 𝕜) (f : Gr A) :
    push π (c • f) = c • push π f := by
  ext K; simp only [push_apply, smul_apply, Finset.smul_sum]

theorem push_oneForm (π : Reidx) (c : ℤ → A) :
    push π (oneForm c) = oneForm fun j => ∑ i ∈ π.fib j, c i := by
  ext K
  rw [push_congr π fun I hI => oneForm_eq_sum c hI, oneForm_eq_sum _ (subset_refl K), map_sum,
    Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← scalarHom_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, push_scalar, push_dv, (π.mem_fib i j).1 hi]; rfl
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    exact hab (((π.mem_fib i a).1 hi).symm.trans ((π.mem_fib i b).1 hi'))

theorem push_twoForm (π : Reidx) (M : ℤ → ℤ → A) :
    push π (twoForm M) = twoForm fun k l => ∑ i ∈ π.fib k, ∑ j ∈ π.fib l, M i j := by
  have hd : ∀ K : Finset ℤ, (K : Set ℤ).PairwiseDisjoint π.fib := by
    intro K a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    exact hab (((π.mem_fib i a).1 hi).symm.trans ((π.mem_fib i b).1 hi'))
  ext K
  rw [twoForm_eq_sum _ (subset_refl K), push_congr π fun I hI => twoForm_eq_sum M hI, map_sum,
    Finset.sum_biUnion (hd K)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_biUnion (hd K), Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k < l
  · rw [ite_eq_left hkl, ← scalarHom_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' := (π.mem_fib i k).1 hi
    have hj' := (π.mem_fib j l).1 hj
    have : i < j := by
      by_contra h
      have := π.mono (not_lt.1 h)
      omega
    rw [ite_eq_left this, map_mul, map_mul, push_scalar, push_dv, push_dv, hi', hj']; rfl
  · rw [ite_eq_right hkl]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hi' := (π.mem_fib i k).1 hi
    have hj' := (π.mem_fib j l).1 hj
    split_ifs with hij
    · have := π.mono hij.le
      have e : k = l := by omega
      rw [map_mul, map_mul, push_dv, push_dv, hi', hj', e, dv_mul_self, mul_zero]
    · exact map_zero _

end Push

/-! ### Functions of infinitely many real variables -/

section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : WithTop ℕ∞}

/-- The partial derivative in the variable `v_i`. -/
def pd (i : ℤ) (f : (ℤ → ℝ) → E) (v : ℤ → ℝ) : E :=
  deriv (fun t => f (Function.update v i t)) (v i)

/-- `f` is `C^n` in every finite set of variables, the other variables being fixed. -/
def CD (n : WithTop ℕ∞) (f : (ℤ → ℝ) → E) : Prop :=
  ∀ (S : Finset ℤ) (v : ℤ → ℝ), ContDiff ℝ n fun x : S → ℝ => f (Function.updateFinset v S x)

theorem contDiff_updateFinset_apply (S : Finset ℤ) (v : ℤ → ℝ) (j : ℤ) :
    ContDiff ℝ n fun x : S → ℝ => Function.updateFinset v S x j := by
  by_cases hj : j ∈ S
  · simp only [Function.updateFinset, hj, dite_true]
    exact contDiff_pi.mp contDiff_id _
  · simp only [Function.updateFinset, hj, dite_false]
    exact contDiff_const

/-- Composition with a map into `ℤ → ℝ` that moves only finitely many coordinates. -/
theorem CD.contDiff_comp {f : (ℤ → ℝ) → E} (hf : CD n f) {γ : F → ℤ → ℝ} (S : Finset ℤ)
    (v : ℤ → ℝ) (hS : ∀ x, ∀ j ∉ S, γ x j = v j) (hγ : ∀ j ∈ S, ContDiff ℝ n fun x => γ x j) :
    ContDiff ℝ n fun x => f (γ x) := by
  have h : (fun x => f (γ x)) =
      (fun y : S → ℝ => f (Function.updateFinset v S y)) ∘ fun x (j : S) => γ x j := by
    funext x
    simp only [Function.comp]
    congr 1
    funext j
    by_cases hj : j ∈ S
    · simp [Function.updateFinset, hj]
    · simp [Function.updateFinset, hj, hS x j hj]
  rw [h]
  exact (hf S v).comp (contDiff_pi.2 fun j => hγ j j.2)

theorem CD.of_le {f : (ℤ → ℝ) → E} {m : WithTop ℕ∞} (hf : CD n f) (h : m ≤ n) : CD m f :=
  fun S v => (hf S v).of_le h

theorem CD.const (a : E) : CD n fun _ => a := fun _ _ => contDiff_const

theorem CD.coord (i : ℤ) : CD n fun v => v i := fun S v => contDiff_updateFinset_apply S v i

theorem CD.comp {f : (ℤ → ℝ) → E} {g : E → F} (hg : ContDiff ℝ n g) (hf : CD n f) :
    CD n fun v => g (f v) := fun S v => hg.comp (hf S v)

theorem CD.add {f g : (ℤ → ℝ) → E} (hf : CD n f) (hg : CD n g) : CD n fun v => f v + g v :=
  fun S v => (hf S v).add (hg S v)

theorem CD.sub {f g : (ℤ → ℝ) → E} (hf : CD n f) (hg : CD n g) : CD n fun v => f v - g v :=
  fun S v => (hf S v).sub (hg S v)

theorem CD.neg {f : (ℤ → ℝ) → E} (hf : CD n f) : CD n fun v => -f v := fun S v => (hf S v).neg

theorem CD.sum {ι : Type*} {s : Finset ι} {f : ι → (ℤ → ℝ) → E} (hf : ∀ i ∈ s, CD n (f i)) :
    CD n fun v => ∑ i ∈ s, f i v := fun S v => ContDiff.sum fun i hi => hf i hi S v

theorem CD.smul {c : (ℤ → ℝ) → ℝ} {f : (ℤ → ℝ) → E} (hc : CD n c) (hf : CD n f) :
    CD n fun v => c v • f v := fun S v => (hc S v).smul (hf S v)

theorem CD.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : (ℤ → ℝ) → A} (hf : CD n f)
    (hg : CD n g) : CD n fun v => f v * g v := fun S v => (hf S v).mul (hg S v)

theorem CD.zsmul {f : (ℤ → ℝ) → E} (c : ℤ) (hf : CD n f) : CD n fun v => c • f v := by
  have h : (fun v => c • f v) = fun v => (c : ℝ) • f v := by
    funext v; rw [Int.cast_smul_eq_zsmul]
  rw [h]; exact (CD.const (c : ℝ)).smul hf

theorem CD.pull {f : (ℤ → ℝ) → E} (hf : CD n f) (π : Reidx) : CD n fun v => f (v ∘ π) := by
  intro S v
  refine hf.contDiff_comp (S.biUnion π.fib) (v ∘ π) ?_ ?_
  · intro x j hj
    have : π j ∉ S := fun h => hj (Finset.mem_biUnion.2 ⟨_, h, (π.mem_fib _ _).2 rfl⟩)
    simp [Function.updateFinset, this]
  · intro j _
    exact contDiff_updateFinset_apply S v (π j)

theorem CD.differentiable_update {f : (ℤ → ℝ) → E} (hf : CD n f) (hn : 1 ≤ n) (i : ℤ)
    (v : ℤ → ℝ) : Differentiable ℝ fun t => f (Function.update v i t) := by
  refine ContDiff.differentiable (n := 1) ?_ one_ne_zero
  refine (hf.of_le hn).contDiff_comp {i} v ?_ ?_
  · intro x j hj; exact Function.update_of_ne (by simpa using hj) _ _
  · intro j hj
    obtain rfl : j = i := by simpa using hj
    simp only [Function.update_self]; exact contDiff_id

theorem CD.hasDerivAt {f : (ℤ → ℝ) → E} (hf : CD n f) (hn : 1 ≤ n) (i : ℤ) (v : ℤ → ℝ) :
    HasDerivAt (fun t => f (Function.update v i t)) (pd i f v) (v i) :=
  (hf.differentiable_update hn i v _).hasDerivAt

/-- The derivative along the `i`-th coordinate line, at an arbitrary point of the line. -/
theorem CD.hasDerivAt_update {f : (ℤ → ℝ) → E} (hf : CD n f) (hn : 1 ≤ n) (i : ℤ) (v : ℤ → ℝ)
    (t : ℝ) : HasDerivAt (fun t => f (Function.update v i t)) (pd i f (Function.update v i t)) t := by
  have h := hf.hasDerivAt hn i (Function.update v i t)
  simpa using h

theorem updateFinset_update {S : Finset ℤ} (v : ℤ → ℝ) (x : S → ℝ) {i : ℤ} (hi : i ∈ S) (t : ℝ) :
    Function.updateFinset v S (Function.update x ⟨i, hi⟩ t) =
      Function.update (Function.updateFinset v S x) i t := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Function.updateFinset, hi]
  · rw [Function.update_of_ne hj]
    by_cases hjS : j ∈ S
    · have : (⟨j, hjS⟩ : S) ≠ ⟨i, hi⟩ := fun h => hj (congrArg Subtype.val h)
      simp [Function.updateFinset, hjS, Function.update_of_ne this]
    · simp [Function.updateFinset, hjS]

theorem updateFinset_self (S : Finset ℤ) (v : ℤ → ℝ) :
    Function.updateFinset v S (fun j => v j) = v := by
  funext j; by_cases hj : j ∈ S <;> simp [Function.updateFinset, hj]

theorem CD.pd_eq_fderiv {f : (ℤ → ℝ) → E} (hf : CD n f) (hn : 1 ≤ n) {S : Finset ℤ} {i : ℤ}
    (hi : i ∈ S) (v : ℤ → ℝ) (x : S → ℝ) :
    pd i f (Function.updateFinset v S x) =
      fderiv ℝ (fun x : S → ℝ => f (Function.updateFinset v S x)) x (Pi.single ⟨i, hi⟩ 1) := by
  have h1 := ((hf.of_le hn) S v).differentiable one_ne_zero x
  have h2 : HasDerivAt (fun t => Function.update x ⟨i, hi⟩ t) (Pi.single ⟨i, hi⟩ 1) (x ⟨i, hi⟩) :=
    _root_.hasDerivAt_update x ⟨i, hi⟩ _
  have h3 : HasFDerivAt (fun x : S → ℝ => f (Function.updateFinset v S x))
      (fderiv ℝ (fun x : S → ℝ => f (Function.updateFinset v S x)) x)
      (Function.update x ⟨i, hi⟩ (x ⟨i, hi⟩)) := by
    rw [Function.update_eq_self]; exact h1.hasFDerivAt
  have h4 := (h3.comp_hasDerivAt _ h2).deriv
  rw [← h4, pd]
  have h5 : Function.updateFinset v S x i = x ⟨i, hi⟩ := by simp [Function.updateFinset, hi]
  rw [h5]
  congr 1
  funext t
  simp only [Function.comp, updateFinset_update]

theorem CD.pd {f : (ℤ → ℝ) → E} {m : WithTop ℕ∞} (hf : CD n f) (h : m + 1 ≤ n) (i : ℤ) :
    CD m (pd i f) := by
  intro S v
  have hi : i ∈ insert i S := Finset.mem_insert_self i S
  have hST : S ⊆ insert i S := Finset.subset_insert i S
  generalize insert i S = T at hi hST
  have hn : 1 ≤ n := le_trans (by simp) h
  set G : (T → ℝ) → E := fun y => f (Function.updateFinset v T y) with hG
  have h1 : (fun x : S → ℝ => Gr.pd i f (Function.updateFinset v S x)) =
      (fun y : T → ℝ => fderiv ℝ G y (Pi.single ⟨i, hi⟩ 1)) ∘
        fun x (j : T) => Function.updateFinset v S x j := by
    funext x
    simp only [Function.comp]
    rw [← hf.pd_eq_fderiv hn hi]
    congr 1
    funext j
    by_cases hj : j ∈ T
    · simp only [Function.updateFinset, hj, dite_true]
    · have : j ∉ S := fun h => hj (hST h)
      simp only [Function.updateFinset, hj, this, dite_false]
  rw [h1]
  have h2 := ((hf T v).fderiv_right h).clm_apply
    (contDiff_const (c := (Pi.single ⟨i, hi⟩ 1 : T → ℝ)))
  exact h2.comp (contDiff_pi.2 fun j => contDiff_updateFinset_apply S v j)

theorem pd_comm {f : (ℤ → ℝ) → E} (hf : CD 2 f) (i j : ℤ) (v : ℤ → ℝ) :
    pd i (pd j f) v = pd j (pd i f) v := by
  have hi : i ∈ ({i, j} : Finset ℤ) := by simp
  have hj : j ∈ ({i, j} : Finset ℤ) := by simp
  set S : Finset ℤ := {i, j}
  set G : (S → ℝ) → E := fun x => f (Function.updateFinset v S x) with hG
  have hG2 : ContDiff ℝ 2 G := hf S v
  have hG1 : ContDiff ℝ 1 (fderiv ℝ G) := hG2.fderiv_right (by norm_num)
  have key : ∀ a b : ℤ, ∀ ha : a ∈ S, ∀ hb : b ∈ S, pd a (pd b f) v =
      fderiv ℝ (fderiv ℝ G) (fun k => v k) (Pi.single ⟨a, ha⟩ 1) (Pi.single ⟨b, hb⟩ 1) := by
    intro a b ha hb
    have h1 := (hf.pd (m := 1) (by norm_num) b).pd_eq_fderiv le_rfl ha v fun k => v k
    rw [updateFinset_self] at h1
    rw [h1]
    have h2 : (fun x : S → ℝ => pd b f (Function.updateFinset v S x)) =
        fun x => fderiv ℝ G x (Pi.single ⟨b, hb⟩ 1) := by
      funext x; exact hf.pd_eq_fderiv (by norm_num) hb v x
    rw [h2, fderiv_clm_apply (hG1.differentiable one_ne_zero _) (differentiableAt_const _)]
    simp
  rw [key i j hi hj, key j i hj hi]
  exact (hG2.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem pd_const (i : ℤ) (a : E) (v : ℤ → ℝ) : pd i (fun _ => a) v = 0 := deriv_const _ _

theorem pd_coord (i j : ℤ) (v : ℤ → ℝ) : pd i (fun v => v j) v = if j = i then 1 else 0 := by
  unfold pd
  split_ifs with h
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem pd_add {f g : (ℤ → ℝ) → E} (hf : CD 1 f) (hg : CD 1 g) (i : ℤ) (v : ℤ → ℝ) :
    pd i (fun v => f v + g v) v = pd i f v + pd i g v :=
  ((hf.hasDerivAt le_rfl i v).add (hg.hasDerivAt le_rfl i v)).deriv

theorem pd_sub {f g : (ℤ → ℝ) → E} (hf : CD 1 f) (hg : CD 1 g) (i : ℤ) (v : ℤ → ℝ) :
    pd i (fun v => f v - g v) v = pd i f v - pd i g v :=
  ((hf.hasDerivAt le_rfl i v).sub (hg.hasDerivAt le_rfl i v)).deriv

theorem pd_neg (f : (ℤ → ℝ) → E) (i : ℤ) (v : ℤ → ℝ) :
    pd i (fun v => -f v) v = -pd i f v := deriv.fun_neg

theorem pd_sum {ι : Type*} {s : Finset ι} {f : ι → (ℤ → ℝ) → E} (hf : ∀ a ∈ s, CD 1 (f a)) (i : ℤ)
    (v : ℤ → ℝ) : pd i (fun v => ∑ a ∈ s, f a v) v = ∑ a ∈ s, pd i (f a) v :=
  (HasDerivAt.fun_sum fun a ha => (hf a ha).hasDerivAt le_rfl i v).deriv

theorem pd_smul {c : (ℤ → ℝ) → ℝ} {f : (ℤ → ℝ) → E} (hc : CD 1 c) (hf : CD 1 f) (i : ℤ)
    (v : ℤ → ℝ) : pd i (fun v => c v • f v) v = c v • pd i f v + pd i c v • f v := by
  refine ((hc.hasDerivAt le_rfl i v).fun_smul (hf.hasDerivAt le_rfl i v)).deriv.trans ?_
  simp only [Function.update_eq_self]

theorem pd_zsmul {f : (ℤ → ℝ) → E} (c : ℤ) (hf : CD 1 f) (i : ℤ) (v : ℤ → ℝ) :
    pd i (fun v => c • f v) v = c • pd i f v := by
  have h : (fun v => c • f v) = fun v => (c : ℝ) • f v := by
    funext v; rw [Int.cast_smul_eq_zsmul]
  rw [h, pd_smul (CD.const _) hf, pd_const, zero_smul, add_zero, Int.cast_smul_eq_zsmul]

theorem pd_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : (ℤ → ℝ) → A} (hf : CD 1 f)
    (hg : CD 1 g) (i : ℤ) (v : ℤ → ℝ) :
    pd i (fun v => f v * g v) v = pd i f v * g v + f v * pd i g v := by
  refine ((hf.hasDerivAt le_rfl i v).fun_mul (hg.hasDerivAt le_rfl i v)).deriv.trans ?_
  simp only [Function.update_eq_self]

theorem pd_clm (L : E →L[ℝ] F) {f : (ℤ → ℝ) → E} (hf : CD 1 f) (i : ℤ) (v : ℤ → ℝ) :
    pd i (fun v => L (f v)) v = L (pd i f v) :=
  (L.hasFDerivAt.comp_hasDerivAt _ (hf.hasDerivAt le_rfl i v)).deriv

/-- Chain rule for a real function composed with a smooth function of one variable. -/
theorem pd_comp {g : ℝ → E} {c : (ℤ → ℝ) → ℝ} (hg : Differentiable ℝ g) (hc : CD 1 c) (i : ℤ)
    (v : ℤ → ℝ) : pd i (fun v => g (c v)) v = pd i c v • deriv g (c v) := by
  have h1 := hc.hasDerivAt le_rfl i v
  have h2 : HasDerivAt g (deriv g (c v)) (c (Function.update v i (v i))) := by
    rw [Function.update_eq_self]; exact (hg _).hasDerivAt
  exact (h2.scomp (v i) h1).deriv

/-- Chain rule for a reindexing of the variables. -/
theorem pd_pull {f : (ℤ → ℝ) → E} (hf : CD 1 f) (π : Reidx) (k : ℤ) (v : ℤ → ℝ) :
    pd k (fun v => f (v ∘ π)) v = ∑ i ∈ π.fib k, pd i f (v ∘ π) := by
  set S := π.fib k with hS
  set w := v ∘ π with hw
  have h1 : ∀ t, Function.update v k t ∘ π = Function.updateFinset w S fun _ => t := by
    intro t; funext j
    by_cases hj : j ∈ S
    · have : π j = k := (π.mem_fib j k).1 hj
      simp [Function.updateFinset, hj, this]
    · have : π j ≠ k := fun h => hj ((π.mem_fib j k).2 h)
      simp [Function.updateFinset, hj, hw, Function.update_of_ne this]
  have h2 : HasDerivAt (fun t : ℝ => (fun _ : S => t)) (fun _ => 1) (v k) :=
    hasDerivAt_pi.2 fun _ => hasDerivAt_id _
  have h3 := ((hf S w).differentiable one_ne_zero (fun _ => v k)).hasFDerivAt.comp_hasDerivAt _ h2
  have h4 : Function.updateFinset w S (fun _ => v k) = w := by
    rw [← h1, Function.update_eq_self]
  unfold pd
  simp only [h1]
  refine h3.deriv.trans ?_
  have h5 : (fun _ : S => (1 : ℝ)) = ∑ i : S, Pi.single i 1 := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [h5, map_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h6 := hf.pd_eq_fderiv le_rfl i.2 w fun _ => v k
  rw [h4] at h6
  exact h6.symm

end Calculus

/-! ### The exterior derivative -/

section ExteriorDerivative
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {n : WithTop ℕ∞}

/-- Smoothness of a form: every coefficient is `C^n` in every finite set of variables. -/
def GCD (n : WithTop ℕ∞) (f : (ℤ → ℝ) → Gr A) : Prop := ∀ I, CD n fun v => f v I

/-- The coefficientwise partial derivative. -/
def gpd (i : ℤ) (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) : Gr A := ⟨fun I => pd i (fun v => f v I) v⟩

theorem gpd_apply (i : ℤ) (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) (I : Finset ℤ) :
    gpd i f v I = pd i (fun v => f v I) v := rfl

/-- The exterior derivative. -/
def d (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) : Gr A :=
  ⟨fun I => ∑ i ∈ I, (-1 : ℤ) ^ (I.filter (· < i)).card • pd i (fun v => f v (I.erase i)) v⟩

theorem d_apply (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) (I : Finset ℤ) :
    d f v I = ∑ i ∈ I, (-1 : ℤ) ^ (I.filter (· < i)).card • pd i (fun v => f v (I.erase i)) v := rfl

theorem d_eq_sum (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) {I S : Finset ℤ} (h : I ⊆ S) :
    d f v I = (∑ i ∈ S, dv i * gpd i f v : Gr A) I := by
  rw [sum_apply, d_apply, ← Finset.sum_subset h]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [dv_mul_apply, ite_eq_left hi, gpd_apply]
  · intro i _ hi; rw [dv_mul_apply, ite_eq_right hi]

theorem GCD.of_le {f : (ℤ → ℝ) → Gr A} {m : WithTop ℕ∞} (hf : GCD n f) (h : m ≤ n) : GCD m f :=
  fun I => (hf I).of_le h

theorem GCD.const (a : Gr A) : GCD n fun _ => a := fun _ => CD.const _

theorem GCD.add {f g : (ℤ → ℝ) → Gr A} (hf : GCD n f) (hg : GCD n g) : GCD n fun v => f v + g v :=
  fun I => (hf I).add (hg I)

theorem GCD.sub {f g : (ℤ → ℝ) → Gr A} (hf : GCD n f) (hg : GCD n g) : GCD n fun v => f v - g v :=
  fun I => (hf I).sub (hg I)

theorem GCD.neg {f : (ℤ → ℝ) → Gr A} (hf : GCD n f) : GCD n fun v => -f v := fun I => (hf I).neg

theorem GCD.sum {ι : Type*} {s : Finset ι} {f : ι → (ℤ → ℝ) → Gr A} (hf : ∀ i ∈ s, GCD n (f i)) :
    GCD n fun v => ∑ i ∈ s, f i v := by
  intro I; simp only [sum_apply]; exact CD.sum fun i hi => hf i hi I

theorem GCD.zsmul {f : (ℤ → ℝ) → Gr A} (c : ℤ) (hf : GCD n f) : GCD n fun v => c • f v :=
  fun I => (hf I).zsmul c

theorem GCD.smul {c : (ℤ → ℝ) → ℝ} {f : (ℤ → ℝ) → Gr A} (hc : CD n c) (hf : GCD n f) :
    GCD n fun v => c v • f v := fun I => hc.smul (hf I)

theorem GCD.mul {f g : (ℤ → ℝ) → Gr A} (hf : GCD n f) (hg : GCD n g) : GCD n fun v => f v * g v := by
  intro I; simp only [mul_apply]
  exact CD.sum fun J _ => ((hf J).mul (hg _)).zsmul _

theorem GCD.bar {f : (ℤ → ℝ) → Gr A} (hf : GCD n f) : GCD n fun v => bar (f v) :=
  fun I => (hf I).zsmul _

theorem GCD.scalar {c : (ℤ → ℝ) → A} (hc : CD n c) : GCD n fun v => scalar (c v) := by
  intro I; simp only [scalar_apply]; split_ifs
  · exact hc
  · exact CD.const 0

theorem GCD.oneForm {c : (ℤ → ℝ) → ℤ → A} (hc : ∀ i, CD n fun v => c v i) :
    GCD n fun v => oneForm (c v) := by
  intro I; simp only [oneForm_apply]
  refine CD.sum fun i _ => ?_
  split_ifs
  · exact hc i
  · exact CD.const 0

theorem GCD.twoForm {M : (ℤ → ℝ) → ℤ → ℤ → A} (hM : ∀ i j, CD n fun v => M v i j) :
    GCD n fun v => twoForm (M v) := by
  intro I; simp only [twoForm_apply]
  refine CD.sum fun i _ => CD.sum fun j _ => ?_
  split_ifs
  · exact hM i j
  · exact CD.const 0

/-- Pull-back of a form along the reindexing `v ↦ v ∘ π` of the variables. -/
def pull (π : Reidx) (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) : Gr A := push π (f (v ∘ π))

theorem GCD.pull {f : (ℤ → ℝ) → Gr A} (hf : GCD n f) (π : Reidx) : GCD n (pull π f) := by
  intro K; simp only [Gr.pull, push_apply]
  exact CD.sum fun I _ => (hf I).pull π

theorem GCD.d {f : (ℤ → ℝ) → Gr A} {m : WithTop ℕ∞} (hf : GCD n f) (h : m + 1 ≤ n) :
    GCD m (d f) := by
  intro I; simp only [d_apply]
  exact CD.sum fun i _ => ((hf _).pd h i).zsmul _

theorem gpd_mul {f g : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (hg : GCD 1 g) (i : ℤ) (v : ℤ → ℝ) :
    gpd i (fun v => f v * g v) v = gpd i f v * g v + f v * gpd i g v := by
  ext I
  simp only [gpd_apply, add_apply, mul_apply]
  rw [pd_sum fun J _ => ((hf J).mul (hg _)).zsmul _, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [pd_zsmul _ ((hf J).mul (hg _)), pd_mul (hf J) (hg _), smul_add]

theorem d_add {f g : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (hg : GCD 1 g) (v : ℤ → ℝ) :
    d (fun v => f v + g v) v = d f v + d g v := by
  ext I
  simp only [d_apply, add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [pd_add (hf _) (hg _), smul_add]

theorem d_sub {f g : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (hg : GCD 1 g) (v : ℤ → ℝ) :
    d (fun v => f v - g v) v = d f v - d g v := by
  ext I
  simp only [d_apply, sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [pd_sub (hf _) (hg _), smul_sub]

theorem d_neg (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) : d (fun v => -f v) v = -d f v := by
  ext I
  simp only [d_apply, neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [pd_neg, smul_neg]

theorem d_const (a : Gr A) (v : ℤ → ℝ) : d (fun _ => a) v = 0 := by
  ext I; simp only [d_apply, pd_const, smul_zero, Finset.sum_const_zero, zero_apply]

theorem d_sum {ι : Type*} {s : Finset ι} {f : ι → (ℤ → ℝ) → Gr A} (hf : ∀ i ∈ s, GCD 1 (f i))
    (v : ℤ → ℝ) : d (fun v => ∑ a ∈ s, f a v) v = ∑ a ∈ s, d (f a) v := by
  ext I
  simp only [d_apply, sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [pd_sum fun a ha => hf a ha _, Finset.smul_sum]

theorem bar_d (f : (ℤ → ℝ) → Gr A) (hf : GCD 1 f) (v : ℤ → ℝ) :
    bar (d f v) = -d (fun v => bar (f v)) v := by
  ext I
  rw [neg_apply, bar_apply, d_apply, d_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [bar_apply]
  rw [pd_zsmul _ (hf _), ← Finset.card_erase_add_one hi, smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring

/-- The graded Leibniz rule. -/
theorem d_mul {f g : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (hg : GCD 1 g) (v : ℤ → ℝ) :
    d (fun v => f v * g v) v = d f v * g v + bar (f v) * d g v := by
  ext I
  rw [add_apply, d_eq_sum _ v subset_rfl,
    mul_congr (fun J hJ => d_eq_sum f v hJ) (fun _ _ => rfl),
    mul_congr (f := bar (f v)) (fun _ _ => rfl) (fun J hJ => d_eq_sum g v hJ), ← add_apply]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gpd_mul hf hg, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, dv_mul i (f v)]

theorem d_d {f : (ℤ → ℝ) → Gr A} (hf : GCD 2 f) (v : ℤ → ℝ) : d (d f) v = 0 := by
  ext I
  have h1 : d (d f) v I = (∑ i ∈ I, ∑ j ∈ I, dv i * (dv j * gpd i (gpd j f) v) : Gr A) I := by
    rw [d_eq_sum _ v subset_rfl, sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    refine mul_congr (fun _ _ => rfl) fun J hJ => ?_
    have h2 : (fun v => d f v J) = fun v => ∑ j ∈ I, (dv j * gpd j f v : Gr A) J := by
      funext v; rw [d_eq_sum f v hJ, sum_apply]
    have h3 : ∀ j ∈ I, CD 1 fun v => (dv j * gpd j f v : Gr A) J := fun j _ =>
      GCD.mul (GCD.const (dv j)) (fun K => (hf K).pd (by norm_num) j) J
    rw [gpd_apply, h2, pd_sum h3, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dv_mul_apply]
    split_ifs
    · exact pd_zsmul _ ((hf _).pd (by norm_num) j) i v
    · exact pd_const _ _ _
  rw [h1, zero_apply]
  have h2 : (∑ i ∈ I, ∑ j ∈ I, dv i * (dv j * gpd i (gpd j f) v) : Gr A) =
      -(∑ i ∈ I, ∑ j ∈ I, dv i * (dv j * gpd i (gpd j f) v)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h3 : gpd j (gpd i f) v = gpd i (gpd j f) v := by
      ext K; exact pd_comm (hf K) j i v
    rw [h3, ← mul_assoc, ← mul_assoc, dv_mul_dv j i, neg_mul]
  have h3 := congrArg (fun f : Gr A => f I) h2
  simp only [neg_apply] at h3
  have h4 : (2 : ℝ) • (∑ i ∈ I, ∑ j ∈ I, dv i * (dv j * gpd i (gpd j f) v) : Gr A) I = 0 := by
    rw [two_smul]; nth_rw 1 [h3]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- The exterior derivative commutes with the pull-back along a reindexing of the variables. -/
theorem d_pull {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (π : Reidx) (v : ℤ → ℝ) :
    d (pull π f) v = pull π (d f) v := by
  ext K
  have h1 : ∀ k, gpd k (pull π f) v = ∑ i ∈ π.fib k, push π (gpd i f (v ∘ π)) := by
    intro k; ext L
    simp only [gpd_apply, pull, push_apply, sum_apply]
    rw [pd_sum fun I _ => (hf I).pull π, Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => pd_pull (hf I) π k v
  rw [d_eq_sum _ v subset_rfl, pull, push_congr π fun I hI => d_eq_sum f (v ∘ π) hI, map_sum,
    Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, push_dv, (π.mem_fib i k).1 hi]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    exact hab (((π.mem_fib i a).1 hi).symm.trans ((π.mem_fib i b).1 hi'))

theorem d_scalar (c : (ℤ → ℝ) → A) (v : ℤ → ℝ) :
    d (fun v => scalar (c v)) v = oneForm fun i => pd i c v := by
  ext I
  rw [d_apply, oneForm_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : I = {i}
  · subst h; simp [scalar_apply, Finset.filter_singleton]
  · have : I.erase i ≠ ∅ := fun e => h (by rw [← Finset.insert_erase hi, e]; rfl)
    simp only [scalar_apply, this, h, ite_false, pd_const, smul_zero]

theorem d_oneForm {c : (ℤ → ℝ) → ℤ → A} (hc : ∀ i, CD 1 fun v => c v i) (v : ℤ → ℝ) :
    d (fun v => oneForm (c v)) v =
      twoForm fun i j => pd i (fun v => c v j) v - pd j (fun v => c v i) v := by
  ext I
  rw [d_eq_sum _ v subset_rfl, ← sum_dv_dv (fun i j => pd i (fun v => c v j) v) subset_rfl,
    sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ J ⊆ I, gpd i (fun v => oneForm (c v)) v J =
      (∑ j ∈ I, scalar (pd i (fun v => c v j) v) * dv j : Gr A) J := by
    intro J hJ
    rw [← oneForm_eq_sum _ hJ, gpd_apply]
    simp only [oneForm_apply]
    have h2 : ∀ j ∈ J, CD 1 fun v => if J = {j} then c v j else 0 := by
      intro j _; split_ifs
      · exact hc j
      · exact CD.const 0
    rw [pd_sum h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · exact pd_const _ _ _
  rw [mul_congr (fun _ _ => rfl) h1, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← (scalar_commute_dv _ i).eq, mul_assoc]

/-- The Leibniz rule for a real function times a form. -/
theorem d_smul {c : (ℤ → ℝ) → ℝ} {f : (ℤ → ℝ) → Gr A} (hc : CD 1 c) (hf : GCD 1 f) (v : ℤ → ℝ) :
    d (fun v => c v • f v) v =
      oneForm (fun i => algebraMap ℝ A (pd i c v)) * f v + c v • d f v := by
  have hc' : CD 1 fun v => algebraMap ℝ A (c v) :=
    CD.comp (algebraMapCLM ℝ A).contDiff hc
  have h1 : (fun v => c v • f v) = fun v => scalar (algebraMap ℝ A (c v)) * f v := by
    funext v; rw [smul_eq_scalar_mul]
  rw [h1, d_mul (GCD.scalar hc') hf, bar_scalar, d_scalar, smul_eq_scalar_mul]
  congr 2
  exact congrArg oneForm (funext fun i => pd_clm (algebraMapCLM ℝ A) hc i v)

theorem d_mapHom {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (φ : A →+* B) (hφ : Continuous φ)
    {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (v : ℤ → ℝ) :
    d (fun v => mapHom φ (f v)) v = mapHom φ (d f v) := by
  ext I
  simp only [d_apply, mapHom_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ => by
    congr 1
    exact pd_clm (AddMonoidHom.toRealLinearMap (φ : A →+ B) hφ) (hf _) i v

theorem GCD.mapHom {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (φ : A →+* B) (hφ : Continuous φ)
    {f : (ℤ → ℝ) → Gr A} (hf : GCD n f) : GCD n fun v => mapHom φ (f v) := fun I =>
  CD.comp (AddMonoidHom.toRealLinearMap (φ : A →+ B) hφ).contDiff (hf I)

end ExteriorDerivative

end Gr
end Bost.An
