import Challenge.BottClass
import Challenge.OrbitCategory
import Challenge.ProperSpace

/-! # Equivariant homology with coefficients in topological K-theory -/

/-! ### `Bost/OrHom/Base.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

/-- The vertex 1 of the simplex on G. -/
instance : Nonempty (Proper.Simplex G) :=
  ⟨⟨fun g => if g = 1 then 1 else 0,fun g => by
      change (0 : ℝ) ≤ if g = 1 then 1 else 0
      split <;> norm_num,
    (Set.finite_singleton 1).subset fun g hg => by
      by_contra h
      exact hg (ite_eq_right h),
    (finsum_eq_single _ 1 fun _ h => ite_eq_right h).trans (ite_eq_left rfl)⟩⟩

/-- The free orbit `G`. -/
def regular (G : Type*) [Group G] : Orbit G where
  T := G
  trans x y := ⟨x*y⁻¹,by change x = x*y⁻¹*y; rw [inv_mul_cancel_right]⟩

/-- An equivariant map from the free orbit to `X`. -/
def zeroWeight (G : Type*) [Group G] (X : Type*) [MulAction G X] [Nonempty X] :
    Weight (regular G) X :=
  ⟨fun t => (show G from t) • (Classical.arbitrary X),fun g t => mul_smul g (show G from t) _⟩

/-- The base point of the balanced product. -/
def unitAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [MulAction G X] [Nonempty X] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Coend 𝕜 G X ι :=
  cell (zeroWeight G X) (Coeff.baseR 𝕜 G (show (regular G).T from (1:G)) ι)

omit [TopologicalSpace X] in
theorem cell_unit {O : Orbit G} (v : Weight O X) {p : Reduced 𝕜 G O.T ι}
    (hp : matrix p = base ι _) : cell v p = unitAt _ _ _ _ :=
  Quot.sound (Rel.pt ⟨O,v,p⟩ _ hp rfl)

omit [BottData 𝕜] [TopologicalSpace X] [Nonempty X] in
theorem cell_eq (x : Coend 𝕜 G X ι) : ∃ (O : Orbit G) (v : Weight O X) (p : Reduced 𝕜 G O.T ι),
    x = cell v p := by
  induction x using Quot.inductionOn with | _ a => exact ⟨_,a.2.1,a.2.2,rfl⟩

/-! ### `Bost/OrHom/Transform.lean` -/

/-- Based maps of the coefficient spaces, natural in the orbit. -/
structure Transform (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] where
  run : ∀ T : Orbit G, Reduced 𝕜 G T.T ι → Reduced 𝕜 G T.T κ
  natural : ∀ {T U : Orbit G} (a : Arrow T U) (p : Reduced 𝕜 G T.T ι),
    Strict.map a.val a.property (run T p) = run U (Strict.map a.val a.property p)
  based : ∀ (T : Orbit G) (p : Reduced 𝕜 G T.T ι), matrix p = base ι _ → matrix (run T p) = base κ _

namespace Transform
variable (u : Transform 𝕜 G ι κ)

/-- The induced map of balanced products. -/
def act : Coend 𝕜 G X ι → Coend 𝕜 G X κ :=
  Quot.lift (fun y => cell y.2.1 (u.run y.1 y.2.2)) (by
    intro a b h
    cases h with
    | bal a v p => exact (cell_bal a v _).trans (congrArg (cell v) (u.natural a p))
    | pt a b ha hb => exact Quot.sound (Rel.pt _ _ (u.based _ _ ha) (u.based _ _ hb)))

omit [TopologicalSpace X] in
theorem unit : u.act (unitAt 𝕜 G X ι) = unitAt _ _ _ _ :=
  cell_unit (zeroWeight G X) (u.based _ (Coeff.baseR 𝕜 G (show (regular G).T from (1:G)) ι) rfl)

omit [Nonempty X] [BottData 𝕜] in
theorem continuous (h : ∀ T, Continuous (u.run T)) : Continuous (u.act (X:=X)) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro T
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_fst.prodMk ((h T).comp continuous_snd)))

omit [Nonempty X] [BottData 𝕜] in
theorem cont_family {A : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    (v : A → Transform 𝕜 G ι κ)
    (hv : ∀ T : Orbit G, Continuous fun z : A × Reduced 𝕜 G T.T ι => (v z.1).run T z.2) :
    Continuous fun z : A × Coend 𝕜 G X ι => (v z.1).act z.2 := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  apply Proper.prod_sigma
  intro T
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_snd.fst.prodMk ((hv T).comp (continuous_fst.prodMk continuous_snd.snd))))

end Transform

end Bost.OrHom

end

/-! ### `Bost/OrHom/Steps.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

/-- Block sum with the reference idempotent of index set `κ`. -/
def padR (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Transform 𝕜 G ι (ι ⊕ κ) where
  run T := extendRR κ (Classical.arbitrary T.T)
  natural a p := extendRR_map a.val a.property _ _ p
  based T p hp := by
    let t := Classical.arbitrary T.T
    rw [base_eq hp (show matrix (Coeff.baseR 𝕜 G t ι) = base ι _ from rfl),Coeff.right_base]
    rfl

/-- The product with the Bott class at the point `v`. -/
def beta (G : Type*) [Group G] (ι : Type) [Fintype ι] [DecidableEq ι] (v : Euclid (B 𝕜)) :
    Transform 𝕜 G ι (Next 𝕜 ι) where
  run _ := spinR v
  natural a p := spinR_map a.val a.property v p
  based T p hp := by
    let t := Classical.arbitrary T.T
    rw [base_eq hp (show matrix (Coeff.baseR 𝕜 G t ι) = base ι _ from rfl),Coeff.spin_base]
    rfl

omit [Nonempty X] in
theorem cont_padR : Continuous ((padR 𝕜 G ι κ).act (X:=X)) :=
  Transform.continuous _ fun _ => extendRR_cont _

omit [Nonempty X] in
theorem cont_beta :
    Continuous fun z : Euclid (B 𝕜) × Coend 𝕜 G X ι => (beta G ι z.1).act z.2 :=
  Transform.cont_family (beta G ι) (fun _ => spinR_cont)

omit [TopologicalSpace X] in
theorem beta_outer {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (x : Coend 𝕜 G X ι) :
    (beta G ι v).act x = unitAt _ _ _ _ := by
  obtain ⟨T,w,p,rfl⟩ := cell_eq x
  change cell w (spinR v p) = _
  rw [Coeff.spin_outer (o:=Classical.arbitrary T.T) hv p]
  exact cell_unit _ rfl

/-! ### `Bost/OrHom/Sphere.lean` -/

/-- Based maps from the cube `I^N` modulo its boundary to the balanced product. -/
abbrev OrbitLoop (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Nonempty X] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N : Type) := Ω^ N (Coend 𝕜 G X ι) (unitAt 𝕜 G X ι)

/-- The homotopy group of the balanced product. -/
abbrev OrbitPi (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Nonempty X] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N : Type) := HomotopyGroup N (Coend 𝕜 G X ι) (unitAt 𝕜 G X ι)

def cls (p : OrbitLoop 𝕜 G X ι N) : OrbitPi 𝕜 G X ι N := Quotient.mk _ p

/-- Block sum of a loop with the reference idempotent. -/
def right (κ : Type) [Fintype κ] [DecidableEq κ] (p : OrbitLoop 𝕜 G X ι N) :
    OrbitLoop 𝕜 G X (ι ⊕ κ) N :=
  post (padR 𝕜 G ι κ).act cont_padR (padR 𝕜 G ι κ).unit p

/-- The product of a loop with the Bott class. -/
def susp (p : OrbitLoop 𝕜 G X ι N) : OrbitLoop 𝕜 G X (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  smash (𝕜:=𝕜) (fun v => (beta G ι v).act) cont_beta (fun _ => Transform.unit _) beta_outer p

end Bost.OrHom

end

/-! ### `Bost/OrHom/Cosets.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
open Coeff
variable {O : Orbit G} {b : O.T}

/-- The orbit `G/U`. -/
def cosets (U : Subgroup G) : Orbit G where
  T := G ⧸ U
  trans x y := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G y x
    exact ⟨g,hg.symm⟩

end Bost.OrHom

end

/-! ### `Bost/OrHom/Subdivision.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
open Proper Proper.Flag

/-- The vertex {1} of the nerve. -/
instance : Nonempty (Nerve G) :=
  ⟨glue ⟨⟨{{1}},fun F hF => by rw [Finset.mem_singleton.mp hF]; exact Finset.singleton_nonempty 1,
    fun A hA B hB => Or.inl (by rw [Finset.mem_singleton.mp hA,Finset.mem_singleton.mp hB])⟩,
    ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩⟩⟩

end Bost.OrHom

end

/-! ### `Bost/Telescope/Tensor.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open Matrix Cyc

def pair (e : ι ≃ κ) := Equiv.sumCongr e e

end Bost.Telescope

end

/-! ### `Bost/Telescope/Width.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]

/-- The matrix sizes at level `a`. One step takes the product with the Bott class and adds a
reference block of the same size. -/
def Width (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] : ℕ → Type
  | 0 => Unit
  | a+1 => Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a)

instance widthFinite (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (a : ℕ) : Fintype (Width 𝕜 a) := by
  induction a with
  | zero => change Fintype Unit; infer_instance
  | succ a ih =>
    letI : Fintype (Width 𝕜 a) := ih
    change Fintype (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a))
    infer_instance

instance widthDec (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (a : ℕ) : DecidableEq (Width 𝕜 a) := by
  induction a with
  | zero => change DecidableEq Unit; infer_instance
  | succ a ih =>
    letI : DecidableEq (Width 𝕜 a) := ih
    change DecidableEq (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a))
    infer_instance

omit [DecidableEq ι] in
theorem nextSize (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (ι : Type) [Fintype ι] :
    Fintype.card (Next 𝕜 ι) = Fintype.card ι * (2 * Fintype.card (BI 𝕜)) := by
  rw [Fintype.card_prod,Fintype.card_sum,two_mul,add_mul,mul_add]

theorem width_step (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (a : ℕ) :
    Fintype.card (Width 𝕜 (a+1)) = 2 * Fintype.card (Next 𝕜 (Width 𝕜 a)) := by
  change Fintype.card (Next 𝕜 (Width 𝕜 a) ⊕ Next 𝕜 (Width 𝕜 a)) = _
  rw [Fintype.card_sum,two_mul]

theorem width_pos (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.c 𝕜)] (a : ℕ) :
    0 < Fintype.card (Width 𝕜 a) := by
  induction a with
  | zero => exact Fintype.card_pos (α:=Unit)
  | succ a ih =>
    rw [width_step,nextSize]
    have h := Fintype.card_pos (α:=BI 𝕜)
    positivity

omit [DecidableEq ι] in
theorem bound_step {a k : ℕ}
    (h : Fintype.card ι ≤ (k+2) * Fintype.card (Width 𝕜 a)) :
    Fintype.card (Next 𝕜 ι) ≤ (k+1) * Fintype.card (Width 𝕜 (a+1)) := by
  rw [width_step,nextSize,nextSize,← mul_assoc (k+1),← mul_assoc ((k+1)*2)]
  exact Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ (show k + 2 ≤ (k+1)*2 by omega)))

def fit {ι κ : Type} [Fintype ι] [Fintype κ] (h : Fintype.card ι ≤ Fintype.card κ) :
    ι ⊕ Fin (Fintype.card κ - Fintype.card ι) ≃ κ :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le h])

/-- The loops in the balanced product at level `a`. -/
abbrev CubeAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) (a : ℕ) :=
  OrbitLoop 𝕜 G X (Width 𝕜 a) (axis 𝕜 j (a+1))

/-- The structure map from level `a` to level `a + 1`. -/
def advance {a : ℕ} (p : CubeAt 𝕜 G X j a) : CubeAt 𝕜 G X j (a+1) :=
  right (Next 𝕜 (Width 𝕜 a)) (susp p)

end Bost.Telescope

end

/-! ### `Bost/Telescope/Smash.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
namespace Bost.Strict
open Spec GenLoop
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {N : Type} [DecidableEq N]
    {A D : Type*} [TopologicalSpace A] [TopologicalSpace D] {a₀ : A} {d₀ : D}
    (f : Euclid (B 𝕜) → A → D)
    (hc : Continuous fun z : Euclid (B 𝕜) × A => f z.1 z.2)
    (hu : ∀ v, f v a₀ = d₀) (ho : ∀ {v}, 1 ≤ ‖v‖ → ∀ x, f v x = d₀)

theorem smash_trans (i : N) (p q : Ω^ N A a₀) :
    smash (𝕜:=𝕜) f hc hu ho (transAt i p q) =
      transAt (.inl i) (smash f hc hu ho p) (smash f hc hu ho q) := by
  apply GenLoop.ext
  intro x
  let l := fun j : N => x (.inl j)
  let r := fun j : B 𝕜 => x (.inr j)
  have hl (s : I) : (fun j : N => Function.update x (.inl i) s (.inl j)) =
      Function.update l i s := by
    ext j
    by_cases h : j = i <;> simp [h,l]
  have hr (s : I) : (fun j : B 𝕜 => Function.update x (.inl i) s (.inr j)) = r := by
    funext j
    simp [r]
  change f (expand 1 r) (transAt i p q l) = _
  simp only [transAt,GenLoop.coe_copy]
  change f (expand 1 r) (if (x (.inl i) : ℝ) ≤ 1 / 2 then _ else _) = _
  split
  · change _ = f (expand 1 (fun j => Function.update x (.inl i) _ (.inr j)))
      (p (fun j => Function.update x (.inl i) _ (.inl j)))
    rw [hl,hr]
  · change _ = f (expand 1 (fun j => Function.update x (.inl i) _ (.inr j)))
      (q (fun j => Function.update x (.inl i) _ (.inl j)))
    rw [hl,hr]

end Bost.Strict

end

/-! ### `Bost/Telescope/Loop.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop

omit [Fintype N] in
theorem susp_hom {p q : OrbitLoop 𝕜 G X ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (susp p) (susp q) :=
  smash_hom (𝕜:=𝕜) (fun v => (beta G ι v).act) cont_beta (fun _ => Transform.unit _) beta_outer h

omit [Fintype N] in
theorem right_hom {p q : OrbitLoop 𝕜 G X ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (right κ p) (right κ q) :=
  post_congr _ _ _ h

variable [DecidableEq N] (i : N) (p q : OrbitLoop 𝕜 G X ι N)

omit [Fintype N] in
theorem right_trans :
    right κ (transAt i p q) = transAt i (right κ p) (right κ q) := by
  apply GenLoop.ext
  intro x
  change (padR 𝕜 G ι κ).act (transAt i p q x) = _
  simp only [transAt,GenLoop.coe_copy]
  split <;> rfl

omit [Fintype N] in
theorem susp_trans :
    susp (transAt i p q) = transAt (.inl i) (susp p) (susp q) :=
  smash_trans (𝕜:=𝕜) (fun v => (beta G ι v).act) cont_beta (fun _ => Transform.unit _) beta_outer i p q

end Bost.Telescope

end

/-! ### `Bost/Telescope/Compatible.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop
variable {A : Type*} [AddCommGroup A]

theorem suspend_concat (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
    susp (transAt i p q) =
      transAt (N:=axis 𝕜 j (a+2)) (Sum.inl i) (susp p) (susp q) := by
  rw [susp_trans]
  exact congrArg (fun d : DecidableEq (axis 𝕜 j (a+1) ⊕ B 𝕜) =>
    @transAt _ _ _ _ d (Sum.inl i) (susp p) (susp q)) (Subsingleton.elim _ _)

/-! ### `Bost/Telescope/Groups.lean` -/

instance nontrivialAxis (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (j : ℤ) (a : ℕ) : Nontrivial (axis 𝕜 j (a+1)) := by
  change Nontrivial (axis 𝕜 j a ⊕ (Fin (BottData.d 𝕜) ⊕ Unit))
  exact ⟨⟨.inr (.inl 0),.inr (.inr ()),by simp⟩⟩

/-- The homotopy group of the balanced product at level `a`. -/
abbrev GroupAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) (a : ℕ) :=
  Additive (HomotopyGroup (axis 𝕜 j (a+1)) (Coend 𝕜 G X (Width 𝕜 a)) (unitAt 𝕜 G X (Width 𝕜 a)))

def element (a : ℕ) (p : CubeAt 𝕜 G X j a) : GroupAt 𝕜 G X j a :=
  Additive.ofMul (cls p)

theorem element_surj (a : ℕ) (x : GroupAt 𝕜 G X j a) : ∃ p, x = element a p := by
  obtain ⟨p,h⟩ := Quotient.exists_rep x.toMul
  exact ⟨p,congrArg Additive.ofMul h.symm⟩

theorem element_hom (a : ℕ) {p q : CubeAt 𝕜 G X j a} (h : GenLoop.Homotopic p q) :
    element a p = element a q := congrArg Additive.ofMul (Quotient.sound h)

variable [NeZero (BottData.d 𝕜)]

theorem element_add (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : CubeAt 𝕜 G X j a) :
    element a (transAt i p q) = element a p + element a q := by
  rw [add_comm (element a p) (element a q)]
  exact congrArg Additive.ofMul (show cls (transAt i p q) = cls q * cls p from
    (HomotopyGroup.mul_spec (i:=i)).symm)

def liftAt (a : ℕ) (v : CubeAt 𝕜 G X j a → A)
    (hv : ∀ {p q}, GenLoop.Homotopic p q → v p = v q)
    (ha : ∀ (i : axis 𝕜 j (a+1)) p q, v (transAt i p q) = v p + v q) :
    GroupAt 𝕜 G X j a →+ A :=
  AddMonoidHom.mk' (fun x => Quotient.lift v (fun _ _ h => hv h) x.toMul) (by
    intro x y
    obtain ⟨p,rfl⟩ := element_surj a x
    obtain ⟨q,rfl⟩ := element_surj a y
    let i := Classical.arbitrary (axis 𝕜 j (a+1))
    rw [← element_add a i p q]
    exact ha i p q)

omit [NeZero (BottData.d 𝕜)] in
theorem advance_hom (a : ℕ) {p q : CubeAt 𝕜 G X j a} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (advance p) (advance q) :=
  right_hom (susp_hom h)

omit [NeZero (BottData.d 𝕜)] in
theorem advance_trans (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : CubeAt 𝕜 G X j a) :
    advance (transAt i p q) =
      transAt (N:=axis 𝕜 j (a+2)) (.inl i) (advance p) (advance q) := by
  unfold advance
  rw [suspend_concat]
  exact right_trans (N:=axis 𝕜 j (a+2)) (.inl i) (susp p) (susp q)

/-- The homomorphism of homotopy groups given by the structure map. -/
def step (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) (a : ℕ) :
    GroupAt 𝕜 G X j a →+ GroupAt 𝕜 G X j (a+1) :=
  liftAt a (fun p => element (a+1) (advance p)) (fun h => element_hom _ (advance_hom a h))
    (fun i p q => by rw [advance_trans]; exact element_add (a+1) _ _ _)

theorem step_element (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    step 𝕜 G X j a (element a p) = element (a+1) (advance p) := rfl

end Bost.Telescope

end

/-! ### `Bost/Telescope/Limit.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop
variable {A : Type*} [AddCommGroup A]
variable [NeZero (BottData.d 𝕜)]

section

variable (𝕜 G X j)

/-- The composite of the structure maps from level `a` to level `b`. -/
def transition (a : ℕ) : ∀ b, a ≤ b → (GroupAt 𝕜 G X j a →+ GroupAt 𝕜 G X j b) :=
  fun _ h => Nat.leRec (motive:=fun b _ => GroupAt 𝕜 G X j a →+ GroupAt 𝕜 G X j b)
    (AddMonoidHom.id _) (fun b _ f => (step 𝕜 G X j b).comp f) h

theorem identity (a : ℕ) : transition 𝕜 G X j a a le_rfl = AddMonoidHom.id _ := by
  unfold transition
  rw [Nat.leRec_self]

theorem successor (a b : ℕ) (h : a ≤ b) :
    transition 𝕜 G X j a (b+1) (Nat.le.step h) =
      (step 𝕜 G X j b).comp (transition 𝕜 G X j a b h) := by
  unfold transition
  exact Nat.leRec_succ _ _ h

/-- The equivariant homology group of `X` in degree `j` with coefficients in the topological K-theory
of the ℓ¹ transport groupoids of the orbits. It is the direct limit of the homotopy groups of the
balanced products along the structure maps. -/
abbrev Limit := AddCommGroup.DirectLimit (GroupAt 𝕜 G X j) (transition 𝕜 G X j)

end

end Bost.Telescope

end

/-! ### `Bost/Telescope/Assembly.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop
variable {A : Type*} [AddCommGroup A]
variable [NeZero (BottData.d 𝕜)]

instance : NeZero (BottData.d ℂ) := ⟨by change (1 : ℕ) ≠ 0; decide⟩

instance : NeZero (BottData.d ℝ) := ⟨by change (7 : ℕ) ≠ 0; decide⟩

instance : NeZero (BottData.c ℂ) := ⟨by change (1 : ℕ) ≠ 0; decide⟩

instance : NeZero (BottData.c ℝ) := ⟨by change (8 : ℕ) ≠ 0; decide⟩

end Bost.Telescope

end
