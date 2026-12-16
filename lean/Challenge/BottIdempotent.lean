import Challenge.L1Algebra

/-! # Bott idempotents and matrices over the ℓ¹ transport groupoid -/

/-! ### `Bost/KDefs.lean` -/

noncomputable section
open scoped BigOperators Matrix Kronecker unitInterval Topology
namespace Bost
universe u v w

section Clutch

variable {S : Type*} [Ring S]

/-- `w(a,a') = [[1,a],[0,1]] [[1,0],[-a',1]] [[1,a],[0,1]] [[0,-1],[1,0]]`. -/
def wMat (a a' : S) : Matrix (Fin 2) (Fin 2) S :=
  !![1, a; 0, 1] * !![1, 0; -a', 1] * !![1, a; 0, 1] * !![0, -1; 1, 0]

/-- The inverse of `wMat a a'`. -/
def wInv (a a' : S) : Matrix (Fin 2) (Fin 2) S :=
  !![0, 1; -1, 0] * !![1, -a; 0, 1] * !![1, 0; a', 1] * !![1, -a; 0, 1]

/-- The idempotent `w diag(1,0) w⁻¹`. -/
def clutch (a a' : S) : Matrix (Fin 2) (Fin 2) S :=
  wMat a a' * !![1, 0; 0, 0] * wInv a a'

theorem diag10_idem : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) S) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
  rw [Matrix.mul_fin_two]
  congr! <;> simp

theorem wInv_mul_wMat (a a' : S) : wInv a a' * wMat a a' = 1 := by
  simp only [wMat, wInv, Matrix.mul_fin_two, Matrix.one_fin_two]
  congr! <;> noncomm_ring

theorem clutch_idem (a a' : S) : clutch a a' * clutch a a' = clutch a a' := by
  calc clutch a a' * clutch a a'
      = wMat a a' * !![1, 0; 0, 0] * (wInv a a' * wMat a a') * !![1, 0; 0, 0] * wInv a a' := by
        simp only [clutch, Matrix.mul_assoc]
    _ = clutch a a' := by
        rw [wInv_mul_wMat, Matrix.mul_one, Matrix.mul_assoc (wMat a a'), diag10_idem, clutch]

theorem clutch_inv {a a' : S} (h : a * a' = 1) (h' : a' * a = 1) : clutch a a' = !![1, 0; 0, 0] := by
  have hw : wMat a a' = !![a, 0; 0, a'] := by
    simp only [wMat, Matrix.mul_fin_two]
    congr! <;> simp [mul_add, add_mul, mul_assoc, h, h']
  have hw' : wInv a a' = !![a', 0; 0, a] := by
    simp only [wInv, Matrix.mul_fin_two]
    congr! <;> simp [mul_add, add_mul, mul_assoc, h, h']
  rw [clutch, hw, hw', Matrix.mul_fin_two, Matrix.mul_fin_two]
  congr! <;> simp [h]

theorem clutch_one_one : clutch (1 : S) 1 = !![1, 0; 0, 0] := clutch_inv (one_mul 1) (one_mul 1)

theorem _root_.Continuous.clutch [TopologicalSpace S] [IsTopologicalRing S] {Z : Type*}
    [TopologicalSpace Z] {a a' : Z → S} (h : Continuous a) (h' : Continuous a') :
    Continuous fun z => clutch (a z) (a' z) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Bost.clutch, wMat, wInv, Matrix.mul_fin_two] <;> fun_prop

end Clutch

/-- The clutching function of the Bott bundle: a continuous family of invertible matrices over
`ℝ^d`, equal to the identity outside a compact set. -/
class BottData (𝕜 : Type) [RCLike 𝕜] where
  /-- `d + 1` is the period -/
  d : ℕ
  /-- the matrix size -/
  c : ℕ
  Y : (Fin d → ℝ) → Matrix (Fin c) (Fin c) 𝕜
  Y' : (Fin d → ℝ) → Matrix (Fin c) (Fin c) 𝕜
  cont_Y : Continuous Y
  cont_Y' : Continuous Y'
  mul_Y' : ∀ v, Y v * Y' v = 1
  Y'_mul : ∀ v, Y' v * Y v = 1
  one_of_large : ∀ v, 1 ≤ ‖v‖ → Y v = 1
  one_of_large' : ∀ v, 1 ≤ ‖v‖ → Y' v = 1

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]

/-- The period: `2` for `ℂ`, `8` for `ℝ`. -/
abbrev bdim : ℕ := BottData.d 𝕜 + 1

/-- The parameter space `ℝ^(d+1) = ℝ^d × ℝ` of the Bott element. -/
abbrev BR : Type := (Fin (BottData.d 𝕜) → ℝ) × ℝ

/-- The index set of the matrices of the Bott element. -/
abbrev BI : Type := Fin 2 × Fin (BottData.c 𝕜)

/-- The cut-off `max 0 (min 1 (1/2 + x))`. -/
def ramp (x : ℝ) : ℝ := max 0 (min 1 (1 / 2 + x))

/-- The Bott idempotent on `ℝ^d × ℝ`. -/
def bottE (r : BR 𝕜) : Matrix (BI 𝕜) (BI 𝕜) 𝕜 :=
  Matrix.comp _ _ _ _ _ (clutch (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y r.1 - 1))
    (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y' r.1 - 1)))

/-- The base idempotent `diag(1,0)`. -/
def bottE0 : Matrix (BI 𝕜) (BI 𝕜) 𝕜 := Matrix.comp _ _ _ _ _ !![1, 0; 0, 0]

theorem continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

theorem ramp_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : ramp x = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem ramp_of_le {x : ℝ} (h : x ≤ -(1 / 2)) : ramp x = 0 := by
  rw [ramp, max_eq_left]; exact (min_le_right _ _).trans (by linarith)

theorem bottE_idem (r : BR 𝕜) : bottE 𝕜 r * bottE 𝕜 r = bottE 𝕜 r := by
  have := congrArg (Matrix.compRingEquiv (Fin 2) (Fin (BottData.c 𝕜)) 𝕜)
    (clutch_idem (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y r.1 - 1))
      (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y' r.1 - 1)))
  rwa [map_mul] at this

theorem bottE0_idem : bottE0 𝕜 * bottE0 𝕜 = bottE0 𝕜 := by
  have := congrArg (Matrix.compRingEquiv (Fin 2) (Fin (BottData.c 𝕜)) 𝕜) diag10_idem
  rwa [map_mul] at this

theorem continuous_bottE : Continuous (bottE 𝕜) := by
  have h1 : Continuous fun r : BR 𝕜 => clutch
      (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y r.1 - 1))
      (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y' r.1 - 1)) := by
    have hr : Continuous fun r : BR 𝕜 => ((ramp (-r.2) : ℝ) : 𝕜) :=
      RCLike.continuous_ofReal.comp (continuous_ramp.comp continuous_snd.neg)
    exact Continuous.clutch
      (continuous_const.add (hr.smul ((BottData.cont_Y.comp continuous_fst).sub continuous_const)))
      (continuous_const.add (hr.smul ((BottData.cont_Y'.comp continuous_fst).sub continuous_const)))
  exact continuous_matrix fun i j => (h1.matrix_elem i.1 j.1).matrix_elem i.2 j.2

theorem bottE_eq_of_large (r : BR 𝕜) (h : 1 ≤ ‖r‖) : bottE 𝕜 r = bottE0 𝕜 := by
  unfold bottE bottE0
  congr 1
  rw [Prod.norm_def, le_max_iff] at h
  rcases h with h | h
  · rw [BottData.one_of_large _ h, BottData.one_of_large' _ h]
    simpa using clutch_one_one
  · rw [Real.norm_eq_abs, le_abs] at h
    rcases h with h | h
    · rw [ramp_of_le (by linarith)]
      simpa using clutch_one_one
    · rw [ramp_of_ge (by linarith)]
      simpa using clutch_inv (BottData.mul_Y' r.1) (BottData.Y'_mul r.1)

section SKron

variable {𝕜 : Type*} [Field 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
variable {ι κ : Type*}

/-- The tensor product `p ⊗ e` of a matrix over the algebra `A` and a scalar matrix. -/
def skron (p : Matrix ι ι A) (e : Matrix κ κ 𝕜) : Matrix (ι × κ) (ι × κ) A :=
  fun x y => e x.2 y.2 • p x.1 y.1

theorem skron_apply (p : Matrix ι ι A) (e : Matrix κ κ 𝕜) (x y) :
    skron p e x y = e x.2 y.2 • p x.1 y.1 := rfl

theorem skron_mul [Fintype ι] [Fintype κ] (p p' : Matrix ι ι A) (e e' : Matrix κ κ 𝕜) :
    skron p e * skron p' e' = skron (p * p') (e * e') := by
  ext x y
  simp only [Matrix.mul_apply, skron_apply, Fintype.sum_prod_type, Finset.sum_smul,
    Finset.smul_sum, smul_mul_smul_comm]

theorem skron_add (p p' : Matrix ι ι A) (e : Matrix κ κ 𝕜) :
    skron (p + p') e = skron p e + skron p' e := by
  ext x y; simp [skron_apply]

@[simp] theorem skron_zero (e : Matrix κ κ 𝕜) : skron (0 : Matrix ι ι A) e = 0 := by
  ext x y; simp [skron_apply]

end SKron

section Ctrl

variable {G : Type*} [Group G] {X : Type*} [MulAction G X] {R : Type*} [NormedRing R]
variable {ι : Type*}

/-- Zero propagation: a coefficient at `g` from `j` to `i` is allowed only if `l i = g • l j`. -/
def Ctrl (l : ι → X) (A : Matrix ι ι (Ell1 G R)) : Prop :=
  ∀ i j g, A i j g ≠ 0 → l i = g • l j

theorem Ctrl.zero (l : ι → X) : Ctrl l (0 : Matrix ι ι (Ell1 G R)) := fun _ _ _ h => absurd rfl h

theorem Ctrl.one [DecidableEq ι] (l : ι → X) : Ctrl l (1 : Matrix ι ι (Ell1 G R)) := by
  classical
  intro i j g h
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Ell1.one_apply] at h
    have : g = 1 := by by_contra hg; exact h (ite_eq_right hg)
    rw [this, one_smul]
  · rw [Matrix.one_apply_ne hij] at h
    exact absurd rfl h

theorem Ctrl.add {l : ι → X} {A B : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) (hB : Ctrl l B) :
    Ctrl l (A + B) := by
  intro i j g h
  by_cases h1 : A i j g = 0
  · refine hB i j g fun h2 => h ?_
    rw [Matrix.add_apply, Ell1.add_apply, h1, h2, add_zero]
  · exact hA i j g h1

theorem Ctrl.neg {l : ι → X} {A : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) : Ctrl l (-A) := by
  intro i j g h
  refine hA i j g fun h2 => h ?_
  rw [Matrix.neg_apply, Ell1.neg_apply, h2, neg_zero]

theorem Ctrl.sub {l : ι → X} {A B : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) (hB : Ctrl l B) :
    Ctrl l (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem Ctrl.skron {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] [CompleteSpace R] {κ : Type*}
    {l : ι → X} {A : Matrix ι ι (Ell1 G R)} (hA : Ctrl l A) (e : Matrix κ κ 𝕜) :
    Ctrl (fun x : ι × κ => l x.1) (Bost.skron A e) := by
  intro x y g h
  refine hA x.1 y.1 g fun h2 => h ?_
  rw [skron_apply, Ell1.smul_apply, h2, smul_zero]

theorem Ctrl.fromBlocks {κ : Type*} {l : ι → X} {l' : κ → X} {A : Matrix ι ι (Ell1 G R)}
    {B : Matrix κ κ (Ell1 G R)} (hA : Ctrl l A) (hB : Ctrl l' B) :
    Ctrl (Sum.elim l l') (Matrix.fromBlocks A 0 0 B) := by
  rintro (i | i) (j | j) g h
  · exact hA i j g h
  · exact absurd rfl h
  · exact absurd rfl h
  · exact hB i j g h

end Ctrl

variable (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MulAction G X]
variable (V : Type w) [TopologicalSpace V]
namespace Cyc
variable {𝕜 G X V}
variable {W : Type*} [TopologicalSpace W] {X' : Type*} [TopologicalSpace X'] [MulAction G X']

/-- Multiplication by the Bott class: `p ↦ p ⊗ e + (1 - p) ⊗ e₀`. -/
def bottMat {ι : Type*} [DecidableEq ι] (p : Matrix ι ι (Ell1 G 𝕜)) (r : BR 𝕜) :
    Matrix (ι × BI 𝕜) (ι × BI 𝕜) (Ell1 G 𝕜) :=
  fun x y => bottE 𝕜 r x.2 y.2 • p x.1 y.1 + bottE0 𝕜 x.2 y.2 • (1 - p) x.1 y.1

theorem bottMat_eq {ι : Type*} [DecidableEq ι] (p : Matrix ι ι (Ell1 G 𝕜)) (r : BR 𝕜) :
    bottMat p r = skron p (bottE 𝕜 r) + skron (1 - p) (bottE0 𝕜) := rfl

theorem bottMat_idem {ι : Type*} [DecidableEq ι] [Fintype ι] {p : Matrix ι ι (Ell1 G 𝕜)}
    (hp : p * p = p) (r : BR 𝕜) : bottMat p r * bottMat p r = bottMat p r := by
  have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have h2 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h3 : (1 - p) * (1 - p) = 1 - p := by rw [mul_sub, mul_one, h2, sub_zero]
  simp only [bottMat_eq, mul_add, add_mul, skron_mul, hp, h1, h2, h3, bottE_idem, bottE0_idem,
    skron_zero, add_zero, zero_add]

theorem bottMat_of_large {ι : Type*} [DecidableEq ι] (p : Matrix ι ι (Ell1 G 𝕜)) {r : BR 𝕜}
    (h : 1 ≤ ‖r‖) : bottMat p r = skron 1 (bottE0 𝕜) := by
  rw [bottMat_eq, bottE_eq_of_large 𝕜 r h, ← skron_add, add_sub_cancel]

theorem continuous_bottMat {ι : Type*} [DecidableEq ι] {Z : Type*} [TopologicalSpace Z]
    {p : Z → Matrix ι ι (Ell1 G 𝕜)} {r : Z → BR 𝕜} (hp : Continuous p) (hr : Continuous r) :
    Continuous fun z => bottMat (p z) (r z) := by
  refine continuous_matrix fun x y => ?_
  have h1 := (hp.matrix_elem x.1 y.1)
  have h2 := ((continuous_bottE 𝕜).comp hr).matrix_elem x.2 y.2
  have h3 : Continuous fun z => (1 - p z) x.1 y.1 :=
    (continuous_const.sub hp).matrix_elem x.1 y.1
  exact (h2.smul h1).add (h3.const_smul (bottE0 𝕜 x.2 y.2))

theorem ctrl_bottMat {ι : Type*} [DecidableEq ι] {l : ι → X} {p : Matrix ι ι (Ell1 G 𝕜)}
    (hp : Ctrl l p) (r : BR 𝕜) : Ctrl (fun x : ι × BI 𝕜 => l x.1) (bottMat p r) :=
  (hp.skron _).add (((Ctrl.one l).sub hp).skron _)

end Cyc

/-- Finitely supported probability vectors on `G`, the infinite simplex with vertex set `G`. -/
def EFin : Type u := {f : G → ℝ // (∀ g, 0 ≤ f g) ∧ f.support.Finite ∧ ∑ᶠ g, f g = 1}

instance : TopologicalSpace (EFin G) := instTopologicalSpaceSubtype

instance : MulAction G (EFin G) where
  smul g f := ⟨fun h => f.1 (g⁻¹ * h), fun _ => f.2.1 _,
    f.2.2.1.preimage (mul_right_injective g⁻¹).injOn,
    (finsum_comp_equiv (Equiv.mulLeft g⁻¹)).trans f.2.2.2⟩
  one_smul f := Subtype.ext (funext fun h => by
    change f.1 (1⁻¹ * h) = f.1 h; rw [inv_one, one_mul])
  mul_smul g h f := Subtype.ext (funext fun k => by
    change f.1 ((g * h)⁻¹ * k) = f.1 (h⁻¹ * (g⁻¹ * k)); rw [mul_inv_rev, mul_assoc])

end Bost

end
