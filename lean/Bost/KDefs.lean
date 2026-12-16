import Bost.Ell1

/-!
# Labelled idempotent families, `K`-groups, Bott multiplication and assembly

* `Cyc 𝕜 G X V`: a pair of continuous families, parametrised by `V`, of idempotent matrices over
  `ℓ¹(G; 𝕜)`, whose matrix coordinates are labelled by points of the `G`-space `X` (labels vary
  continuously with the parameter).  A coefficient at `g` from coordinate `j` to coordinate `i` is
  allowed only if `lab i = g • lab j`.  The two families agree outside a compact subset of `V`.
* `KC 𝕜 G X V`: the resulting `K`-group with compact supports.
* `KC.bott`: multiplication by the Bott class.
* `KGeom 𝕜 G X j`: the Bott-periodised group in degree `j : ℤ`.
* `KGeom.map`: functoriality in `X`; for `X → pt` this is the assembly map.
-/

open scoped BigOperators Matrix Kronecker unitInterval Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Bost

universe u v w

/-! ## The clutching construction -/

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

theorem wMat_mul_wInv (a a' : S) : wMat a a' * wInv a a' = 1 := by
  simp only [wMat, wInv, Matrix.mul_fin_two, Matrix.one_fin_two]
  congr! <;> noncomm_ring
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
theorem clutch_map {T : Type*} [Ring T] (f : S →+* T) (a a' : S) :
    (clutch a a').map f = clutch (f a) (f a') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clutch, wMat, wInv, Matrix.mul_fin_two]

theorem _root_.Continuous.clutch [TopologicalSpace S] [IsTopologicalRing S] {Z : Type*}
    [TopologicalSpace Z] {a a' : Z → S} (h : Continuous a) (h' : Continuous a') :
    Continuous fun z => clutch (a z) (a' z) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Bost.clutch, wMat, wInv, Matrix.mul_fin_two] <;> fun_prop

end Clutch

/-! ## The Bott element -/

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

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _
theorem ramp_le_one (x : ℝ) : ramp x ≤ 1 := max_le zero_le_one (min_le_left _ _)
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

/-! ## Tensoring with scalar matrices -/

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

theorem skron_sub (p p' : Matrix ι ι A) (e : Matrix κ κ 𝕜) :
    skron (p - p') e = skron p e - skron p' e := by
  ext x y; simp [skron_apply, smul_sub]

@[simp] theorem skron_zero (e : Matrix κ κ 𝕜) : skron (0 : Matrix ι ι A) e = 0 := by
  ext x y; simp [skron_apply]

end SKron

/-! ## Control by labels -/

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

theorem Ctrl.reindex {κ : Type*} (e : ι ≃ κ) {l : ι → X} {A : Matrix ι ι (Ell1 G R)}
    (hA : Ctrl l A) : Ctrl (fun k => l (e.symm k)) (Matrix.reindex e e A) :=
  fun i j g h => hA (e.symm i) (e.symm j) g h

theorem Ctrl.fromBlocks {κ : Type*} {l : ι → X} {l' : κ → X} {A : Matrix ι ι (Ell1 G R)}
    {B : Matrix κ κ (Ell1 G R)} (hA : Ctrl l A) (hB : Ctrl l' B) :
    Ctrl (Sum.elim l l') (Matrix.fromBlocks A 0 0 B) := by
  rintro (i | i) (j | j) g h
  · exact hA i j g h
  · exact absurd rfl h
  · exact absurd rfl h
  · exact hB i j g h

end Ctrl

/-! ## Cycles -/

variable (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MulAction G X]
variable (V : Type w) [TopologicalSpace V]

/-- A cycle: two idempotent families with the same labels which agree outside a compact set. -/
structure Cyc where
  n : ℕ
  p : V → Matrix (Fin n) (Fin n) (Ell1 G 𝕜)
  q : V → Matrix (Fin n) (Fin n) (Ell1 G 𝕜)
  lab : Fin n → V → X
  cont_p : Continuous p
  cont_q : Continuous q
  cont_lab : ∀ i, Continuous (lab i)
  idem_p : ∀ z, p z * p z = p z
  idem_q : ∀ z, q z * q z = q z
  ctrl_p : ∀ z i j g, p z i j g ≠ 0 → lab i z = g • lab j z
  ctrl_q : ∀ z i j g, q z i j g ≠ 0 → lab i z = g • lab j z
  agree : ∃ K : Set V, IsCompact K ∧ ∀ z, z ∉ K → p z = q z

namespace Cyc
variable {𝕜 G X V}
variable {W : Type*} [TopologicalSpace W] {X' : Type*} [TopologicalSpace X'] [MulAction G X']

/-- Block sum. -/
def add (c c' : Cyc 𝕜 G X V) : Cyc 𝕜 G X V where
  n := c.n + c'.n
  p z := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (c.p z) 0 0 (c'.p z))
  q z := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (c.q z) 0 0 (c'.q z))
  lab i z := Sum.elim (fun i => c.lab i z) (fun i => c'.lab i z) (finSumFinEquiv.symm i)
  cont_p := (c.cont_p.matrix_fromBlocks continuous_const continuous_const c'.cont_p).matrix_reindex _ _
  cont_q := (c.cont_q.matrix_fromBlocks continuous_const continuous_const c'.cont_q).matrix_reindex _ _
  cont_lab i := by
    generalize finSumFinEquiv.symm i = k
    rcases k with k | k
    · exact c.cont_lab k
    · exact c'.cont_lab k
  idem_p z := by
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, c.idem_p,
      c'.idem_p]
  idem_q z := by
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, c.idem_q,
      c'.idem_q]
  ctrl_p z i j g h := by
    have := (Ctrl.fromBlocks (l := fun i => c.lab i z) (l' := fun i => c'.lab i z)
      (c.ctrl_p z) (c'.ctrl_p z)) _ _ g h
    generalize finSumFinEquiv.symm i = a at this ⊢
    generalize finSumFinEquiv.symm j = b at this ⊢
    rcases a with a | a <;> rcases b with b | b <;> exact this
  ctrl_q z i j g h := by
    have := (Ctrl.fromBlocks (l := fun i => c.lab i z) (l' := fun i => c'.lab i z)
      (c.ctrl_q z) (c'.ctrl_q z)) _ _ g h
    generalize finSumFinEquiv.symm i = a at this ⊢
    generalize finSumFinEquiv.symm j = b at this ⊢
    rcases a with a | a <;> rcases b with b | b <;> exact this
  agree := by
    obtain ⟨K, hK, h⟩ := c.agree
    obtain ⟨K', hK', h'⟩ := c'.agree
    refine ⟨K ∪ K', hK.union hK', fun z hz => ?_⟩
    rw [h z fun hh => hz (Or.inl hh), h' z fun hh => hz (Or.inr hh)]

/-- Pull back along a proper map of parameter spaces. -/
def comap (f : W → V) (hf : IsProperMap f) (c : Cyc 𝕜 G X V) : Cyc 𝕜 G X W where
  n := c.n
  p z := c.p (f z)
  q z := c.q (f z)
  lab i z := c.lab i (f z)
  cont_p := c.cont_p.comp hf.continuous
  cont_q := c.cont_q.comp hf.continuous
  cont_lab i := (c.cont_lab i).comp hf.continuous
  idem_p z := c.idem_p _
  idem_q z := c.idem_q _
  ctrl_p z := c.ctrl_p _
  ctrl_q z := c.ctrl_q _
  agree := by
    obtain ⟨K, hK, h⟩ := c.agree
    exact ⟨f ⁻¹' K, hf.isCompact_preimage hK, fun z hz => h _ hz⟩

/-- Push labels forward along a continuous equivariant map. -/
def map (f : X → X') (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (c : Cyc 𝕜 G X V) : Cyc 𝕜 G X' V where
  n := c.n
  p := c.p
  q := c.q
  lab i z := f (c.lab i z)
  cont_p := c.cont_p
  cont_q := c.cont_q
  cont_lab i := hf.comp (c.cont_lab i)
  idem_p := c.idem_p
  idem_q := c.idem_q
  ctrl_p z i j g h := by rw [c.ctrl_p z i j g h, he]
  ctrl_q z i j g h := by rw [c.ctrl_q z i j g h, he]
  agree := c.agree

/-- `c` and `c'` are the same up to a bijection of the coordinates. -/
def Iso (c c' : Cyc 𝕜 G X V) : Prop :=
  ∃ e : Fin c.n ≃ Fin c'.n, (∀ z i j, c.p z i j = c'.p z (e i) (e j)) ∧
    (∀ z i j, c.q z i j = c'.q z (e i) (e j)) ∧ ∀ z i, c.lab i z = c'.lab (e i) z

theorem isProperMap_prodMk_right (s : I) : IsProperMap (fun z : V => (z, s)) := by
  refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft s, ?_⟩
  have : Set.range (fun z : V => (z, s)) = Prod.snd ⁻¹' {s} := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [this]
  exact isClosed_singleton.preimage continuous_snd

/-- The cycle at time `s` of a homotopy. -/
def at' (H : Cyc 𝕜 G X (V × I)) (s : I) : Cyc 𝕜 G X V :=
  H.comap (fun z => (z, s)) (isProperMap_prodMk_right s)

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

/-- The numbering of the coordinates of the Bott product. -/
def bottEquiv (n : ℕ) : Fin n × BI 𝕜 ≃ Fin (n * (2 * BottData.c 𝕜)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The product of a cycle with the Bott class. -/
def bott (c : Cyc 𝕜 G X V) : Cyc 𝕜 G X (V × BR 𝕜) where
  n := c.n * (2 * BottData.c 𝕜)
  p z := Matrix.reindex (bottEquiv c.n) (bottEquiv c.n) (bottMat (c.p z.1) z.2)
  q z := Matrix.reindex (bottEquiv c.n) (bottEquiv c.n) (bottMat (c.q z.1) z.2)
  lab i z := c.lab ((bottEquiv (𝕜 := 𝕜) c.n).symm i).1 z.1
  cont_p := (continuous_bottMat (c.cont_p.comp continuous_fst) continuous_snd).matrix_reindex _ _
  cont_q := (continuous_bottMat (c.cont_q.comp continuous_fst) continuous_snd).matrix_reindex _ _
  cont_lab i := (c.cont_lab _).comp continuous_fst
  idem_p z := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, bottMat_idem (c.idem_p z.1)]
  idem_q z := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, bottMat_idem (c.idem_q z.1)]
  ctrl_p z := (ctrl_bottMat (l := fun i => c.lab i z.1) (c.ctrl_p z.1) z.2).reindex _
  ctrl_q z := (ctrl_bottMat (l := fun i => c.lab i z.1) (c.ctrl_q z.1) z.2).reindex _
  agree := by
    obtain ⟨K, hK, h⟩ := c.agree
    refine ⟨K ×ˢ Metric.closedBall 0 1, hK.prod (isCompact_closedBall _ _), fun z hz => ?_⟩
    congr 1
    by_cases h1 : z.1 ∈ K
    · have h2 : 1 ≤ ‖z.2‖ := by
        by_contra h2
        exact hz ⟨h1, by simpa using (not_le.1 h2).le⟩
      rw [bottMat_of_large _ h2, bottMat_of_large _ h2]
    · rw [h _ h1]

theorem Iso.refl (c : Cyc 𝕜 G X V) : c.Iso c :=
  ⟨Equiv.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Isomorphisms may be given between other numberings of the coordinates. -/
theorem Iso.of_equiv {c c' : Cyc 𝕜 G X V} {ι : Type*} (a : ι ≃ Fin c.n) (b : ι ≃ Fin c'.n)
    (hp : ∀ z i j, c.p z (a i) (a j) = c'.p z (b i) (b j))
    (hq : ∀ z i j, c.q z (a i) (a j) = c'.q z (b i) (b j))
    (hl : ∀ z i, c.lab (a i) z = c'.lab (b i) z) : c.Iso c' := by
  refine ⟨a.symm.trans b, fun z i j => ?_, fun z i j => ?_, fun z i => ?_⟩
  · simpa using hp z (a.symm i) (a.symm j)
  · simpa using hq z (a.symm i) (a.symm j)
  · simpa using hl z (a.symm i)

theorem Iso.comap {c c' : Cyc 𝕜 G X V} (h : c.Iso c') (f : W → V) (hf : IsProperMap f) :
    (c.comap f hf).Iso (c'.comap f hf) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  exact ⟨e, fun z => h1 _, fun z => h2 _, fun z => h3 _⟩

theorem Iso.map {c c' : Cyc 𝕜 G X V} (h : c.Iso c') (f : X → X') (hf : Continuous f)
    (he : ∀ (g : G) x, f (g • x) = g • f x) : (c.map f hf he).Iso (c'.map f hf he) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  exact ⟨e, h1, h2, fun z i => congrArg f (h3 z i)⟩

theorem bottMat_congr {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι → κ)
    (he : Function.Injective e) {p : Matrix ι ι (Ell1 G 𝕜)} {p' : Matrix κ κ (Ell1 G 𝕜)}
    (h : ∀ i j, p i j = p' (e i) (e j)) (r : BR 𝕜) (x y : ι × BI 𝕜) :
    bottMat p r x y = bottMat p' r (e x.1, x.2) (e y.1, y.2) := by
  simp only [bottMat, Matrix.sub_apply, h, Matrix.one_apply, he.eq_iff]

theorem add_p_apply (c c' : Cyc 𝕜 G X V) (z : V) (x y : Fin c.n ⊕ Fin c'.n) :
    (c.add c').p z (finSumFinEquiv x) (finSumFinEquiv y) =
      Matrix.fromBlocks (c.p z) 0 0 (c'.p z) x y := by
  change Matrix.fromBlocks (c.p z) 0 0 (c'.p z) _ _ = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem add_q_apply (c c' : Cyc 𝕜 G X V) (z : V) (x y : Fin c.n ⊕ Fin c'.n) :
    (c.add c').q z (finSumFinEquiv x) (finSumFinEquiv y) =
      Matrix.fromBlocks (c.q z) 0 0 (c'.q z) x y := by
  change Matrix.fromBlocks (c.q z) 0 0 (c'.q z) _ _ = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem add_lab_apply (c c' : Cyc 𝕜 G X V) (z : V) (x : Fin c.n ⊕ Fin c'.n) :
    (c.add c').lab (finSumFinEquiv x) z =
      Sum.elim (fun i => c.lab i z) (fun i => c'.lab i z) x := by
  change Sum.elim (fun i => c.lab i z) (fun i => c'.lab i z) _ = _
  rw [Equiv.symm_apply_apply]

theorem bott_p_apply (c : Cyc 𝕜 G X V) (z : V × BR 𝕜) (x y : Fin c.n × BI 𝕜) :
    c.bott.p z (bottEquiv c.n x) (bottEquiv c.n y) = bottMat (c.p z.1) z.2 x y := by
  change bottMat (c.p z.1) z.2 ((bottEquiv c.n).symm _) ((bottEquiv c.n).symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem bott_q_apply (c : Cyc 𝕜 G X V) (z : V × BR 𝕜) (x y : Fin c.n × BI 𝕜) :
    c.bott.q z (bottEquiv c.n x) (bottEquiv c.n y) = bottMat (c.q z.1) z.2 x y := by
  change bottMat (c.q z.1) z.2 ((bottEquiv c.n).symm _) ((bottEquiv c.n).symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem bott_lab_apply (c : Cyc 𝕜 G X V) (z : V × BR 𝕜) (x : Fin c.n × BI 𝕜) :
    c.bott.lab (bottEquiv c.n x) z = c.lab x.1 z.1 := by
  change c.lab ((bottEquiv (𝕜 := 𝕜) c.n).symm _).1 z.1 = _
  rw [Equiv.symm_apply_apply]

theorem Iso.bott {c c' : Cyc 𝕜 G X V} (h : c.Iso c') : c.bott.Iso c'.bott := by
  obtain ⟨e, h1, h2, h3⟩ := h
  refine Iso.of_equiv (c := c.bott) (c' := c'.bott) (bottEquiv c.n)
    ((Equiv.prodCongr e (Equiv.refl _)).trans (bottEquiv c'.n)) (fun z i j => ?_) (fun z i j => ?_)
    fun z i => ?_
  · exact (bott_p_apply c z i j).trans
      ((bottMat_congr e e.injective (h1 z.1) z.2 i j).trans (bott_p_apply c' z _ _).symm)
  · exact (bott_q_apply c z i j).trans
      ((bottMat_congr e e.injective (h2 z.1) z.2 i j).trans (bott_q_apply c' z _ _).symm)
  · exact (bott_lab_apply c z i).trans ((h3 z.1 i.1).trans (bott_lab_apply c' z (e i.1, i.2)).symm)

theorem bottMat_fromBlocks {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (p : Matrix ι ι (Ell1 G 𝕜)) (p' : Matrix κ κ (Ell1 G 𝕜)) (r : BR 𝕜)
    (x y : ι × BI 𝕜 ⊕ κ × BI 𝕜) :
    bottMat (Matrix.fromBlocks p 0 0 p') r ((Equiv.sumProdDistrib ι κ (BI 𝕜)).symm x)
      ((Equiv.sumProdDistrib ι κ (BI 𝕜)).symm y) =
      Matrix.fromBlocks (bottMat p r) 0 0 (bottMat p' r) x y := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp [bottMat, Matrix.sub_apply, Matrix.one_apply]

theorem bott_add (c c' : Cyc 𝕜 G X V) : (c.add c').bott.Iso (c.bott.add c'.bott) := by
  refine Iso.of_equiv (c := (c.add c').bott) (c' := c.bott.add c'.bott)
    (ι := Fin c.n × BI 𝕜 ⊕ Fin c'.n × BI 𝕜)
    ((Equiv.sumProdDistrib _ _ _).symm.trans
      ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans (bottEquiv (c.n + c'.n))))
    ((Equiv.sumCongr (bottEquiv c.n) (bottEquiv c'.n)).trans finSumFinEquiv)
    (fun z i j => ?_) (fun z i j => ?_) fun z i => ?_
  · refine (bott_p_apply (c.add c') z _ _).trans (((bottMat_congr finSumFinEquiv
      finSumFinEquiv.injective (fun i j => (add_p_apply c c' z.1 i j).symm) z.2 _ _).symm.trans
        (bottMat_fromBlocks (c.p z.1) (c'.p z.1) z.2 i j)).trans
          (Eq.trans ?_ (add_p_apply c.bott c'.bott z _ _).symm))
    rcases i with i | i <;> rcases j with j | j
    · exact (bott_p_apply c z i j).symm
    · rfl
    · rfl
    · exact (bott_p_apply c' z i j).symm
  · refine (bott_q_apply (c.add c') z _ _).trans (((bottMat_congr finSumFinEquiv
      finSumFinEquiv.injective (fun i j => (add_q_apply c c' z.1 i j).symm) z.2 _ _).symm.trans
        (bottMat_fromBlocks (c.q z.1) (c'.q z.1) z.2 i j)).trans
          (Eq.trans ?_ (add_q_apply c.bott c'.bott z _ _).symm))
    rcases i with i | i <;> rcases j with j | j
    · exact (bott_q_apply c z i j).symm
    · rfl
    · rfl
    · exact (bott_q_apply c' z i j).symm
  · refine (bott_lab_apply (c.add c') z _).trans (Eq.trans ?_ (add_lab_apply c.bott c'.bott z _).symm)
    refine (add_lab_apply c c' z.1 _).trans ?_
    rcases i with i | i
    · exact (bott_lab_apply c z i).symm
    · exact (bott_lab_apply c' z i).symm

theorem map_add (f : X → X') (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (c c' : Cyc 𝕜 G X V) : ((c.add c').map f hf he).Iso ((c.map f hf he).add (c'.map f hf he)) := by
  refine ⟨Equiv.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun z i => ?_⟩
  change f (Sum.elim (fun i => c.lab i z) (fun i => c'.lab i z) (finSumFinEquiv.symm i)) =
    Sum.elim (fun i => f (c.lab i z)) (fun i => f (c'.lab i z)) (finSumFinEquiv.symm i)
  generalize finSumFinEquiv.symm i = k
  rcases k with k | k <;> rfl

/-- Move the homotopy parameter past a further parameter. -/
def swapHomeo (V B : Type*) [TopologicalSpace V] [TopologicalSpace B] :
    ((V × B) × I) ≃ₜ ((V × I) × B) where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Cyc

/-! ## The groups -/

/-- The relations defining `KC`: block sums add, isomorphic cycles agree, homotopic cycles agree,
and cycles with `p = q` vanish. -/
inductive KRel : FreeAbelianGroup (Cyc 𝕜 G X V) → Prop
  | add (c c' : Cyc 𝕜 G X V) : KRel (.of (c.add c') - .of c - .of c')
  | iso (c c' : Cyc 𝕜 G X V) (h : c.Iso c') : KRel (.of c - .of c')
  | htpy (H : Cyc 𝕜 G X (V × I)) : KRel (.of (H.at' 0) - .of (H.at' 1))
  | degen (c : Cyc 𝕜 G X V) (h : c.p = c.q) : KRel (.of c)

/-- `K`-theory with compact supports of `V`, with coefficients in `ℓ¹(G;𝕜)` and labels in `X`. -/
def KC : Type _ :=
  FreeAbelianGroup (Cyc 𝕜 G X V) ⧸ AddSubgroup.closure {x | KRel 𝕜 G X V x}

instance : AddCommGroup (KC 𝕜 G X V) := by unfold KC; infer_instance

namespace KC
variable {𝕜 G X V}
variable {W : Type*} [TopologicalSpace W] {X' : Type*} [TopologicalSpace X'] [MulAction G X']

/-- The class of a cycle. -/
def mk (c : Cyc 𝕜 G X V) : KC 𝕜 G X V := QuotientAddGroup.mk (FreeAbelianGroup.of c)

/-- Extend a map on cycles compatible with the relations to the group. -/
def lift {A : Type*} [AddCommGroup A] (f : Cyc 𝕜 G X V → A)
    (h : ∀ x, KRel 𝕜 G X V x → FreeAbelianGroup.lift f x = 0) : KC 𝕜 G X V →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    rw [AddSubgroup.closure_le]; intro x hx; exact h x hx)

@[simp] theorem lift_mk {A : Type*} [AddCommGroup A] (f : Cyc 𝕜 G X V → A) (h) (c) :
    lift f h (mk c) = f c :=
  (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of f c)

theorem mk_rel {x : FreeAbelianGroup (Cyc 𝕜 G X V)} (h : KRel 𝕜 G X V x) :
    (QuotientAddGroup.mk x : FreeAbelianGroup (Cyc 𝕜 G X V) ⧸
      AddSubgroup.closure {x | KRel 𝕜 G X V x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

theorem mk_add (c c' : Cyc 𝕜 G X V) : mk (c.add c') = mk c + mk c' := by
  have := mk_rel (KRel.add c c')
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at this
  exact this

theorem mk_iso {c c' : Cyc 𝕜 G X V} (h : c.Iso c') : mk c = mk c' := by
  have := mk_rel (KRel.iso c c' h)
  rw [QuotientAddGroup.mk_sub, sub_eq_zero] at this
  exact this

theorem mk_htpy (H : Cyc 𝕜 G X (V × I)) : mk (H.at' 0) = mk (H.at' 1) := by
  have := mk_rel (KRel.htpy H)
  rw [QuotientAddGroup.mk_sub, sub_eq_zero] at this
  exact this

theorem mk_degen {c : Cyc 𝕜 G X V} (h : c.p = c.q) : mk c = 0 := mk_rel (KRel.degen c h)

theorem hom_ext {A : Type*} [AddCommGroup A] {f g : KC 𝕜 G X V →+ A}
    (h : ∀ c, f (mk c) = g (mk c)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- The form in which the hypothesis of `lift` is checked. -/
theorem lift_rel {A : Type*} [AddCommGroup A] (f : Cyc 𝕜 G X V → A)
    (hadd : ∀ c c', f (c.add c') = f c + f c') (hiso : ∀ c c' : Cyc 𝕜 G X V, c.Iso c' → f c = f c')
    (hhtpy : ∀ H : Cyc 𝕜 G X (V × I), f (H.at' 0) = f (H.at' 1))
    (hdegen : ∀ c : Cyc 𝕜 G X V, c.p = c.q → f c = 0) :
    ∀ x, KRel 𝕜 G X V x → FreeAbelianGroup.lift f x = 0 := by
  intro x hx
  cases hx with
  | add c c' => simp [hadd]
  | iso c c' h => simp [hiso c c' h]
  | htpy H => simp [hhtpy]
  | degen c h => simp [hdegen c h]

/-- Pullback along a proper map. -/
def comap (f : W → V) (hf : IsProperMap f) : KC 𝕜 G X V →+ KC 𝕜 G X W :=
  lift (fun c => mk (c.comap f hf)) (lift_rel _ (fun c c' => mk_add (c.comap f hf) (c'.comap f hf))
    (fun c c' h => mk_iso (h.comap f hf))
    (fun H => mk_htpy (H.comap (Prod.map f id) (hf.prodMap isProperMap_id)))
    (fun c h => mk_degen (funext fun z => congrFun h (f z))))

@[simp] theorem comap_mk (f : W → V) (hf : IsProperMap f) (c : Cyc 𝕜 G X V) :
    comap f hf (mk c) = mk (c.comap f hf) := lift_mk _ _ _

/-- Pushforward of labels. -/
def map (f : X → X') (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x) :
    KC 𝕜 G X V →+ KC 𝕜 G X' V :=
  lift (fun c => mk (c.map f hf he)) (lift_rel _
    (fun c c' => (mk_iso (Cyc.map_add f hf he c c')).trans (mk_add (c.map f hf he) (c'.map f hf he)))
    (fun c c' h => mk_iso (h.map f hf he))
    (fun H => mk_htpy (H.map f hf he))
    (fun c h => mk_degen h))

@[simp] theorem map_mk (f : X → X') (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (c : Cyc 𝕜 G X V) : map f hf he (mk c) = mk (c.map f hf he) := lift_mk _ _ _

/-- Multiplication by the Bott class. -/
def bott : KC 𝕜 G X V →+ KC 𝕜 G X (V × BR 𝕜) :=
  lift (fun c => mk c.bott) (lift_rel _
    (fun c c' => (mk_iso (Cyc.bott_add c c')).trans (mk_add _ _))
    (fun c c' h => mk_iso h.bott)
    (fun H => mk_htpy (H.bott.comap (Cyc.swapHomeo V (BR 𝕜)) (Cyc.swapHomeo V (BR 𝕜)).isProperMap))
    (fun c h => mk_degen (funext fun z => by simp only [Cyc.bott, h])))

@[simp] theorem bott_mk (c : Cyc 𝕜 G X V) : bott (mk c) = mk c.bott := lift_mk _ _ _

theorem map_bott (f : X → X') (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (x : KC 𝕜 G X V) : map f hf he (bott x) = bott (map f hf he x) := by
  have : (map f hf he).comp (bott (𝕜 := 𝕜) (V := V)) = bott.comp (map f hf he) :=
    hom_ext fun c => by simp only [AddMonoidHom.comp_apply, bott_mk, map_mk]; rfl
  exact DFunLike.congr_fun this x

theorem map_comap (f : X → X') (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (φ : W → V) (hφ : IsProperMap φ) (x : KC 𝕜 G X V) :
    map f hf he (comap φ hφ x) = comap φ hφ (map f hf he x) := by
  have : (map f hf he).comp (comap (𝕜 := 𝕜) (G := G) φ hφ) = (comap φ hφ).comp (map f hf he) :=
    hom_ext fun c => by simp only [AddMonoidHom.comp_apply, comap_mk, map_mk]; rfl
  exact DFunLike.congr_fun this x

end KC

/-! ## Bott periodisation -/

/-- The parameter space `ℝ^(j + b|j|) × (ℝ^b)^a`. -/
abbrev LV (j : ℤ) (a : ℕ) : Type :=
  (Fin (j + (bdim 𝕜 : ℤ) * |j|).toNat → ℝ) × (Fin a → BR 𝕜)

/-- `ℝ^m × (ℝ^b)^(a+1) ≃ (ℝ^m × (ℝ^b)^a) × ℝ^b`. -/
def snocHomeo (U B : Type*) [TopologicalSpace U] [TopologicalSpace B] (a : ℕ) :
    (U × (Fin (a + 1) → B)) ≃ₜ ((U × (Fin a → B)) × B) where
  toFun x := ((x.1, fun i => x.2 i.castSucc), x.2 (Fin.last a))
  invFun x := (x.1.1, Fin.snoc (α := fun _ => B) x.1.2 x.2)
  left_inv x := by
    refine Prod.ext rfl ?_
    exact Fin.snoc_init_self x.2
  right_inv x := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext i; simp
    · simp
  continuous_toFun := by fun_prop
  continuous_invFun :=
    (continuous_fst.comp continuous_fst).prodMk
      (Continuous.finSnoc (A := fun _ => B) (f := fun x : (U × (Fin a → B)) × B => x.1.2)
        (g := fun x => x.2) (continuous_snd.comp continuous_fst) continuous_snd)

/-- One more Bott factor. -/
def bottStep (U : Type) [TopologicalSpace U] (a : ℕ) :
    KC 𝕜 G X (U × (Fin a → BR 𝕜)) →+ KC 𝕜 G X (U × (Fin (a + 1) → BR 𝕜)) :=
  (KC.comap (snocHomeo U (BR 𝕜) a) (snocHomeo U (BR 𝕜) a).isProperMap).comp KC.bott

/-- The transition maps `β^(b-a)`. -/
def bottTrans (U : Type) [TopologicalSpace U] (a : ℕ) :
    ∀ b, a ≤ b → (KC 𝕜 G X (U × (Fin a → BR 𝕜)) →+ KC 𝕜 G X (U × (Fin b → BR 𝕜))) :=
  fun _ h => Nat.leRec (motive := fun b _ => KC 𝕜 G X (U × (Fin a → BR 𝕜)) →+
      KC 𝕜 G X (U × (Fin b → BR 𝕜)))
    (AddMonoidHom.id _) (fun b _ f => (bottStep 𝕜 G X U b).comp f) h

@[simp] theorem bottTrans_self (U : Type) [TopologicalSpace U] (a : ℕ) (h : a ≤ a) :
    bottTrans 𝕜 G X U a a h = AddMonoidHom.id _ := by
  unfold bottTrans; exact Nat.leRec_self _ _

theorem bottTrans_succ (U : Type) [TopologicalSpace U] (a b : ℕ) (h : a ≤ b) (h' : a ≤ b + 1) :
    bottTrans 𝕜 G X U a (b + 1) h' = (bottStep 𝕜 G X U b).comp (bottTrans 𝕜 G X U a b h) := by
  unfold bottTrans; exact Nat.leRec_succ _ _ h

theorem map_bottStep {X' : Type*} [TopologicalSpace X'] [MulAction G X'] (f : X → X')
    (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x) (U : Type) [TopologicalSpace U]
    (a : ℕ) (x : KC 𝕜 G X (U × (Fin a → BR 𝕜))) :
    KC.map f hf he (bottStep 𝕜 G X U a x) = bottStep 𝕜 G X' U a (KC.map f hf he x) := by
  simp only [bottStep, AddMonoidHom.comp_apply, KC.map_comap, KC.map_bott]

theorem map_bottTrans {X' : Type*} [TopologicalSpace X'] [MulAction G X'] (f : X → X')
    (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x) (U : Type) [TopologicalSpace U]
    (a b : ℕ) (h : a ≤ b) (x : KC 𝕜 G X (U × (Fin a → BR 𝕜))) :
    KC.map f hf he (bottTrans 𝕜 G X U a b h x) = bottTrans 𝕜 G X' U a b h (KC.map f hf he x) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [bottTrans_succ 𝕜 G X U a b h, bottTrans_succ 𝕜 G X' U a b h, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, map_bottStep, ih]

/-- The `K`-group of degree `j`: the colimit over `a` of `K_c(ℝ^(j + b|j| + ba))` under
multiplication by the Bott class. For `X = pt` this is the topological `K`-theory `K_j(ℓ¹(G;𝕜))`. -/
def KGeom (j : ℤ) : Type _ :=
  AddCommGroup.DirectLimit (fun a => KC 𝕜 G X (LV 𝕜 j a)) (bottTrans 𝕜 G X _)

instance (j : ℤ) : AddCommGroup (KGeom 𝕜 G X j) := by unfold KGeom; infer_instance

/-- Functoriality of `KGeom` in the label space. -/
def KGeom.map {X' : Type*} [TopologicalSpace X'] [MulAction G X'] (f : X → X') (hf : Continuous f)
    (he : ∀ (g : G) x, f (g • x) = g • f x) (j : ℤ) : KGeom 𝕜 G X j →+ KGeom 𝕜 G X' j :=
  AddCommGroup.DirectLimit.map (fun a => KC.map f hf he) fun a b h =>
    AddMonoidHom.ext fun x => map_bottTrans 𝕜 G X f hf he _ a b h x

/-! ## The classifying space for proper actions -/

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

theorem EFin.smul_apply {G : Type u} [Group G] (g : G) (f : EFin G) (h : G) :
    (g • f).1 h = f.1 (g⁻¹ * h) := rfl

/-- The trivial `G`-space with one point. -/
def Pt : Type := Unit
instance : TopologicalSpace Pt := inferInstanceAs (TopologicalSpace Unit)
instance : Unique Pt := inferInstanceAs (Unique Unit)
instance : MulAction G Pt where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The assembly map. -/
def assembly (j : ℤ) : KGeom 𝕜 G (EFin G) j →+ KGeom 𝕜 G Pt j :=
  KGeom.map 𝕜 G (EFin G) (fun _ => default) continuous_const (fun _ _ => rfl) j

end Bost
