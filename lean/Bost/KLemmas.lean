import Bost.IdemFix

/-!
# Basic lemmas on the groups `KC`

* `Fam 𝕜 G X V ι`: cycles whose coordinates are numbered by an arbitrary finite type `ι`;
  `Fam.cls` is the class in `KC`.
* `Fam.SEq`: stable homotopy. `Fam.cls_eq_iff`: two classes agree iff the cycles are stably homotopic.
  `Fam.exists_htpy_of_cls_eq_zero`: the form used for vanishing classes.
* `Fam.ofAlmost`: the cycle attached to a pair of families of almost idempotents.
* `Fam.cls_eq_of_lab`, `Fam.cls_eq_of_near`, `Fam.cls_ret`: invariance under homotopies of labels,
  small perturbations, and radial retractions of the parameter space.
* `KC.bottIter`, `Fam.bottIter`: the iterated Bott multiplication, `bottTrans_add`.
-/

open scoped BigOperators Matrix unitInterval Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Bost

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
variable (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X]
variable (V : Type*) [TopologicalSpace V]

/-- A cycle whose coordinates are numbered by the finite type `ι`. -/
@[ext] structure Fam (ι : Type*) [Fintype ι] where
  p : V → Matrix ι ι (Ell1 G 𝕜)
  q : V → Matrix ι ι (Ell1 G 𝕜)
  lab : ι → V → X
  cont_p : Continuous p
  cont_q : Continuous q
  cont_lab : ∀ i, Continuous (lab i)
  idem_p : ∀ z, p z * p z = p z
  idem_q : ∀ z, q z * q z = q z
  ctrl_p : ∀ z, Ctrl (fun i => lab i z) (p z)
  ctrl_q : ∀ z, Ctrl (fun i => lab i z) (q z)
  agree : ∃ K : Set V, IsCompact K ∧ ∀ z, z ∉ K → p z = q z

variable {𝕜 G X V}
variable {W : Type*} [TopologicalSpace W] {X' : Type*} [TopologicalSpace X'] [MulAction G X']
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A cycle as a family numbered by `Fin n`. -/
def Cyc.fam (c : Cyc 𝕜 G X V) : Fam 𝕜 G X V (Fin c.n) where
  p := c.p
  q := c.q
  lab := c.lab
  cont_p := c.cont_p
  cont_q := c.cont_q
  cont_lab := c.cont_lab
  idem_p := c.idem_p
  idem_q := c.idem_q
  ctrl_p := c.ctrl_p
  ctrl_q := c.ctrl_q
  agree := c.agree

namespace Fam

open Cyc

/-! ### Elementary operations -/

/-- Renumber the coordinates by `Fin n`. -/
def toCyc {n : ℕ} (c : Fam 𝕜 G X V ι) (e : ι ≃ Fin n) : Cyc 𝕜 G X V where
  n := n
  p z := Matrix.reindex e e (c.p z)
  q z := Matrix.reindex e e (c.q z)
  lab i := c.lab (e.symm i)
  cont_p := c.cont_p.matrix_reindex e e
  cont_q := c.cont_q.matrix_reindex e e
  cont_lab i := c.cont_lab _
  idem_p z := by rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, c.idem_p]
  idem_q z := by rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, c.idem_q]
  ctrl_p z := (c.ctrl_p z).reindex e
  ctrl_q z := (c.ctrl_q z).reindex e
  agree := by
    obtain ⟨K, hK, h⟩ := c.agree
    exact ⟨K, hK, fun z hz => by rw [h z hz]⟩

/-- The class of a family. -/
def cls (c : Fam 𝕜 G X V ι) : KC 𝕜 G X V := KC.mk (c.toCyc (Fintype.equivFin ι))

theorem toCyc_p_apply {n : ℕ} (c : Fam 𝕜 G X V ι) (e : ι ≃ Fin n) (z i j) :
    (c.toCyc e).p z (e i) (e j) = c.p z i j := by
  change c.p z (e.symm (e i)) (e.symm (e j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem toCyc_q_apply {n : ℕ} (c : Fam 𝕜 G X V ι) (e : ι ≃ Fin n) (z i j) :
    (c.toCyc e).q z (e i) (e j) = c.q z i j := by
  change c.q z (e.symm (e i)) (e.symm (e j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem toCyc_lab_apply {n : ℕ} (c : Fam 𝕜 G X V ι) (e : ι ≃ Fin n) (z i) :
    (c.toCyc e).lab (e i) z = c.lab i z := by
  change c.lab (e.symm (e i)) z = _
  rw [Equiv.symm_apply_apply]

/-- The class is independent of the numbering. -/
theorem cls_congr (e : ι ≃ κ) {c : Fam 𝕜 G X V ι} {c' : Fam 𝕜 G X V κ}
    (hp : ∀ z i j, c.p z i j = c'.p z (e i) (e j)) (hq : ∀ z i j, c.q z i j = c'.q z (e i) (e j))
    (hl : ∀ z i, c.lab i z = c'.lab (e i) z) : c.cls = c'.cls := by
  refine KC.mk_iso (Cyc.Iso.of_equiv (c := c.toCyc _) (c' := c'.toCyc _) (Fintype.equivFin ι)
    (e.trans (Fintype.equivFin κ)) (fun z i j => ?_) (fun z i j => ?_) fun z i => ?_)
  · exact (toCyc_p_apply c _ z i j).trans ((hp z i j).trans (toCyc_p_apply c' _ z _ _).symm)
  · exact (toCyc_q_apply c _ z i j).trans ((hq z i j).trans (toCyc_q_apply c' _ z _ _).symm)
  · exact (toCyc_lab_apply c _ z i).trans ((hl z i).trans (toCyc_lab_apply c' _ z _).symm)

theorem mk_toCyc {n : ℕ} (c : Fam 𝕜 G X V ι) (e : ι ≃ Fin n) : KC.mk (c.toCyc e) = c.cls := by
  refine KC.mk_iso (Cyc.Iso.of_equiv (c := c.toCyc _) (c' := c.toCyc _) e
    (Fintype.equivFin ι) (fun z i j => ?_) (fun z i j => ?_) fun z i => ?_)
  · exact (toCyc_p_apply c _ z i j).trans (toCyc_p_apply c _ z _ _).symm
  · exact (toCyc_q_apply c _ z i j).trans (toCyc_q_apply c _ z _ _).symm
  · exact (toCyc_lab_apply c _ z i).trans (toCyc_lab_apply c _ z _).symm

@[simp] theorem cls_fam (c : Cyc 𝕜 G X V) : c.fam.cls = KC.mk c :=
  (mk_toCyc c.fam (Equiv.refl _)).symm

/-- Renumbering. -/
def reindex (e : ι ≃ κ) (c : Fam 𝕜 G X V κ) : Fam 𝕜 G X V ι where
  p z := (c.p z).submatrix e e
  q z := (c.q z).submatrix e e
  lab i := c.lab (e i)
  cont_p := c.cont_p.matrix_submatrix e e
  cont_q := c.cont_q.matrix_submatrix e e
  cont_lab i := c.cont_lab _
  idem_p z := by rw [Matrix.submatrix_mul_equiv, c.idem_p]
  idem_q z := by rw [Matrix.submatrix_mul_equiv, c.idem_q]
  ctrl_p z i j g h := c.ctrl_p z _ _ g h
  ctrl_q z i j g h := c.ctrl_q z _ _ g h
  agree := by
    obtain ⟨K, hK, h⟩ := c.agree
    exact ⟨K, hK, fun z hz => by rw [h z hz]⟩

@[simp] theorem cls_reindex (e : ι ≃ κ) (c : Fam 𝕜 G X V κ) : (c.reindex e).cls = c.cls :=
  cls_congr e (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => rfl

/-- Block sum. -/
def add (c : Fam 𝕜 G X V ι) (c' : Fam 𝕜 G X V κ) : Fam 𝕜 G X V (ι ⊕ κ) where
  p z := Matrix.fromBlocks (c.p z) 0 0 (c'.p z)
  q z := Matrix.fromBlocks (c.q z) 0 0 (c'.q z)
  lab := Sum.elim c.lab c'.lab
  cont_p := c.cont_p.matrix_fromBlocks continuous_const continuous_const c'.cont_p
  cont_q := c.cont_q.matrix_fromBlocks continuous_const continuous_const c'.cont_q
  cont_lab := by rintro (i | i); exacts [c.cont_lab i, c'.cont_lab i]
  idem_p z := by simp [Matrix.fromBlocks_multiply, c.idem_p, c'.idem_p]
  idem_q z := by simp [Matrix.fromBlocks_multiply, c.idem_q, c'.idem_q]
  ctrl_p z := by
    have := (c.ctrl_p z).fromBlocks (c'.ctrl_p z)
    rintro (i | i) (j | j) g h <;> exact this _ _ g h
  ctrl_q z := by
    have := (c.ctrl_q z).fromBlocks (c'.ctrl_q z)
    rintro (i | i) (j | j) g h <;> exact this _ _ g h
  agree := by
    obtain ⟨K, hK, h⟩ := c.agree
    obtain ⟨K', hK', h'⟩ := c'.agree
    refine ⟨K ∪ K', hK.union hK', fun z hz => ?_⟩
    rw [h z fun hh => hz (Or.inl hh), h' z fun hh => hz (Or.inr hh)]

theorem cls_add (c : Fam 𝕜 G X V ι) (c' : Fam 𝕜 G X V κ) : (c.add c').cls = c.cls + c'.cls := by
  refine Eq.trans ?_ (KC.mk_add (c.toCyc (Fintype.equivFin ι)) (c'.toCyc (Fintype.equivFin κ)))
  refine KC.mk_iso (Cyc.Iso.of_equiv (c := (c.add c').toCyc _) (c' := Cyc.add _ _)
    (Fintype.equivFin (ι ⊕ κ))
    ((Equiv.sumCongr (Fintype.equivFin ι) (Fintype.equivFin κ)).trans finSumFinEquiv)
    (fun z i j => ?_) (fun z i j => ?_) fun z i => ?_)
  · refine (toCyc_p_apply (c.add c') _ z i j).trans (Eq.trans ?_ (Cyc.add_p_apply _ _ z _ _).symm)
    rcases i with i | i <;> rcases j with j | j
    · exact (toCyc_p_apply c _ z i j).symm
    · rfl
    · rfl
    · exact (toCyc_p_apply c' _ z i j).symm
  · refine (toCyc_q_apply (c.add c') _ z i j).trans (Eq.trans ?_ (Cyc.add_q_apply _ _ z _ _).symm)
    rcases i with i | i <;> rcases j with j | j
    · exact (toCyc_q_apply c _ z i j).symm
    · rfl
    · rfl
    · exact (toCyc_q_apply c' _ z i j).symm
  · refine (toCyc_lab_apply (c.add c') _ z i).trans (Eq.trans ?_ (Cyc.add_lab_apply _ _ z _).symm)
    rcases i with i | i
    · exact (toCyc_lab_apply c _ z i).symm
    · exact (toCyc_lab_apply c' _ z i).symm

/-- Pull back along a proper map. -/
def comap (f : W → V) (hf : IsProperMap f) (c : Fam 𝕜 G X V ι) : Fam 𝕜 G X W ι where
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

theorem cls_comap (f : W → V) (hf : IsProperMap f) (c : Fam 𝕜 G X V ι) :
    (c.comap f hf).cls = KC.comap f hf c.cls := (KC.comap_mk f hf (c.toCyc (Fintype.equivFin ι))).symm

/-- Push labels forward. -/
def map (f : X → X') (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (c : Fam 𝕜 G X V ι) : Fam 𝕜 G X' V ι where
  p := c.p
  q := c.q
  lab i z := f (c.lab i z)
  cont_p := c.cont_p
  cont_q := c.cont_q
  cont_lab i := hf.comp (c.cont_lab i)
  idem_p := c.idem_p
  idem_q := c.idem_q
  ctrl_p z i j g h := (congrArg f (c.ctrl_p z i j g h)).trans (he _ _)
  ctrl_q z i j g h := (congrArg f (c.ctrl_q z i j g h)).trans (he _ _)
  agree := c.agree

theorem cls_map (f : X → X') (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (c : Fam 𝕜 G X V ι) : (c.map f hf he).cls = KC.map f hf he c.cls := (KC.map_mk f hf he (c.toCyc (Fintype.equivFin ι))).symm

theorem cls_degen {c : Fam 𝕜 G X V ι} (h : c.p = c.q) : c.cls = 0 :=
  KC.mk_degen (funext fun z => by simp only [toCyc, h])

/-- The family at time `s` of a homotopy. -/
def at' (H : Fam 𝕜 G X (V × I) ι) (s : I) : Fam 𝕜 G X V ι :=
  H.comap (fun z => (z, s)) (Cyc.isProperMap_prodMk_right s)

theorem cls_htpy (H : Fam 𝕜 G X (V × I) ι) : (H.at' 0).cls = (H.at' 1).cls :=
  KC.mk_htpy (H.toCyc (Fintype.equivFin ι))

theorem cls_eq_of_htpy {c c' : Fam 𝕜 G X V ι} (H : Fam 𝕜 G X (V × I) ι) (h0 : H.at' 0 = c)
    (h1 : H.at' 1 = c') : c.cls = c'.cls := by
  rw [← h0, ← h1, cls_htpy]

/-- The Bott product. -/
def bott [DecidableEq ι] (c : Fam 𝕜 G X V ι) : Fam 𝕜 G X (V × BR 𝕜) (ι × BI 𝕜) where
  p z := bottMat (c.p z.1) z.2
  q z := bottMat (c.q z.1) z.2
  lab i z := c.lab i.1 z.1
  cont_p := continuous_bottMat (c.cont_p.comp continuous_fst) continuous_snd
  cont_q := continuous_bottMat (c.cont_q.comp continuous_fst) continuous_snd
  cont_lab i := (c.cont_lab _).comp continuous_fst
  idem_p z := bottMat_idem (c.idem_p z.1) z.2
  idem_q z := bottMat_idem (c.idem_q z.1) z.2
  ctrl_p z := ctrl_bottMat (l := fun i => c.lab i z.1) (c.ctrl_p z.1) z.2
  ctrl_q z := ctrl_bottMat (l := fun i => c.lab i z.1) (c.ctrl_q z.1) z.2
  agree := by
    obtain ⟨K, hK, h⟩ := c.agree
    refine ⟨K ×ˢ Metric.closedBall 0 1, hK.prod (isCompact_closedBall _ _), fun z hz => ?_⟩
    by_cases h1 : z.1 ∈ K
    · have h2 : 1 ≤ ‖z.2‖ := by
        by_contra h2
        exact hz ⟨h1, by simpa using (not_le.1 h2).le⟩
      rw [bottMat_of_large _ h2, bottMat_of_large _ h2]
    · rw [h _ h1]

theorem cls_bott [DecidableEq ι] (c : Fam 𝕜 G X V ι) : c.bott.cls = KC.bott c.cls := by
  let e := Fintype.equivFin ι
  refine Eq.trans ?_ (KC.bott_mk (c.toCyc e)).symm
  refine KC.mk_iso (Cyc.Iso.of_equiv (c := c.bott.toCyc _) (c' := (c.toCyc e).bott)
    (Fintype.equivFin (ι × BI 𝕜)) ((Equiv.prodCongr e (Equiv.refl _)).trans (bottEquiv _))
    (fun z i j => ?_) (fun z i j => ?_) fun z i => ?_)
  · exact (toCyc_p_apply c.bott _ z i j).trans ((Cyc.bottMat_congr e e.injective
      (fun i j => (toCyc_p_apply c e z.1 i j).symm) z.2 i j).trans
        (Cyc.bott_p_apply (c.toCyc e) z _ _).symm)
  · exact (toCyc_q_apply c.bott _ z i j).trans ((Cyc.bottMat_congr e e.injective
      (fun i j => (toCyc_q_apply c e z.1 i j).symm) z.2 i j).trans
        (Cyc.bott_q_apply (c.toCyc e) z _ _).symm)
  · exact (toCyc_lab_apply c.bott _ z i).trans ((toCyc_lab_apply c e z.1 i.1).symm.trans
      (Cyc.bott_lab_apply (c.toCyc e) z (e i.1, i.2)).symm)

/-- The zero family. -/
def zero (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] (V : Type*) [TopologicalSpace V] : Fam 𝕜 G X V (Fin 0) where
  p _ := 0
  q _ := 0
  lab i := i.elim0
  cont_p := continuous_const
  cont_q := continuous_const
  cont_lab i := i.elim0
  idem_p _ := by simp
  idem_q _ := by simp
  ctrl_p _ i := i.elim0
  ctrl_q _ i := i.elim0
  agree := ⟨∅, isCompact_empty, fun _ _ => rfl⟩

@[simp] theorem cls_zero : (zero 𝕜 G X V).cls = 0 := cls_degen rfl

/-- Exchange the two families. -/
def swap (c : Fam 𝕜 G X V ι) : Fam 𝕜 G X V ι where
  p := c.q
  q := c.p
  lab := c.lab
  cont_p := c.cont_q
  cont_q := c.cont_p
  cont_lab := c.cont_lab
  idem_p := c.idem_q
  idem_q := c.idem_p
  ctrl_p := c.ctrl_q
  ctrl_q := c.ctrl_p
  agree := by
    obtain ⟨K, hK, h⟩ := c.agree
    exact ⟨K, hK, fun z hz => (h z hz).symm⟩

/-! ### The rotation -/

/-- The projection onto the line with angle `π s / 2`. -/
def rotE (𝕜 : Type) [RCLike 𝕜] (s : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  ((!![Real.cos (Real.pi / 2 * s) * Real.cos (Real.pi / 2 * s),
      Real.cos (Real.pi / 2 * s) * Real.sin (Real.pi / 2 * s);
      Real.cos (Real.pi / 2 * s) * Real.sin (Real.pi / 2 * s),
      Real.sin (Real.pi / 2 * s) * Real.sin (Real.pi / 2 * s)] : Matrix (Fin 2) (Fin 2) ℝ)).map
    (algebraMap ℝ 𝕜)

theorem rotE_idem (s : ℝ) : rotE 𝕜 s * rotE 𝕜 s = rotE 𝕜 s := by
  rw [rotE, ← Matrix.map_mul, Matrix.mul_fin_two]
  have h := Real.cos_sq_add_sin_sq (Real.pi / 2 * s)
  congr 1
  congr! 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    generalize Real.cos (Real.pi / 2 * s) = a at * <;>
    generalize Real.sin (Real.pi / 2 * s) = b at *
  · linear_combination a * a * h
  · linear_combination a * b * h
  · linear_combination a * b * h
  · linear_combination b * b * h

theorem rotE_zero : rotE 𝕜 0 = !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotE]

theorem rotE_one : rotE 𝕜 1 = !![0, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotE]

theorem continuous_rotE : Continuous (rotE 𝕜) := by
  refine Continuous.matrix_map (continuous_matrix fun i j => ?_) (algebraMap_isometry ℝ 𝕜).continuous
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

section Mix
variable {A : Type*} [Ring A] [Algebra 𝕜 A]

/-- `p ⊗ e + q ⊗ (1 - e)`. -/
def mix {κ : Type*} [DecidableEq κ] (p q : Matrix ι ι A) (e : Matrix κ κ 𝕜) :
    Matrix (ι × κ) (ι × κ) A := skron p e + skron q (1 - e)

theorem mix_idem [DecidableEq κ] {p q : Matrix ι ι A} {e : Matrix κ κ 𝕜}
    (hp : p * p = p) (hq : q * q = q) (he : e * e = e) : mix p q e * mix p q e = mix p q e := by
  have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h3 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, h2, sub_zero]
  have h0 : ∀ a : Matrix ι ι A, skron a (0 : Matrix κ κ 𝕜) = 0 := fun a => by
    ext x y; simp [skron_apply]
  simp only [mix, mul_add, add_mul, skron_mul, hp, hq, he, h1, h2, h3, h0, add_zero, zero_add]

theorem mix_self [DecidableEq κ] (p : Matrix ι ι A) (e : Matrix κ κ 𝕜) :
    mix p p e = skron p (1 : Matrix κ κ 𝕜) := by
  ext x y
  simp only [mix, Matrix.add_apply, skron_apply, ← add_smul, Matrix.sub_apply, add_sub_cancel]

end Mix

theorem continuous_mix {Z : Type*} [TopologicalSpace Z] [DecidableEq κ]
    {p q : Z → Matrix ι ι (Ell1 G 𝕜)} {e : Z → Matrix κ κ 𝕜} (hp : Continuous p) (hq : Continuous q)
    (he : Continuous e) : Continuous fun z => mix (p z) (q z) (e z) := by
  refine continuous_matrix fun x y => ?_
  have h1 : Continuous fun z => (1 - e z) x.2 y.2 := (continuous_const.sub he).matrix_elem x.2 y.2
  exact ((he.matrix_elem x.2 y.2).smul (hp.matrix_elem x.1 y.1)).add
    (h1.smul (hq.matrix_elem x.1 y.1))

theorem ctrl_mix [DecidableEq κ] {l : ι → X} {p q : Matrix ι ι (Ell1 G 𝕜)} (hp : Ctrl l p)
    (hq : Ctrl l q) (e : Matrix κ κ 𝕜) : Ctrl (fun x : ι × κ => l x.1) (mix p q e) :=
  (hp.skron e).add (hq.skron (1 - e))

/-- The homotopy from `(p ⊕ q, q ⊕ p)` to `(p ⊕ q, p ⊕ q)`. -/
def rotH (c : Fam 𝕜 G X V ι) : Fam 𝕜 G X (V × I) (ι × Fin 2) where
  p x := mix (c.p x.1) (c.q x.1) (rotE 𝕜 0)
  q x := mix (c.q x.1) (c.p x.1) (rotE 𝕜 x.2)
  lab i x := c.lab i.1 x.1
  cont_p := continuous_mix (c.cont_p.comp continuous_fst) (c.cont_q.comp continuous_fst)
    continuous_const
  cont_q := continuous_mix (c.cont_q.comp continuous_fst) (c.cont_p.comp continuous_fst)
    (continuous_rotE.comp (continuous_subtype_val.comp continuous_snd))
  cont_lab i := (c.cont_lab _).comp continuous_fst
  idem_p x := mix_idem (c.idem_p _) (c.idem_q _) (rotE_idem _)
  idem_q x := mix_idem (c.idem_q _) (c.idem_p _) (rotE_idem _)
  ctrl_p x := ctrl_mix (l := fun i => c.lab i x.1) (c.ctrl_p _) (c.ctrl_q _) _
  ctrl_q x := ctrl_mix (l := fun i => c.lab i x.1) (c.ctrl_q _) (c.ctrl_p _) _
  agree := by
    obtain ⟨K, hK, h⟩ := c.agree
    refine ⟨K ×ˢ Set.univ, hK.prod isCompact_univ, fun z hz => ?_⟩
    rw [h z.1 fun hh => hz ⟨hh, Set.mem_univ _⟩, mix_self, mix_self]

/-- `ι ⊕ ι ≃ ι × Fin 2`. -/
def sumEquivProd (ι : Type*) : ι ⊕ ι ≃ ι × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  invFun x := if x.2 = 0 then Sum.inl x.1 else Sum.inr x.1
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro ⟨i, k⟩; fin_cases k <;> simp

theorem rotH_one (c : Fam 𝕜 G X V ι) : (c.rotH.at' 1).p = (c.rotH.at' 1).q := by
  funext z
  change mix (c.p z) (c.q z) (rotE 𝕜 0) = mix (c.q z) (c.p z) (rotE 𝕜 1)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) 𝕜) - !![1, 0; 0, 0] = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : (1 : Matrix (Fin 2) (Fin 2) 𝕜) - !![0, 0; 0, 1] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [rotE_zero, rotE_one, mix, mix, h1, h2, add_comm]

theorem rotH_zero (c : Fam 𝕜 G X V ι) :
    (c.rotH.at' 0).reindex (sumEquivProd ι) = c.add c.swap := by
  apply Fam.ext
  · funext z; apply Matrix.ext; intro i j
    change mix (c.p z) (c.q z) (rotE 𝕜 0) (sumEquivProd ι i) (sumEquivProd ι j) =
      Matrix.fromBlocks (c.p z) 0 0 (c.q z) i j
    rw [rotE_zero]
    rcases i with i | i <;> rcases j with j | j <;> simp [sumEquivProd, mix, skron_apply]
  · funext z; apply Matrix.ext; intro i j
    change mix (c.q z) (c.p z) (rotE 𝕜 0) (sumEquivProd ι i) (sumEquivProd ι j) =
      Matrix.fromBlocks (c.q z) 0 0 (c.p z) i j
    rw [rotE_zero]
    rcases i with i | i <;> rcases j with j | j <;> simp [sumEquivProd, mix, skron_apply]
  · funext i; rcases i with i | i <;> rfl

theorem cls_swap (c : Fam 𝕜 G X V ι) : c.swap.cls = -c.cls := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← cls_add, ← rotH_zero, cls_reindex, cls_htpy,
    cls_degen c.rotH_one]

end Fam

/-- Every element of `KC` is the class of a cycle. -/
theorem KC.exists_cyc (x : KC 𝕜 G X V) : ∃ c : Cyc 𝕜 G X V, KC.mk c = x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction x using FreeAbelianGroup.induction_on with
    | zero => exact ⟨(Fam.zero 𝕜 G X V).toCyc (Equiv.refl _), (Fam.mk_toCyc _ _).trans Fam.cls_zero⟩
    | of c => exact ⟨c, rfl⟩
    | neg c _ =>
      refine ⟨c.fam.swap.toCyc (Equiv.refl _), ?_⟩
      rw [Fam.mk_toCyc, Fam.cls_swap, Fam.cls_fam]; rfl
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨c', hc'⟩ := hy
      exact ⟨c.add c', by rw [KC.mk_add, hc, hc']; rfl⟩

end Bost
