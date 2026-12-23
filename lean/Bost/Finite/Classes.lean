module

public import Bost.Statement.KTheory

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap Bost.TopK Bost.Spec Bost.Telescope GenLoop Matrix

namespace Bost.Finite

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def constCube (P : Proj R ι) : Cubes R ι (axis 𝕜 0 0) :=
  ⟨ContinuousMap.const _ P, fun _ ⟨i, _⟩ => Fin.elim0 i⟩

def projClass (P : Proj R ι) : K 𝕜 R 0 :=
  classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp (constCube 𝕜 P))

variable {𝕜}

theorem projClass_path (γ : C(I, Proj R ι)) : projClass 𝕜 (γ 0) = projClass 𝕜 (γ 1) := by
  have h : GenLoop.Homotopic (constCube 𝕜 (γ 0)) (constCube 𝕜 (γ 1)) :=
    ⟨{ toFun := fun t0 => γ t0.1
       continuous_toFun := γ.continuous.comp continuous_fst
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl
       prop' := fun _ _ ⟨i, _⟩ => Fin.elim0 i }⟩
  exact classAt_hom 0 (Cubes.susp_hom h)

theorem classAt_inCoords (a : ℕ) (e : ι ≃ κ) (c : Cubes R ι (axis 𝕜 0 (a+1))) :
    classAt (𝕜 := 𝕜) a (Cubes.inCoords e c) = classAt a c := by
  have h : Cubes.place ((Equiv.sumEmpty ι Empty).trans e) c = Cubes.inCoords e c := by
    unfold Cubes.place
    rw [← Cubes.inCoords_trans]
    exact congrArg (Cubes.inCoords e) (Cubes.place_empty c)
  rw [← h, classAt_place]

theorem projClass_relabel (e : ι ≃ κ) (P : Proj R ι) :
    projClass 𝕜 (relabel e P) = projClass 𝕜 P := by
  have h : constCube 𝕜 (relabel e P) = Cubes.inCoords e (constCube 𝕜 P) := GenLoop.ext _ _ fun _ => rfl
  unfold projClass
  rw [h, Cubes.susp_inCoords]
  exact classAt_inCoords 0 _ _

theorem projClass_pad (P : Proj R ι) :
    projClass 𝕜 (blockSum P (reference R κ)) = projClass 𝕜 P := by
  have h : constCube 𝕜 (blockSum P (reference R κ)) = Cubes.right κ (constCube 𝕜 P) :=
    GenLoop.ext _ _ fun _ => rfl
  unfold projClass
  rw [h]
  exact (classAt_expand 0 (Cubes.Expands.right_block (κ := κ) (constCube 𝕜 P)).suspend).symm

def cubeSum {N : Type} (c₁ : Cubes R ι N) (c₂ : Cubes R κ N) : Cubes R (ι ⊕ κ) N :=
  ⟨⟨fun y => blockSum (c₁ y) (c₂ y), continuous_blockSum c₁.1.continuous c₂.1.continuous⟩,
    fun y hy => by
      change blockSum (c₁ y) (c₂ y) = _
      rw [GenLoop.boundary c₁ y hy, GenLoop.boundary c₂ y hy, blockSum_ref]⟩

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem susp_cubeSum {N : Type} (c₁ : Cubes R ι N) (c₂ : Cubes R κ N) :
    Cubes.susp (𝕜 := 𝕜) (cubeSum c₁ c₂) =
      Cubes.inCoords (distribute 𝕜 ι κ).symm (cubeSum (Cubes.susp c₁) (Cubes.susp c₂)) :=
  GenLoop.ext _ _ fun x =>
    bott_sum (expand 1 (fun i : B 𝕜 => x (.inr i))) (c₁ (fun i => x (.inl i)))
      (c₂ (fun i => x (.inl i)))

theorem cubeSum_homotopic {N : Type} {a a' : Cubes R ι N} {b b' : Cubes R κ N}
    (ha : GenLoop.Homotopic a a') (hb : GenLoop.Homotopic b b') :
    GenLoop.Homotopic (cubeSum a b) (cubeSum a' b') := by
  obtain ⟨H₁⟩ := ha
  obtain ⟨H₂⟩ := hb
  exact ⟨{ toFun := fun ty => blockSum (H₁ ty) (H₂ ty)
           continuous_toFun := continuous_blockSum H₁.continuous H₂.continuous
           map_zero_left := fun y => by simp only [H₁.apply_zero, H₂.apply_zero]; rfl
           map_one_left := fun y => by simp only [H₁.apply_one, H₂.apply_one]; rfl
           prop' := fun t y hy => by
             change blockSum (H₁ (t, y)) (H₂ (t, y)) = blockSum (a y) (b y)
             rw [H₁.eq_fst t hy, H₂.eq_fst t hy]; rfl }⟩

theorem cubeSum_transAt {N : Type} [DecidableEq N] (i : N) (a c : Cubes R ι N) (b d : Cubes R κ N) :
    cubeSum (transAt i a c) (transAt i b d) = transAt i (cubeSum a b) (cubeSum c d) := by
  apply GenLoop.ext
  intro y
  change blockSum (transAt i a c y) (transAt i b d y) = transAt i (cubeSum a b) (cubeSum c d) y
  simp only [transAt, GenLoop.coe_copy]
  split <;> rfl

theorem classAt_cubeSum (c₁ : Cubes R ι (axis 𝕜 0 (0+1))) (c₂ : Cubes R κ (axis 𝕜 0 (0+1))) :
    classAt (𝕜 := 𝕜) 0 (cubeSum c₁ c₂) = classAt 0 c₁ + classAt 0 c₂ := by
  let i : axis 𝕜 0 (0+1) := Sum.inr (Sum.inr ())
  have : Nonempty (axis 𝕜 0 (0+1)) := ⟨i⟩
  have e₁ : GenLoop.Homotopic c₁ (transAt i c₁ GenLoop.const) := by
    have h : (⟦transAt i c₁ GenLoop.const⟧ : HomotopyGroup (axis 𝕜 0 (0+1)) (Proj R ι) _) = ⟦c₁⟧ := by
      rw [← HomotopyGroup.mul_spec, ← HomotopyGroup.one_def]
      exact one_mul (M := HomotopyGroup (axis 𝕜 0 (0+1)) (Proj R ι) (reference R ι)) _
    exact (Quotient.exact h).symm
  have e₂ : GenLoop.Homotopic c₂ (transAt i GenLoop.const c₂) := by
    have h : (⟦transAt i GenLoop.const c₂⟧ : HomotopyGroup (axis 𝕜 0 (0+1)) (Proj R κ) _) = ⟦c₂⟧ := by
      rw [← HomotopyGroup.mul_spec, ← HomotopyGroup.one_def]
      exact mul_one (M := HomotopyGroup (axis 𝕜 0 (0+1)) (Proj R κ) (reference R κ)) _
    exact (Quotient.exact h).symm
  have hr : cubeSum c₁ (GenLoop.const : Cubes R κ _) = Cubes.right κ c₁ := GenLoop.ext _ _ fun _ => rfl
  have hl : cubeSum (GenLoop.const : Cubes R ι _) c₂ =
      Cubes.inCoords (Equiv.sumComm κ ι) (Cubes.right ι c₂) :=
    GenLoop.ext _ _ fun y => (relabel_swap (c₂ y) (reference R ι)).symm
  rw [classAt_hom 0 (cubeSum_homotopic e₁ e₂), cubeSum_transAt, classAt_trans, hr, hl,
    classAt_inCoords, ← classAt_expand 0 (Cubes.Expands.right_block c₁),
    ← classAt_expand 0 (Cubes.Expands.right_block c₂)]

theorem projClass_blockSum (P : Proj R ι) (Q : Proj R κ) :
    projClass 𝕜 (blockSum P Q) = projClass 𝕜 P + projClass 𝕜 Q := by
  have h : constCube 𝕜 (blockSum P Q) = cubeSum (constCube 𝕜 P) (constCube 𝕜 Q) :=
    GenLoop.ext _ _ fun _ => rfl
  unfold projClass
  rw [h, susp_cubeSum]
  exact (classAt_inCoords 0 _ _).trans (classAt_cubeSum _ _)

theorem projClass_reference : projClass 𝕜 (reference R ι) = 0 := by
  have h := projClass_blockSum (𝕜 := 𝕜) (reference R ι) (reference R ι)
  rw [projClass_pad] at h
  exact left_eq_add.mp h

variable (𝕜) in
def idemClass (p : Matrix ι ι R) (hp : p * p = p) : K 𝕜 R 0 :=
  projClass 𝕜 ⟨fromBlocks 1 0 0 p, by simp [fromBlocks_multiply, hp]⟩

theorem idemClass_congr {p q : Matrix ι ι R} (hp : p * p = p) (hq : q * q = q) (h : p = q) :
    idemClass 𝕜 p hp = idemClass 𝕜 q hq := by
  subst h
  rfl

theorem idemClass_zero : idemClass 𝕜 (0 : Matrix ι ι R) (mul_zero 0) = 0 :=
  projClass_reference

theorem idemClass_path (e : C(I, Matrix ι ι R)) (he : ∀ t, e t * e t = e t) :
    idemClass 𝕜 (e 0) (he 0) = idemClass 𝕜 (e 1) (he 1) := by
  have hP : ∀ t, fromBlocks (1 : Matrix ι ι R) 0 0 (e t) * fromBlocks 1 0 0 (e t) =
      fromBlocks 1 0 0 (e t) := fun t => by simp [fromBlocks_multiply, he t]
  let γ : C(I, Proj R ι) :=
    ⟨fun t => ⟨_, hP t⟩,
      (continuous_const.matrix_fromBlocks continuous_const continuous_const e.continuous).subtype_mk hP⟩
  exact projClass_path γ

theorem idemClass_reindex (e : ι ≃ κ) (p : Matrix ι ι R) (hp : p * p = p)
    (hq : reindex e e p * reindex e e p = reindex e e p) :
    idemClass 𝕜 (reindex e e p) hq = idemClass 𝕜 p hp := by
  unfold idemClass
  rw [← projClass_relabel (𝕜 := 𝕜) e]
  congr 1
  apply Subtype.ext
  apply Matrix.ext
  rintro (i|i) (k|k) <;> simp [TopK.relabel, Telescope.pair, Matrix.one_apply]

theorem idemClass_blocks (a : Matrix ι ι R) (b : Matrix κ κ R) (ha : a * a = a) (hb : b * b = b)
    (hab : fromBlocks a 0 0 b * fromBlocks a 0 0 b = fromBlocks a 0 0 b) :
    idemClass 𝕜 (fromBlocks a 0 0 b) hab = idemClass 𝕜 a ha + idemClass 𝕜 b hb := by
  unfold idemClass
  rw [← projClass_blockSum]
  congr 1
  apply Subtype.ext
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((k|k)|(k|k)) <;> simp [blockSum, interleave, Matrix.one_apply]

theorem idemClass_mvn (x : Matrix ι κ R) (y : Matrix κ ι R) (hu : x * y * (x * y) = x * y)
    (hq : y * x * (y * x) = y * x) : idemClass 𝕜 (x * y) hu = idemClass 𝕜 (y * x) hq := by
  have h1 : x * y * (x * y * x) = x * y * x := by rw [← Matrix.mul_assoc, hu]
  have h2 : x * y * x * (y * x) = x * y * x := by
    rw [Matrix.mul_assoc x y x, Matrix.mul_assoc, hq]
  have h3 : y * x * y * (x * y) = y * x * y := by
    rw [Matrix.mul_assoc y x y, Matrix.mul_assoc, hu]
  have h4 : y * x * (y * x * y) = y * x * y := by rw [← Matrix.mul_assoc, hq]
  have h5 : x * y * x * (y * x * y) = x * y := by
    have e5 : x * y * x * (y * x * y) = x * y * (x * y) * (x * y) := by simp only [Matrix.mul_assoc]
    rw [e5, hu, hu]
  have h6 : y * x * y * (x * y * x) = y * x := by
    have e6 : y * x * y * (x * y * x) = y * x * (y * x) * (y * x) := by simp only [Matrix.mul_assoc]
    rw [e6, hq, hq]
  let s : I → 𝕜 := fun t => ((t : ℝ) : 𝕜)
  let w : I → 𝕜 := fun t => ((Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) : ℝ) : 𝕜)
  have hw : ∀ t, w t * w t = s t * (1 - s t) := by
    intro t
    have h0 : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
    simp only [w, s]
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt h0]
    push_cast
    ring
  have hs : Continuous s := RCLike.continuous_ofReal.comp continuous_subtype_val
  have hwc : Continuous w := RCLike.continuous_ofReal.comp
    ((continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).sqrt)
  let E : C(I, Matrix (ι ⊕ κ) (ι ⊕ κ) R) :=
    ⟨fun t => fromBlocks ((1 - s t) • (x * y)) (w t • (x * y * x)) (w t • (y * x * y)) (s t • (y * x)),
      ((continuous_const.sub hs).smul continuous_const).matrix_fromBlocks
        (hwc.smul continuous_const) (hwc.smul continuous_const) (hs.smul continuous_const)⟩
  have hE : ∀ t, E t * E t = E t := by
    intro t
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu, hq, h1, h2, h3, h4, h5, h6,
      ← add_smul]
    congr 2 <;> first | ring1 | linear_combination (hw t)
  have hE0 : E 0 = fromBlocks (x * y) 0 0 0 := by
    change fromBlocks _ _ _ _ = _
    simp [s, w]
  have hE1 : E 1 = fromBlocks 0 0 0 (y * x) := by
    change fromBlocks _ _ _ _ = _
    simp [s, w]
  have hz1 : (0 : Matrix κ κ R) * 0 = 0 := mul_zero 0
  have hz2 : (0 : Matrix ι ι R) * 0 = 0 := mul_zero 0
  have hb0 : fromBlocks (x * y) 0 0 0 * fromBlocks (x * y) 0 0 0 = fromBlocks (x * y) 0 0 (0 : Matrix κ κ R) := by
    simp [fromBlocks_multiply, hu]
  have hb1 : fromBlocks 0 0 0 (y * x) * fromBlocks 0 0 0 (y * x) = fromBlocks (0 : Matrix ι ι R) 0 0 (y * x) := by
    simp [fromBlocks_multiply, hq]
  have key := idemClass_path (𝕜 := 𝕜) E hE
  rw [idemClass_congr _ hb0 hE0, idemClass_congr _ hb1 hE1, idemClass_blocks _ _ hu hz1,
    idemClass_blocks _ _ hz2 hq, idemClass_zero, idemClass_zero, add_zero, zero_add] at key
  exact key

theorem idemClass_add (u v : Matrix ι ι R) (hu : u * u = u) (hv : v * v = v) (huv : u * v = 0)
    (hvu : v * u = 0) (h : (u + v) * (u + v) = u + v) :
    idemClass 𝕜 (u + v) h = idemClass 𝕜 u hu + idemClass 𝕜 v hv := by
  let x : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks u v 0 0
  let y : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks u 0 v 0
  have hxy : x * y = fromBlocks (u + v) 0 0 0 := by
    simp [x, y, fromBlocks_multiply, hu, hv]
  have hyx : y * x = fromBlocks u 0 0 v := by
    simp [x, y, fromBlocks_multiply, hu, hv, huv, hvu]
  have hb0 : fromBlocks (u + v) 0 0 0 * fromBlocks (u + v) 0 0 0 = fromBlocks (u + v) 0 0 (0 : Matrix ι ι R) := by
    simp [fromBlocks_multiply, h]
  have hb1 : fromBlocks u 0 0 v * fromBlocks u 0 0 v = fromBlocks u 0 0 v := by
    simp [fromBlocks_multiply, hu, hv]
  have hu' : x * y * (x * y) = x * y := by rw [hxy, hb0]
  have hq' : y * x * (y * x) = y * x := by rw [hyx, hb1]
  have key := idemClass_mvn (𝕜 := 𝕜) x y hu' hq'
  rw [idemClass_congr _ hb0 hxy, idemClass_congr _ hb1 hyx, idemClass_blocks _ _ h (mul_zero 0),
    idemClass_blocks _ _ hu hv, idemClass_zero, add_zero] at key
  exact key

theorem idemClass_indicator (P : ι → Prop) [DecidablePred P]
    (h : (diagonal fun i => if P i then (1 : R) else 0) * (diagonal fun i => if P i then 1 else 0) =
      diagonal fun i => if P i then 1 else 0) :
    idemClass 𝕜 (diagonal fun i => if P i then (1 : R) else 0) h =
      idemClass 𝕜 (1 : Matrix (Fin (Fintype.card {i // P i})) (Fin (Fintype.card {i // P i})) R) (mul_one 1) := by
  let e : {i // P i} ⊕ {i // ¬P i} ≃ ι := Equiv.sumCompl P
  have hr : reindex e.symm e.symm (diagonal fun i => if P i then (1 : R) else 0) =
      fromBlocks 1 0 0 0 := by
    apply Matrix.ext
    rintro (i|i) (k|k) <;> simp [e, Matrix.diagonal_apply, Matrix.one_apply, Subtype.ext_iff, i.2]
    exact fun h => (k.2 (h ▸ i.2)).elim
  have hb : fromBlocks (1 : Matrix {i // P i} {i // P i} R) 0 0 (0 : Matrix {i // ¬P i} {i // ¬P i} R) *
      fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 := by
    simp [fromBlocks_multiply]
  have hq : reindex e.symm e.symm (diagonal fun i => if P i then (1 : R) else 0) *
      reindex e.symm e.symm (diagonal fun i => if P i then (1 : R) else 0) =
      reindex e.symm e.symm (diagonal fun i => if P i then (1 : R) else 0) := by
    rw [hr, hb]
  have h1 : reindex (Fintype.equivFin {i // P i}) (Fintype.equivFin {i // P i}) (1 : Matrix {i // P i} {i // P i} R) = 1 := by
    simp
  rw [← idemClass_reindex e.symm _ h hq, idemClass_congr hq hb hr, idemClass_blocks _ _ (mul_one 1) (mul_zero 0),
    idemClass_zero, add_zero, ← idemClass_reindex (Fintype.equivFin {i // P i}) _ (mul_one 1) (by rw [h1, mul_one])]
  exact idemClass_congr _ _ h1

theorem class_of_path {N : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (v : Matrix (Fin N) (Fin N) R) (H : C(I, Matrix (Fin N) (Fin N) R)) (hH : ∀ t, H t * H t = H t)
    (h0 : H 0 = v) (e : ι ≃ Fin N) (J : Matrix ι ν R) (b : Matrix ν ι R) (p : Matrix ν ν R)
    (hp : p * p = p) (P : ι → Prop) [DecidablePred P]
    (h1 : H 1 = reindex e e (J * b + diagonal fun i => if P i then (1 : R) else 0))
    (hJp : J * p * b = J * b) (hbJ : b * (J * p) = p)
    (hbf : b * (diagonal fun i => if P i then (1 : R) else 0) = 0)
    (hfJ : (diagonal fun i => if P i then (1 : R) else 0) * J = 0) :
    ∃ h : v * v = v, idemClass 𝕜 v h = idemClass 𝕜 p hp +
      idemClass 𝕜 (1 : Matrix (Fin (Fintype.card {i // P i})) (Fin (Fintype.card {i // P i})) R)
        (mul_one 1) := by
  obtain ⟨f, hfdef⟩ : ∃ f : Matrix ι ι R, f = diagonal fun i => if P i then 1 else 0 := ⟨_, rfl⟩
  rw [← hfdef] at h1 hbf hfJ
  have hf : f * f = f := by
    rw [hfdef, diagonal_mul_diagonal]
    congr 1
    ext i
    split_ifs <;> simp
  have hu : J * b * (J * b) = J * b := by
    calc J * b * (J * b) = J * p * b * (J * p * b) := by rw [hJp]
      _ = J * (p * (b * (J * p)) * b) := by simp only [Matrix.mul_assoc]
      _ = J * b := by rw [hbJ, hp, ← Matrix.mul_assoc, hJp]
  have huf : J * b * f = 0 := by rw [Matrix.mul_assoc, hbf, Matrix.mul_zero]
  have hfu : f * (J * b) = 0 := by rw [← Matrix.mul_assoc, hfJ, Matrix.zero_mul]
  have hsum : (J * b + f) * (J * b + f) = J * b + f := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hu, huf, hfu, hf, add_zero, zero_add]
  have hr : reindex e e (J * b + f) * reindex e e (J * b + f) = reindex e e (J * b + f) := by
    rw [← h1]
    exact hH 1
  have hv : v * v = v := h0 ▸ hH 0
  refine ⟨hv, ?_⟩
  have hx : J * p * b * (J * p * b) = J * p * b := by rw [hJp, hu]
  have hy : b * (J * p) * (b * (J * p)) = b * (J * p) := by rw [hbJ, hp]
  have hd : (diagonal fun i => if P i then (1 : R) else 0) * (diagonal fun i => if P i then 1 else 0) =
      diagonal fun i => if P i then 1 else 0 := hfdef ▸ hf
  rw [← idemClass_congr (hH 0) hv h0, idemClass_path H hH, idemClass_congr (hH 1) hr h1,
    idemClass_reindex e _ hsum hr, idemClass_add _ _ hu hf huf hfu hsum,
    idemClass_congr hf hd hfdef, idemClass_indicator P hd, idemClass_congr hu hx hJp.symm,
    idemClass_mvn _ _ hx hy, idemClass_congr hy hp hbJ]

end Bost.Finite
