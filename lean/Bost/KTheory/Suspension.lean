module

public import Bost.KTheory.CubeTransfer
public import Bost.TopK.Shift
public import Bost.TopK.Periodicity
public import Bost.LocallyCompact.SuspendedCubeAssembly

@[expose] public section

noncomputable section
open scoped ZeroAtInfty Classical unitInterval Topology Topology.Homotopy
open Set Topology WithLp Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic GenLoop
open Bost.LocallyCompact.CellBoundary
open Bost.Period (changeAxes)

namespace Bost.KTheory

def cubeInterior (P : Type) : Set (P → I) := (Cube.boundary P)ᶜ

theorem isOpen_cubeInterior (P : Type) [Finite P] : IsOpen (cubeInterior P) := by
  have h : Cube.boundary P = ⋃ i : P, (fun u : P → I => u i) ⁻¹' ({0, 1} : Set I) := by
    ext u
    simp [Cube.boundary]
  unfold cubeInterior
  rw [h]
  exact (isClosed_iUnion_of_finite fun i =>
    (Set.toFinite ({0, 1} : Set I)).isClosed.preimage (continuous_apply i)).isOpen_compl

theorem notMem_cubeInterior {P : Type} {w : P → I} (hw : w ∈ Cube.boundary P) :
    w ∉ cubeInterior P := fun h => h hw

theorem mem_boundary_of_notMem {P : Type} {w : P → I} (hw : w ∉ cubeInterior P) :
    w ∈ Cube.boundary P := not_not.mp hw

section Axes

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {j k : ℤ} (n : ℕ)

def shiftAxes {m m' : ℕ} (h : n + axisSize 𝕜 j m = axisSize 𝕜 k m') :
    Fin n ⊕ axis 𝕜 j m ≃ axis 𝕜 k m' :=
  ((Equiv.sumCongr (Equiv.refl (Fin n)) (axisEnum 𝕜 j m)).trans finSumFinEquiv).trans
    ((finCongr h).trans (axisEnum 𝕜 k m').symm)

theorem shiftAxes_val {m m' : ℕ} (h : n + axisSize 𝕜 j m = axisSize 𝕜 k m')
    (x : Fin n ⊕ axis 𝕜 j m) : (axisEnum 𝕜 k m' (shiftAxes n h x)).val =
      (finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin n)) (axisEnum 𝕜 j m) x)).val := by
  unfold shiftAxes
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem shiftAxes_next {m m' : ℕ} (h : n + axisSize 𝕜 j m = axisSize 𝕜 k m')
    (h' : n + axisSize 𝕜 j (m + 1) = axisSize 𝕜 k (m' + 1)) :
    (Equiv.sumAssoc (Fin n) (axis 𝕜 j m) (B 𝕜)).trans (shiftAxes n h') =
      Equiv.sumCongr (shiftAxes n h) (Equiv.refl (B 𝕜)) := by
  apply Equiv.ext
  intro x
  apply (axisEnum 𝕜 k (m' + 1)).injective
  apply Fin.ext
  rcases x with (i | y) | v
  · change (axisEnum 𝕜 k (m' + 1) (shiftAxes n h' (Sum.inl i))).val =
      (axisEnum 𝕜 k m' (shiftAxes n h (Sum.inl i))).val
    rw [shiftAxes_val n h', shiftAxes_val n h]
    simp
  · change (axisEnum 𝕜 k (m' + 1) (shiftAxes n h' (Sum.inr (Sum.inl y)))).val =
      (axisEnum 𝕜 k m' (shiftAxes n h (Sum.inr y))).val
    rw [shiftAxes_val n h', shiftAxes_val n h]
    change n + (axisEnum 𝕜 j (m + 1) (Sum.inl y)).val = n + (axisEnum 𝕜 j m y).val
    rw [axisEnum_inl]
  · change (axisEnum 𝕜 k (m' + 1) (shiftAxes n h' (Sum.inr (Sum.inr v)))).val =
      axisSize 𝕜 k m' + (bottEnum 𝕜 v).val
    refine (shiftAxes_val n h' _).trans ?_
    change n + (axisSize 𝕜 j m + (bottEnum 𝕜 v).val) = axisSize 𝕜 k m' + (bottEnum 𝕜 v).val
    omega

theorem shiftAxes_next_symm {m m' : ℕ} (h : n + axisSize 𝕜 j m = axisSize 𝕜 k m')
    (h' : n + axisSize 𝕜 j (m + 1) = axisSize 𝕜 k (m' + 1)) :
    (shiftAxes n h').symm = (Equiv.sumCongr (shiftAxes n h).symm (Equiv.refl (B 𝕜))).trans
      (Equiv.sumAssoc (Fin n) (axis 𝕜 j m) (B 𝕜)) := by
  apply Equiv.ext
  intro y
  apply (shiftAxes n h').injective
  rw [Equiv.apply_symm_apply]
  rcases y with a | v
  · have e1 := DFunLike.congr_fun (shiftAxes_next n h h') (Sum.inl ((shiftAxes n h).symm a))
    exact (e1.trans (congrArg Sum.inl (Equiv.apply_symm_apply (shiftAxes n h) a))).symm
  · exact (DFunLike.congr_fun (shiftAxes_next n h h') (Sum.inr v)).symm

abbrev SuspS (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) (n m b : ℕ) : Prop :=
  n + axisSize 𝕜 j (m + 1) = axisSize 𝕜 (j + n) (b + 1)

theorem suspS_iff {m b : ℕ} : SuspS 𝕜 j n m b ↔ (|j| + m : ℤ) = |j + n| + b := by
  unfold SuspS
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_add, axisSize_cast, axisSize_cast]
  generalize hd : (bdim 𝕜 : ℤ) = d
  have hd0 : d ≠ 0 := by
    rw [← hd]
    exact Int.natCast_ne_zero.mpr (Nat.succ_ne_zero _)
  push_cast
  constructor
  · intro h
    apply mul_left_cancel₀ hd0
    linear_combination h
  · intro h
    linear_combination d * h

theorem suspS_succ {m b : ℕ} (h : SuspS 𝕜 j n m b) : SuspS 𝕜 j n (m + 1) (b + 1) := by
  rw [suspS_iff] at h ⊢
  push_cast
  linarith

theorem suspS_unique {m b b' : ℕ} (h : SuspS 𝕜 j n m b) (h' : SuspS 𝕜 j n m b') : b = b' := by
  rw [suspS_iff] at h h'
  exact_mod_cast (by linarith : (b : ℤ) = b')

theorem abs_add_natCast_le (x : ℤ) : |x + n| ≤ |x| + n := by
  have := abs_add_le x (n : ℤ)
  rwa [abs_of_nonneg (Int.natCast_nonneg n)] at this

theorem le_abs_add_natCast (x : ℤ) : |x| ≤ |x + n| + n := by
  have := abs_add_le (x + n) (-(n : ℤ))
  rwa [add_neg_cancel_right, abs_neg, abs_of_nonneg (Int.natCast_nonneg n)] at this

theorem suspS_exists {m : ℕ} (hm : n ≤ m) : ∃ b, SuspS 𝕜 j n m b := by
  have h1 := abs_add_natCast_le n j
  have h2 : (n : ℤ) ≤ m := by exact_mod_cast hm
  have h3 : (0 : ℤ) ≤ |j| + m - |j + n| := by linarith
  refine ⟨(|j| + m - |j + n|).toNat, ?_⟩
  rw [suspS_iff, Int.toNat_of_nonneg h3]
  ring

theorem suspS_exists_left {b : ℕ} (hb : n ≤ b) : ∃ m, SuspS 𝕜 j n m b := by
  have h1 := le_abs_add_natCast n j
  have h2 : (n : ℤ) ≤ b := by exact_mod_cast hb
  have h3 : (0 : ℤ) ≤ |j + n| + b - |j| := by linarith
  refine ⟨(|j + n| + b - |j|).toNat, ?_⟩
  rw [suspS_iff, Int.toNat_of_nonneg h3]
  ring

theorem suspS_unique_left {m m' b : ℕ} (h : SuspS 𝕜 j n m b) (h' : SuspS 𝕜 j n m' b) : m = m' := by
  rw [suspS_iff] at h h'
  exact_mod_cast (by linarith : (m : ℤ) = m')

theorem suspS_large {m b : ℕ} (hm : 2 * n ≤ m) (h : SuspS 𝕜 j n m b) : n ≤ b := by
  have h1 := abs_add_natCast_le n j
  rw [suspS_iff] at h
  have : (2 * n : ℤ) ≤ m := by exact_mod_cast hm
  have : (n : ℤ) ≤ b := by linarith
  exact_mod_cast this

theorem suspS_large_left {m b : ℕ} (hb : 2 * n ≤ b) (h : SuspS 𝕜 j n m b) : n ≤ m := by
  have h1 := le_abs_add_natCast n j
  rw [suspS_iff] at h
  have : (2 * n : ℤ) ≤ b := by exact_mod_cast hb
  have : (n : ℤ) ≤ m := by linarith
  exact_mod_cast this

end Axes

section Cubes

variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {N : Type}

local notation "𝓡" => BanachUnitization 𝕜 (C₀(cubeInterior (Fin n), A))
local notation "𝓓" => BanachUnitization 𝕜 A
local notation "𝓤" => isOpen_cubeInterior (Fin n)

theorem normalized_changeAxes {E Q : Type*} [NormedRing E] [NormedRing Q] [NormedAlgebra 𝕜 E]
    [NormedAlgebra 𝕜 Q] (q : E →A[𝕜] Q) {M : Type} (e : N ≃ M) {p : Cubes E ι N}
    (hp : IsNormalized q p) : IsNormalized q (changeAxes e p) := fun _ => hp _

def evalMap : C((Fin n → I) × Proj 𝓡 ι, Proj 𝓓 ι) :=
  ⟨_, continuous_evalProj (𝕜 := 𝕜) (A := A) (ι := ι) 𝓤⟩

theorem evalMap_apply (w : Fin n → I) (r : Proj 𝓡 ι) :
    evalMap n (w, r) = onProj (cellEvaluation 𝓤 w) r := rfl

def ev (p : Cubes 𝓡 ι N) (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) : Cubes 𝓓 ι (Fin n ⊕ N) where
  val := (evalMap n).comp ⟨fun z => (fun i => z (.inl i), p (fun i => z (.inr i))),
    (continuous_pi fun i => continuous_apply _).prodMk
      (p.val.continuous.comp (continuous_pi fun i => continuous_apply _))⟩
  property := by
    rintro z ⟨i, hi⟩
    change onProj (A := 𝓡) («D» := 𝓓) (cellEvaluation 𝓤 (fun k => z (.inl k))) (p (fun k => z (.inr k))) = _
    cases i with
    | inl i =>
      have hb : (fun k : Fin n => z (.inl k)) ∈ Cube.boundary (Fin n) := ⟨i, hi⟩
      exact evalProj_offInterior 𝓤 _ (notMem_cubeInterior hb) _ (hp _)
    | inr i =>
      have hb : (fun k : N => z (.inr k)) ∈ Cube.boundary N := ⟨i, hi⟩
      have hpx : p (fun k => z (.inr k)) = reference 𝓡 ι := p.property _ hb
      rw [hpx, onProj_ref]

theorem ev_apply0 (p : Cubes 𝓡 ι N) (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) (z : Fin n ⊕ N → I) :
    ev n p hp z = evalMap n (fun i => z (.inl i), p (fun i => z (.inr i))) :=
  rfl

theorem ev_apply (p : Cubes 𝓡 ι N) (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) (z : Fin n ⊕ N → I) :
    ev n p hp z = onProj (cellEvaluation 𝓤 (fun i => z (.inl i))) (p (fun i => z (.inr i))) :=
  (ev_apply0 n p hp z).trans (evalMap_apply n _ _)

theorem ev_normalized (p : Cubes 𝓡 ι N) (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) :
    IsNormalized (scalarQuotient 𝕜 («I» := A)) (ev n p hp) := by
  intro z
  rw [ev_apply]
  apply Subtype.ext
  apply Matrix.ext
  intro i k
  exact (cellEvaluation_scalar 𝓤 _ _).trans
    (congrArg (fun r : Proj 𝕜 ι => r.val i k) (hp (fun i => z (.inr i))))

def slicesOf (q : Cubes 𝓓 ι (Fin n ⊕ N)) : C(N → I, C(Fin n → I, Proj 𝓓 ι)) :=
  (q.val.comp ⟨fun z : (N → I) × (Fin n → I) => Sum.elim z.2 z.1, by
    apply continuous_pi
    rintro (i | i)
    · exact (continuous_apply i).comp continuous_snd
    · exact (continuous_apply i).comp continuous_fst⟩).curry

theorem slicesOf_apply (q : Cubes 𝓓 ι (Fin n ⊕ N)) (x : N → I) (w : Fin n → I) :
    slicesOf n q x w = q (Sum.elim w x) := rfl

theorem slicesOf_scalar (q : Cubes 𝓓 ι (Fin n ⊕ N))
    (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q) (x : N → I) (w : Fin n → I) :
    onProj (scalarQuotient 𝕜 («I» := A)) (slicesOf n q x w) = reference 𝕜 ι := by
  rw [slicesOf_apply]
  exact hq _

theorem slicesOf_boundary (q : Cubes 𝓓 ι (Fin n ⊕ N)) (x : N → I) (w : Fin n → I)
    (hw : w ∉ cubeInterior (Fin n)) : slicesOf n q x w = reference 𝓓 ι := by
  obtain ⟨i, hi⟩ := mem_boundary_of_notMem hw
  have hb : Sum.elim w x ∈ Cube.boundary (Fin n ⊕ N) := ⟨.inl i, hi⟩
  rw [slicesOf_apply]
  exact q.property _ hb

theorem assembleProjection_congr {p p' : C(Fin n → I, Proj 𝓓 ι)} (h : p = p')
    (hP : ∀ x, onProj (scalarQuotient 𝕜 («I» := A)) (p x) = reference 𝕜 ι)
    (hB : ∀ x ∉ cubeInterior (Fin n), p x = reference 𝓓 ι)
    (hP' : ∀ x, onProj (scalarQuotient 𝕜 («I» := A)) (p' x) = reference 𝕜 ι)
    (hB' : ∀ x ∉ cubeInterior (Fin n), p' x = reference 𝓓 ι) :
    assembleProjection 𝓤 p hP hB = assembleProjection 𝓤 p' hP' hB' := by
  subst h
  rfl

def asmMap (q : Cubes 𝓓 ι (Fin n ⊕ N)) (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q) :
    C(N → I, Proj 𝓡 ι) :=
  ⟨_, continuous_assembleProjection 𝓤 (slicesOf n q) (slicesOf n q).continuous
      (slicesOf_scalar n q hq) (slicesOf_boundary n q)⟩

theorem asmMap_apply (q : Cubes 𝓓 ι (Fin n ⊕ N))
    (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q) (x : N → I) :
    asmMap n q hq x = assembleProjection 𝓤 (slicesOf n q x)
      (slicesOf_scalar n q hq x) (slicesOf_boundary n q x) := rfl

def asm (q : Cubes 𝓓 ι (Fin n ⊕ N)) (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q) :
    Cubes 𝓡 ι N where
  val := asmMap n q hq
  property := by
    intro x hx
    rw [asmMap_apply]
    apply evalProj_injective 𝓤
    funext w
    change onProj (A := 𝓡) («D» := 𝓓) (cellEvaluation 𝓤 w) (assembleProjection 𝓤 (slicesOf n q x)
      (slicesOf_scalar n q hq x) (slicesOf_boundary n q x)) =
      onProj (A := 𝓡) («D» := 𝓓) (cellEvaluation 𝓤 w) (reference 𝓡 ι)
    rw [evalProj_assembleProjection, onProj_ref, slicesOf_apply]
    obtain ⟨i, hi⟩ := hx
    have hb : Sum.elim w x ∈ Cube.boundary (Fin n ⊕ N) := ⟨.inr i, hi⟩
    exact q.property _ hb

theorem asm_apply0 (q : Cubes 𝓓 ι (Fin n ⊕ N))
    (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q) (x : N → I) :
    asm n q hq x = asmMap n q hq x := rfl

theorem asm_apply (q : Cubes 𝓓 ι (Fin n ⊕ N)) (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q)
    (x : N → I) : asm n q hq x = assembleProjection 𝓤 (slicesOf n q x)
      (slicesOf_scalar n q hq x) (slicesOf_boundary n q x) :=
  (asm_apply0 n q hq x).trans (asmMap_apply n q hq x)

theorem asm_normalized (q : Cubes 𝓓 ι (Fin n ⊕ N))
    (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q) :
    IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) (asm n q hq) := by
  intro x
  rw [asm_apply]
  exact assembleProjection_normalized 𝓤 _ _ _

theorem ev_asm (q : Cubes 𝓓 ι (Fin n ⊕ N)) (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q) :
    ev n (asm n q hq) (asm_normalized n q hq) = q := by
  apply GenLoop.ext
  intro z
  rw [ev_apply, asm_apply, evalProj_assembleProjection, slicesOf_apply]
  congr 1
  funext i
  cases i <;> rfl

theorem asm_ev (p : Cubes 𝓡 ι N) (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) :
    asm n (ev n p hp) (ev_normalized n p hp) = p := by
  apply GenLoop.ext
  intro x
  rw [asm_apply]
  apply evalProj_injective 𝓤
  funext w
  change onProj (A := 𝓡) («D» := 𝓓) (cellEvaluation 𝓤 w) (assembleProjection 𝓤 (slicesOf n (ev n p hp) x)
    (slicesOf_scalar n _ (ev_normalized n p hp) x) (slicesOf_boundary n _ x)) =
    onProj (A := 𝓡) («D» := 𝓓) (cellEvaluation 𝓤 w) (p x)
  rw [evalProj_assembleProjection, slicesOf_apply, ev_apply]
  rfl

theorem asm_congr {q q' : Cubes 𝓓 ι (Fin n ⊕ N)} (h : q = q')
    (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q)
    (hq' : IsNormalized (scalarQuotient 𝕜 («I» := A)) q') : asm n q hq = asm n q' hq' := by
  subst h
  rfl

theorem asm_eq_of_ev {q : Cubes 𝓓 ι (Fin n ⊕ N)} (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q)
    {r : Cubes 𝓡 ι N} (hr : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) r) (h : ev n r hr = q) :
    asm n q hq = r :=
  (asm_congr n h.symm hq (ev_normalized n r hr)).trans (asm_ev n r hr)

theorem ev_hom {p p' : Cubes 𝓡 ι N} (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p)
    (hp' : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p') (H : I × (N → I) → Proj 𝓡 ι) (hc : Continuous H)
    (hn : ∀ z, onProj (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) (H z) = reference 𝕜 ι)
    (h0 : ∀ x, H (0, x) = p x) (h1 : ∀ x, H (1, x) = p' x)
    (hb : ∀ t x, x ∈ Cube.boundary N → H (t, x) = reference 𝓡 ι) :
    GenLoop.Homotopic (ev n p hp) (ev n p' hp') := by
  have h₁ : Continuous (fun z : I × (Fin n ⊕ N → I) => fun i : Fin n => z.2 (.inl i)) :=
    continuous_pi fun i => (continuous_apply _).comp continuous_snd
  have h₂ : Continuous (fun z : I × (Fin n ⊕ N → I) => fun i : N => z.2 (.inr i)) :=
    continuous_pi fun i => (continuous_apply _).comp continuous_snd
  refine post_hom (fun z => evalMap n (fun i => z.2 (.inl i), H (z.1, fun i => z.2 (.inr i))))
    ((evalMap n).continuous.comp (h₁.prodMk (hc.comp (continuous_fst.prodMk h₂)))) ?_ ?_ ?_
  · intro x
    exact congrArg (fun r => evalMap n (fun i => x (.inl i), r)) (h0 _)
  · intro x
    exact congrArg (fun r => evalMap n (fun i => x (.inl i), r)) (h1 _)
  · rintro t z ⟨i, hi⟩
    cases i with
    | inl i =>
      have hz : (fun k : Fin n => z (.inl k)) ∈ Cube.boundary (Fin n) := ⟨i, hi⟩
      exact evalProj_offInterior 𝓤 _ (notMem_cubeInterior hz) _ (hn _)
    | inr i =>
      have hz : (fun k : N => z (.inr k)) ∈ Cube.boundary N := ⟨i, hi⟩
      exact (congrArg (fun r => evalMap n (fun k => z (.inl k), r)) (hb t _ hz)).trans
        (onProj_ref _)

theorem asm_hom {q q' : Cubes 𝓓 ι (Fin n ⊕ N)} (hq : IsNormalized (scalarQuotient 𝕜 («I» := A)) q)
    (hq' : IsNormalized (scalarQuotient 𝕜 («I» := A)) q') (H : I × (Fin n ⊕ N → I) → Proj 𝓓 ι)
    (hc : Continuous H) (hn : ∀ z, onProj (scalarQuotient 𝕜 («I» := A)) (H z) = reference 𝕜 ι)
    (h0 : ∀ x, H (0, x) = q x) (h1 : ∀ x, H (1, x) = q' x)
    (hb : ∀ t x, x ∈ Cube.boundary (Fin n ⊕ N) → H (t, x) = reference 𝓓 ι) :
    GenLoop.Homotopic (asm n q hq) (asm n q' hq') := by
  let G : C((I × (N → I)) × (Fin n → I), Proj 𝓓 ι) :=
    ⟨fun z => H (z.1.1, Sum.elim z.2 z.1.2), hc.comp (continuous_fst.fst.prodMk (by
      apply continuous_pi
      rintro (i | i)
      · exact (continuous_apply i).comp continuous_snd
      · exact (continuous_apply i).comp continuous_fst.snd))⟩
  let Fs : C(I × (N → I), C(Fin n → I, Proj 𝓓 ι)) := G.curry
  have hScalar : ∀ z w, onProj (scalarQuotient 𝕜 («I» := A)) (Fs z w) = reference 𝕜 ι :=
    fun z w => hn _
  have hBound : ∀ z w, w ∉ cubeInterior (Fin n) → Fs z w = reference 𝓓 ι := by
    intro z w hw
    obtain ⟨i, hi⟩ := mem_boundary_of_notMem hw
    exact hb _ _ ⟨.inl i, hi⟩
  refine post_hom _ (continuous_assembleProjection 𝓤 Fs Fs.continuous hScalar hBound) ?_ ?_ ?_
  · intro x
    rw [asm_apply]
    exact assembleProjection_congr n (ContinuousMap.ext fun w => h0 _) (hScalar _) (hBound _)
      (slicesOf_scalar n q hq x) (slicesOf_boundary n q x)
  · intro x
    rw [asm_apply]
    exact assembleProjection_congr n (ContinuousMap.ext fun w => h1 _) (hScalar _) (hBound _)
      (slicesOf_scalar n q' hq' x) (slicesOf_boundary n q' x)
  · intro t x hx
    obtain ⟨i, hi⟩ := hx
    exact (assembleProjection_congr n (p' := ContinuousMap.const _ (reference 𝓓 ι))
      (ContinuousMap.ext fun w => hb t _ ⟨.inr i, hi⟩) (hScalar _) (hBound _)
      (fun _ => onProj_ref _) (fun _ _ => rfl)).trans (assembleProjection_reference 𝓤)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
omit [NeZero (BottData.c 𝕜)] in
theorem ev_place {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (e : ι ⊕ α ≃ κ) (p : Cubes 𝓡 ι N) (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) :
    ev n (Cubes.place e p) (normalized_place _ e hp) = Cubes.place e (ev n p hp) := by
  apply GenLoop.ext
  intro z
  rw [ev_apply]
  change onProj (A := 𝓡) («D» := 𝓓) (cellEvaluation 𝓤 (fun i => z (.inl i)))
      (relabel e (blockSum (p (fun i => z (.inr i))) (reference 𝓡 α))) =
    relabel e (blockSum (ev n p hp z) (reference 𝓓 α))
  rw [onRelabel, onBlockSum, onProj_ref, ev_apply]

omit [NeZero (BottData.d 𝕜)] in
omit [NeZero (BottData.c 𝕜)] in
theorem ev_susp (p : Cubes 𝓡 ι N) (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) :
    ev n (Cubes.susp (𝕜 := 𝕜) p) (normalized_susp _ hp) =
      changeAxes (Equiv.sumAssoc (Fin n) N (B 𝕜)) (Cubes.susp (𝕜 := 𝕜) (ev n p hp)) := by
  apply GenLoop.ext
  intro z
  rw [ev_apply]
  change onProj (A := 𝓡) («D» := 𝓓) (cellEvaluation 𝓤 (fun i => z (.inl i)))
      (bott (expand 1 (fun i : B 𝕜 => z (.inr (.inr i)))) (p (fun i => z (.inr (.inl i))))) =
    bott (expand 1 (fun i : B 𝕜 => z (.inr (.inr i)))) (ev n p hp (fun i => z (Equiv.sumAssoc (Fin n) N (B 𝕜) (.inl i))))
  rw [onBott, ev_apply]
  rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem ev_trans [DecidableEq N] (i : N) (p p' : Cubes 𝓡 ι N)
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) (hp' : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p') :
    ev n (transAt i p p') (normalized_transAt _ i hp hp') =
      transAt (.inr i) (ev n p hp) (ev n p' hp') := by
  apply GenLoop.ext
  intro z
  rw [ev_apply]
  have hr (s : I) : (fun k : N => Function.update z (.inr i) s (.inr k)) =
      Function.update (fun k : N => z (.inr k)) i s := by
    funext k
    by_cases h : k = i
    · subst h
      simp
    · simp [h]
  have hl (s : I) : (fun k : Fin n => Function.update z (.inr i) s (.inl k)) =
      fun k => z (.inl k) := by
    funext k
    simp
  simp only [transAt, GenLoop.coe_copy]
  split
  · rw [ev_apply, hl, hr]
  · rw [ev_apply, hl, hr]

end Cubes

section Transfer

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A] (n : ℕ) (j : ℤ)

local notation "𝓢" => (C₀(cubeInterior (Fin n), A))

def evTransfer :
    CubeTransfer (scalarQuotient 𝕜 («I» := 𝓢)) (scalarQuotient 𝕜 («I» := A)) j (j + n) where
  sec := scalarSection 𝕜
  sec_spec := scalarQuotient_section 𝕜
  S := SuspS 𝕜 j n
  start := n
  succ := suspS_succ n
  unique := suspS_unique n
  exists_stage := suspS_exists n
  T h := fun p hp => changeAxes (shiftAxes n h) (ev n p hp)
  normalized h := fun p hp => normalized_changeAxes _ _ (ev_normalized n p hp)
  place h := fun e p hp => homotopic_of_eq (by
    change changeAxes _ (ev n (Cubes.place e p) _) = _
    rw [ev_place n e p hp]
    rfl)
  susp h := fun p hp => homotopic_of_eq (by
    change changeAxes (shiftAxes n (suspS_succ n h))
      (ev n (Cubes.susp (𝕜 := 𝕜) p) (normalized_susp _ hp)) =
      Cubes.susp (changeAxes (shiftAxes n h) (ev n p hp))
    exact ((congrArg (changeAxes (shiftAxes n (suspS_succ n h))) (ev_susp n p hp)).trans
      (changeAxes_trans _ _ _)).trans
      ((congrArg (fun e => changeAxes e (Cubes.susp (𝕜 := 𝕜) (ev n p hp)))
        (shiftAxes_next n h (suspS_succ n h))).trans (changeAxes_susp _ _)))
  hom h := fun hp hp' H hc hn h0 h1 hb =>
    Bost.Period.preservesHomotopy _ (ev_hom n hp hp' H hc hn h0 h1 hb)

def asmTransfer :
    CubeTransfer (scalarQuotient 𝕜 («I» := A)) (scalarQuotient 𝕜 («I» := 𝓢)) (j + n) j where
  sec := scalarSection 𝕜
  sec_spec := scalarQuotient_section 𝕜
  S b m := SuspS 𝕜 j n m b
  start := n
  succ h := suspS_succ n h
  unique h h' := suspS_unique_left n h h'
  exists_stage hb := suspS_exists_left n hb
  T h := fun q hq => asm n (changeAxes (shiftAxes n h).symm q) (normalized_changeAxes _ _ hq)
  normalized h := fun q hq => asm_normalized n _ _
  place h := fun e q hq => homotopic_of_eq (by
    refine asm_eq_of_ev n _ (normalized_place _ e (asm_normalized n _ _)) ?_
    rw [ev_place n e _ (asm_normalized n _ _), ev_asm]
    rfl)
  susp h := fun q hq => homotopic_of_eq (by
    refine asm_eq_of_ev n _ (normalized_susp _ (asm_normalized n _ _)) ?_
    refine (ev_susp n _ (asm_normalized n _ _)).trans ?_
    rw [ev_asm]
    exact (congrArg (fun e => changeAxes e (Cubes.susp (𝕜 := 𝕜) q))
      (shiftAxes_next_symm n h (suspS_succ n h))).symm)
  hom h := fun hq hq' H hc hn h0 h1 hb => by
    refine asm_hom n _ _ (fun z => H (z.1, fun c => z.2 ((shiftAxes n h).symm c)))
      (hc.comp (continuous_fst.prodMk (continuous_pi fun c =>
        (continuous_apply _).comp continuous_snd))) (fun z => hn _) (fun x => h0 _)
      (fun x => h1 _) ?_
    rintro t x ⟨i, hi⟩
    exact hb t _ ⟨shiftAxes n h i, by simpa using hi⟩

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem evTransfer_trans {m b : ℕ} (h : (evTransfer (𝕜 := 𝕜) (A := A) n j).S m b)
    (i : axis 𝕜 j (m + 1)) (p p' : Family 𝕜 (BanachUnitization 𝕜 𝓢) j m)
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) (hp' : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p') :
    ∃ i' : axis 𝕜 (j + n) (b + 1), (evTransfer n j).T h (transAt i p p')
        (normalized_transAt _ i hp hp') =
      transAt i' ((evTransfer n j).T h p hp) ((evTransfer n j).T h p' hp') := by
  refine ⟨shiftAxes n h (.inr i), ?_⟩
  change changeAxes _ (ev n (transAt i p p') _) = _
  rw [ev_trans n i p p' hp hp']
  exact Bost.Period.preservesTrans _ _ _ _

def suspensionK : NonUnitalK 𝕜 («I» := 𝓢) j ≃+ NonUnitalK 𝕜 («I» := A) (j + n) where
  toFun := (evTransfer n j).map
  invFun := (asmTransfer n j).map
  left_inv := (evTransfer n j).map_left_inverse (asmTransfer n j) id
    ⟨2 * n, fun hm h => suspS_large n hm h⟩
    (fun h _ _ _ p hp => homotopic_of_eq (by
      change asm n (changeAxes (shiftAxes n h).symm (changeAxes (shiftAxes n h) (ev n p hp))) _ = p
      refine asm_eq_of_ev n _ hp ?_
      rw [changeAxes_trans, Equiv.self_trans_symm, changeAxes_refl]))
  right_inv := (asmTransfer n j).map_left_inverse (evTransfer n j) id
    ⟨2 * n, fun hb h => suspS_large_left n hb h⟩
    (fun h _ _ _ q hq => homotopic_of_eq (by
      change changeAxes (shiftAxes n h) (ev n (asm n (changeAxes (shiftAxes n h).symm q) _) _) = q
      rw [ev_asm, changeAxes_trans, Equiv.symm_trans_self, changeAxes_refl]))
  map_add' := (evTransfer n j).map_add (fun h => ⟨Classical.arbitrary _,
    fun p p' hp hp' => (evTransfer_trans n j h _ p p' hp hp').imp fun _ he => homotopic_of_eq he⟩)

theorem suspensionK_apply {m b : ℕ} (h : SuspS 𝕜 j n m b) (hm : n ≤ m) {ι : Type} [Fintype ι]
    [DecidableEq ι] (p : Cubes (BanachUnitization 𝕜 𝓢) ι (axis 𝕜 j (m + 1)))
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := (C₀(cubeInterior (Fin n), A)))) p) (x : NonUnitalK 𝕜 («I» := 𝓢) j)
    (hx : classAt m p = x.1) :
    (suspensionK n j x).1 = classAt b (changeAxes (shiftAxes n h) (ev n p hp)) :=
  (evTransfer n j).map_eq x hm h p hp hx

end Transfer

end Bost.KTheory
