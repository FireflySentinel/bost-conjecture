module

public import Bost.WordKer

@[expose] public section

noncomputable section
open Filter Topology
open scoped Matrix.Norms.Operator ENNReal unitInterval
namespace Bost
variable {H S R X : Type*} [Group H] [Fintype S] [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R] [TopologicalSpace X]

omit [NormedAlgebra ℝ R] in
theorem continuous_wordVal {p : X → H → R} (hp : ∀ g, Continuous fun x => p x g) (l : List H) :
    Continuous fun x => wordVal (p x) l := by
  classical
  simp only [wordVal_eq]
  refine (Ell1.continuous_single l.prod).comp ?_
  induction l with
  | nil => exact continuous_const
  | cons g l ih => exact (hp g).mul ih

namespace WordKer
variable {k : WordKer H S} {A : H → ℝ≥0∞} {p : H → R}

omit [NormedAlgebra ℝ R] [CompleteSpace R] [Group H] in
theorem row_finite (h : ∀ i, k.rowSum A i ≠ ⊤) (hp : ∀ g, ‖p g‖ₑ ≤ A g) :
    ∀ i, k.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤ :=
  fun i => ne_top_of_le_ne_top (h i) (k.rowSum_mono i hp)

theorem entry_eval_le (h1 : ‖(1 : R)‖ ≤ 1) (k : WordKer H S)
    (hp : ∀ g, ‖p g‖ₑ ≤ A g) (i j : S) :
    ‖k.eval p i j‖ₑ ≤ k.rowSum A i := by
  refine enorm_tsum_le_tsum_enorm.trans ((tsum_enorm_eval_le k p i j).trans ?_)
  rw [max_one_enorm_eq h1,one_mul]
  exact (k.entrySum_le_rowSum _ i j).trans (k.rowSum_mono i hp)

theorem continuous_eval_const (h1 : ‖(1 : R)‖ ≤ 1) (h : ∀ i, k.rowSum A i ≠ ⊤)
    {p : X → H → R} (hp : ∀ g, Continuous fun x => p x g)
    (hd : ∀ x g, ‖p x g‖ₑ ≤ A g) (i j : S) : Continuous fun x => k.eval (p x) i j := by
  let u (l : List H) := ‖k l i j‖ₑ * (l.map A).prod
  have hu : ∑' l, u l ≠ ⊤ := ne_top_of_le_ne_top (h i) (k.entrySum_le_rowSum A i j)
  refine continuous_tsum (fun l => (continuous_const (y := k l i j)).smul (continuous_wordVal hp l))
    (ENNReal.summable_toReal hu) ?_
  intro l x
  have he : ‖k l i j • wordVal (p x) l‖ₑ ≤ u l := by
    refine enorm_smul_le.trans (mul_le_mul_right ((enorm_wordVal_le (p x) l).trans ?_) _)
    rw [max_one_enorm_eq h1,one_mul]
    exact list_prod_mono (hd x) l
  simpa using ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hu l) he

omit [Fintype S] in
theorem exists_word_of_eval_ne_zero {i j : S} {g : H} (h : k.eval p i j g ≠ 0) :
    ∃ l : List H, k l i j ≠ 0 ∧ l.prod = g := by
  classical
  by_contra! hs
  apply h
  rw [eval_apply]
  by_cases he : Summable fun l => k l i j • wordVal p l
  · change Ell1.evalHom H R g _ = _
    rw [he.map_tsum _ (Ell1.continuous_evalHom g)]
    refine (tsum_congr fun l => ?_).trans tsum_zero
    change (k l i j • wordVal p l) g = 0
    by_cases hl : k l i j = 0
    · simp [hl]
    · rw [Ell1.smul_apply,wordVal_eq,Ell1.single_apply_of_ne (hs l hl).symm,smul_zero]
  · rw [tsum_eq_zero_of_not_summable he]
    rfl

end WordKer

namespace TransferData
variable {L : WordLen H} {a M ε : ℝ} {N K : ℕ} (T : TransferData L a M N K ε)
  {A : H → ℝ≥0∞}

theorem finite (s : I) (hA : ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) :
    ∀ i, (T.κ s).rowSum A i ≠ ⊤ :=
  fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (T.bound s i A hA)

theorem continuous_eval (h1 : ‖(1 : R)‖ ≤ 1) {p : X → H → R} {s : X → I}
    (hs : Continuous s) (hp : ∀ g, Continuous fun x => p x g)
    (hA : ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hd : ∀ x g, ‖p x g‖ₑ ≤ A g) :
    Continuous fun x => (T.κ (s x)).eval (p x) := by
  refine continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun x => ?_
  let u (y : X) := (T.κ (s y)).eval (p y) i j
  let v (y : X) := (T.κ (s x)).eval (p y) i j
  have hv : Continuous v := WordKer.continuous_eval_const h1 (T.finite _ hA) hp hd _ _
  have ht : Tendsto (fun y => u y - v y) (𝓝 x) (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_const_nhds.squeeze ((T.cont (s x) i A hA).comp hs.continuousAt)
      (fun _ => zero_le) ?_
    intro y
    have he := WordKer.entry_eval_le h1 (T.κ (s y) - T.κ (s x)) (hd y) i j
    rw [WordKer.eval_sub (WordKer.row_finite (T.finite _ hA) (hd y))
      (WordKer.row_finite (T.finite _ hA) (hd y))] at he
    exact he
  have hu : Tendsto u (𝓝 x) (𝓝 (v x)) := by
    simpa using ht.add (hv.tendsto x)
  exact hu

end TransferData
end Bost

namespace Bost.TransferData

variable {H : Type*} [Group H] {L : WordLen H} {a M ε : ℝ} {N K : ℕ}
  (T : TransferData L a M N K ε)
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

open Classical in
theorem eval_start (p : Ell1 H R) (i j : T.S) :
    (T.κ 0).eval p i j = if i = j then
      if i = T.pt then p else if T.ref i then 1 else 0 else 0 := by
  have hz (h : ∀ g, T.κ 0 [g] i j = 0) :
      (T.κ 0).eval p i j = (T.κ 0 [] i j) • (1 : Ell1 H R) := by
    rw [WordKer.eval_apply,tsum_eq_single []]
    · simp
    · rintro (_|⟨g,_|⟨k,l⟩⟩) hl
      · exact absurd rfl hl
      · simp [h]
      · simp [T.start_long]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = T.pt
    · subst i
      simp only [ite_true]
      let D : Matrix T.S T.S ℝ := fun _ _ => 1
      have he : (T.κ 0).eval p T.pt T.pt = (WordKer.letter H D).eval p T.pt T.pt := by
        apply tsum_congr
        rintro (_|⟨g,_|⟨k,l⟩⟩)
        · simp [T.start_nil,T.pt_not_ref]
        · simp [T.start_single,D,WordKer.letter]
        · simp [T.start_long]
      rw [he,WordKer.eval_letter]
      exact one_smul _ _
    · rw [hz (by intro g; simp [T.start_single,hi]),T.start_nil]
      by_cases h : T.ref i <;> simp [hi,h]
  · rw [hz (by
      intro g
      have hn : ¬(i = T.pt ∧ j = T.pt) := fun h => hij (h.1.trans h.2.symm)
      simp [T.start_single,hn]),T.start_nil]
    simp [hij]

end Bost.TransferData
