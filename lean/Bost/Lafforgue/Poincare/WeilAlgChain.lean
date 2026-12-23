module

public import Bost.Lafforgue.Poincare.WeilAlg

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem wac_neg_smul (c : ℝ) (a : TForm V) : (-c) • a = -(c • a) := neg_smul c a

omit [MeasurableSpace V] [BorelSpace V] in
theorem wac_zero_smul (a : TForm V) : (0 : ℝ) • a = 0 := zero_smul ℝ a

omit [MeasurableSpace V] [BorelSpace V] in
theorem wac_smulFun_neg (f : V → ℝ) (a : TForm V) : TForm.smulFun f (-a) = -TForm.smulFun f a := by
  funext k A
  show f A • (-(a k A)) = -(f A • a k A)
  exact smul_neg (f A) (a k A)

omit [MeasurableSpace V] [BorelSpace V] in
theorem wac_smooth_smul (c : ℝ) {ω : TForm V} (hω : ω.Smooth) : (c • ω).Smooth :=
  fun k => (hω k).const_smul c

omit [MeasurableSpace V] [BorelSpace V] in
theorem wac_smooth_sum {ι : Type} (s : Finset ι) {ω : ι → TForm V} (hω : ∀ i, (ω i).Smooth) :
    (∑ i ∈ s, ω i).Smooth := by
  intro k
  have h : (∑ i ∈ s, ω i) k = fun A => ∑ i ∈ s, ω i k A := by
    funext A
    simp only [Finset.sum_apply]
  rw [h]
  exact ContDiff.sum fun i _ => hω i k

omit [MeasurableSpace V] [BorelSpace V] in
theorem wac_constForm_neg (c : ℂ) : (constForm (-c) : TForm V) = -constForm c := by
  funext k A
  cases k with
  | zero =>
    ext v
    simp [constForm]
  | succ k => simp [constForm]

theorem wac_avgHom_sum (x : V) {ι : Type} (s : Finset ι) {ω : ι → TForm V}
    (hω : ∀ i, (ω i).Smooth) : C.avgHom x (∑ i ∈ s, ω i) = ∑ i ∈ s, C.avgHom x (ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := C.avgHom_smul x 0 0
    rwa [wac_zero_smul, wac_zero_smul] at h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      C.avgHom_add x (hω a) (wac_smooth_sum s hω), ih]

theorem termE_eq (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) :
    C.termE j xs ω = TForm.smulFun (C.tauW (xs 0))
      (C.wedges j xs (constForm (C.epsAt (xs (Fin.last j)) (C.chain' j (Fin.init xs) ω)))) := by
  cases j with
  | zero => rfl
  | succ j => simp only [termE, C.chain_eq]

theorem wac_chain'_removeNth_castSucc (m : ℕ) (xs : Fin (m + 2) → V) (i : Fin (m + 1))
    (ω : TForm V) : C.chain' (m + 1) ((Fin.castSucc i).removeNth xs) ω =
      C.avgHom (xs (Fin.last (m + 1))) (C.chain' m (i.removeNth (Fin.init xs)) ω) := by
  have h1 : (Fin.castSucc i).removeNth xs (Fin.last m) = xs (Fin.last (m + 1)) := by
    simp only [Fin.removeNth]
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
  have h2 : Fin.init ((Fin.castSucc i).removeNth xs) = i.removeNth (Fin.init xs) := by
    funext j
    simp only [Fin.init, Fin.removeNth, Fin.castSucc_succAbove_castSucc]
  show C.avgHom (((Fin.castSucc i).removeNth xs) (Fin.last m))
    (C.chain' m (Fin.init ((Fin.castSucc i).removeNth xs)) ω) = _
  rw [h1, h2]

theorem d_chain' (m : ℕ) (xs : Fin (m + 1) → V) {ω : TForm V} (hω : ω.Smooth) :
    (C.chain' (m + 1) xs ω).d =
      ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (m + (i : ℕ))) • C.chain' m (i.removeNth xs) ω -
        constForm (C.epsAt (xs (Fin.last m)) (C.chain' m (Fin.init xs) ω)) +
        ((-1 : ℝ) ^ (m + 1)) • C.chain' (m + 1) xs ω.d := by
  induction m with
  | zero =>
    have h := C.avgHom_homotopy (xs (Fin.last 0)) ω hω
    show (C.avgHom (xs (Fin.last 0)) ω).d = _
    rw [eq_sub_of_add_eq h, Fin.sum_univ_one]
    show _ = ((-1 : ℝ) ^ (0 + ((0 : Fin 1) : ℕ))) • ω - constForm (C.epsAt (xs (Fin.last 0)) ω) +
      ((-1 : ℝ) ^ (0 + 1)) • C.avgHom (xs (Fin.last 0)) ω.d
    have e1 : ((-1 : ℝ) ^ (0 + ((0 : Fin 1) : ℕ))) = 1 := by simp
    have e2 : ((-1 : ℝ) ^ (0 + 1)) = -1 := by norm_num
    rw [e1, e2, one_smul, wac_neg_smul, one_smul]
    abel
  | succ m ih =>
    have hη : (C.chain' (m + 1) (Fin.init xs) ω).Smooth := C.smooth_chain' _ _ hω
    have hS : (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (m + (i : ℕ))) •
        C.chain' m (i.removeNth (Fin.init xs)) ω).Smooth :=
      wac_smooth_sum _ fun i => wac_smooth_smul _ (C.smooth_chain' _ _ hω)
    have hB : (((-1 : ℝ) ^ (m + 1)) • C.chain' (m + 1) (Fin.init xs) ω.d).Smooth :=
      wac_smooth_smul _ (C.smooth_chain' _ _ hω.d)
    have hsplit : ∀ (S B : TForm V) (c : ℂ), S - constForm c + B = (S + B) + constForm (-c) := by
      intro S B c
      rw [wac_constForm_neg]
      abel
    have havg : C.avgHom (xs (Fin.last (m + 1))) (C.chain' (m + 1) (Fin.init xs) ω).d =
        ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (m + (i : ℕ))) •
          C.chain' (m + 1) ((Fin.castSucc i).removeNth xs) ω +
        ((-1 : ℝ) ^ (m + 1)) • C.chain' (m + 1 + 1) xs ω.d := by
      rw [ih (Fin.init xs), hsplit, C.avgHom_add_constForm, C.avgHom_add _ hS hB,
        C.wac_avgHom_sum _ _ fun i => wac_smooth_smul _ (C.smooth_chain' _ _ hω),
        C.avgHom_smul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [C.avgHom_smul, C.wac_chain'_removeNth_castSucc]
    show (C.avgHom (xs (Fin.last (m + 1))) (C.chain' (m + 1) (Fin.init xs) ω)).d = _
    rw [eq_sub_of_add_eq (C.avgHom_homotopy _ _ hη), havg, Fin.sum_univ_castSucc (n := m + 1),
      Fin.removeNth_last]
    have s1 : ∀ i : Fin (m + 1), ((-1 : ℝ) ^ (m + 1 + ((Fin.castSucc i : Fin (m + 2)) : ℕ))) =
        -((-1 : ℝ) ^ (m + (i : ℕ))) := by
      intro i
      rw [Fin.val_castSucc]
      ring
    have s2 : ((-1 : ℝ) ^ (m + 1 + ((Fin.last (m + 1) : Fin (m + 2)) : ℕ))) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]
      norm_num
    have s3 : ((-1 : ℝ) ^ (m + 1 + 1)) = -((-1 : ℝ) ^ (m + 1)) := by ring
    simp only [s1, s2, s3, wac_neg_smul, one_smul, Finset.sum_neg_distrib]
    show _ = _ - constForm (C.epsAt (xs (Fin.last (m + 1)))
      (C.chain' (m + 1) (Fin.init xs) ω)) + _
    abel

theorem d_termK_add (j : ℕ) (xs : Fin (j + 1) → V) {ω : TForm V} (hω : ω.Smooth) :
    (C.termK j xs ω).d + C.termK j xs ω.d =
      TForm.wedge (C.dtau (xs 0)) (C.wedges j xs (C.chain j xs ω)) +
        ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) •
          TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain' j (i.removeNth xs) ω)) -
        ((-1 : ℝ) ^ j) • C.termE j xs ω := by
  have hT : ∀ x : V, ContDiff ℝ (⊤ : ℕ∞) (C.tauW x) := fun x => by
    have h := C.contDiff_tauW'.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ (⊤ : ℕ∞) fun y : V => (x, y))
    exact h
  have hτ := hT (xs 0)
  have hfs : ∀ i : Fin j, ContDiff ℝ (⊤ : ℕ∞) (C.tauW (xs i.succ)) := fun i => hT _
  have hα : ∀ i : Fin j, ContDiff ℝ (⊤ : ℕ∞) (fun y => C.dtau (xs i.succ) y) := fun i =>
    (hfs i).fderiv_right top_add_one_le_wa
  have hψ : (C.chain' (j + 1) xs ω).Smooth := C.smooth_chain' _ _ hω
  have hWψ : (TForm.wedgeList j (fun i => C.dtau (xs i.succ)) (C.chain' (j + 1) xs ω)).Smooth :=
    TForm.smooth_wedgeList_wa j hα hψ
  have hdS : (TForm.smulFun (C.tauW (xs 0))
      (TForm.wedgeList j (fun i => C.dtau (xs i.succ)) (C.chain' (j + 1) xs ω))).d =
      TForm.wedge (C.dtau (xs 0))
        (TForm.wedgeList j (fun i => C.dtau (xs i.succ)) (C.chain' (j + 1) xs ω)) +
      TForm.smulFun (C.tauW (xs 0))
        (TForm.wedgeList j (fun i => C.dtau (xs i.succ)) (C.chain' (j + 1) xs ω)).d :=
    TForm.d_smulFun hτ hWψ
  have hdW : (TForm.wedgeList j (fun i => C.dtau (xs i.succ)) (C.chain' (j + 1) xs ω)).d =
      ((-1 : ℝ) ^ j) • TForm.wedgeList j (fun i => C.dtau (xs i.succ)) (C.chain' (j + 1) xs ω).d :=
    TForm.d_wedgeList j hfs hψ
  have e1 : ∀ i : ℕ, (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + i) = (-1) ^ i := by
    intro i
    rw [← pow_add, ← add_assoc, ← two_mul, pow_add, pow_mul]
    norm_num
  rw [C.termE_eq]
  simp only [termK, C.wedges_eq, C.chain_eq]
  rw [hdS, hdW, C.d_chain' j xs hω]
  simp only [TForm.wedgeList_add, TForm.wedgeList_sub, TForm.wedgeList_smul,
    TForm.wedgeList_sum, TForm.smulFun_add, TForm.smulFun_sub, TForm.smulFun_smul,
    TForm.smulFun_sum, smul_add, smul_sub, Finset.smul_sum, smul_smul, e1, pow_one, wac_neg_smul,
    one_smul, wac_smulFun_neg]
  abel

end Chart

end Bost.Lafforgue
