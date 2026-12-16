import Bost.KLemmas

/-!
# Homotopies and changes of coordinates for labelled cycles
-/

noncomputable section
open scoped unitInterval

namespace Bost.Fam
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] {V : Type*} [TopologicalSpace V]
  {ι κ ρ η : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype η]

section Concatenate
variable {Y : Type*}

private def leftTime (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
private def rightTime (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)

private theorem leftTime_end {t : I} (h : (t : ℝ) = 1 / 2) : leftTime t = 1 :=
  Set.projIcc_of_right_le _ (by linarith : 1 ≤ 2 * (t : ℝ))
private theorem rightTime_start {t : I} (h : (t : ℝ) = 1 / 2) : rightTime t = 0 :=
  Set.projIcc_of_le_left _ (by linarith : 2 * (t : ℝ) - 1 ≤ 0)

private def join (f g : V × I → Y) (z : V × I) : Y :=
  if (z.2 : ℝ) ≤ 1 / 2 then f (z.1, leftTime z.2) else g (z.1, rightTime z.2)

omit [TopologicalSpace V] in
private theorem join_start (f g : V × I → Y) (v : V) : join f g (v, 0) = f (v, 0) := by
  have h : leftTime 0 = 0 := Set.projIcc_of_le_left _ (by norm_num : 2 * ((0 : I) : ℝ) ≤ 0)
  simp [join, h]

omit [TopologicalSpace V] in
private theorem join_end (f g : V × I → Y) (v : V) : join f g (v, 1) = g (v, 1) := by
  have h : rightTime 1 = 1 :=
    Set.projIcc_of_right_le _ (by norm_num : 1 ≤ 2 * ((1 : I) : ℝ) - 1)
  norm_num [join,h]

private theorem continuous_join [TopologicalSpace Y] {f g : V × I → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ v, f (v, 1) = g (v, 0)) :
    Continuous (join f g) := by
  have hL : Continuous leftTime := by unfold leftTime; fun_prop
  have hR : Continuous rightTime := by unfold rightTime; fun_prop
  refine (hf.comp (continuous_fst.prodMk (hL.comp continuous_snd))).if_le
    (hg.comp (continuous_fst.prodMk (hR.comp continuous_snd)))
    (continuous_subtype_val.comp continuous_snd) continuous_const ?_
  intro z hz
  simp only [Function.comp_apply, leftTime_end hz, rightTime_start hz, h]

/-- Concatenation preserves compact support of the difference of the two idempotents. -/
def concat (A B : Fam 𝕜 G X (V × I) ι) (e : A.at' 1 = B.at' 0) :
    Fam 𝕜 G X (V × I) ι where
  p := join A.p B.p
  q := join A.q B.q
  lab i := join (A.lab i) (B.lab i)
  cont_p := continuous_join A.cont_p B.cont_p (fun v => congrArg (fun a => a.p v) e)
  cont_q := continuous_join A.cont_q B.cont_q (fun v => congrArg (fun a => a.q v) e)
  cont_lab i := continuous_join (A.cont_lab i) (B.cont_lab i)
    (fun v => congrArg (fun a => a.lab i v) e)
  idem_p z := by unfold join; split; exact A.idem_p _; exact B.idem_p _
  idem_q z := by unfold join; split; exact A.idem_q _; exact B.idem_q _
  ctrl_p z := by
    unfold join; split_ifs
    · exact A.ctrl_p _
    · exact B.ctrl_p _
  ctrl_q z := by
    unfold join; split_ifs
    · exact A.ctrl_q _
    · exact B.ctrl_q _
  agree := by
    obtain ⟨K,hK,h⟩ := A.agree
    obtain ⟨K',hK',h'⟩ := B.agree
    refine ⟨(Prod.fst '' (K ∪ K')) ×ˢ Set.univ,
      ((hK.union hK').image continuous_fst).prod isCompact_univ, fun z hz => ?_⟩
    unfold join; split
    · exact h _ fun he => hz ⟨⟨_, Or.inl he,rfl⟩,trivial⟩
    · exact h' _ fun he => hz ⟨⟨_, Or.inr he,rfl⟩,trivial⟩

@[simp] theorem concat_start (A B : Fam 𝕜 G X (V × I) ι) (e : A.at' 1 = B.at' 0) :
    (A.concat B e).at' 0 = A.at' 0 :=
  Fam.ext (funext (join_start _ _)) (funext (join_start _ _))
    (funext fun _ => funext (join_start _ _))

@[simp] theorem concat_end (A B : Fam 𝕜 G X (V × I) ι) (e : A.at' 1 = B.at' 0) :
    (A.concat B e).at' 1 = B.at' 1 :=
  Fam.ext (funext (join_end _ _)) (funext (join_end _ _))
    (funext fun _ => funext (join_end _ _))

end Concatenate

/-- A homotopy up to renumbering at the right endpoint. -/
def Ht (c : Fam 𝕜 G X V ι) (d : Fam 𝕜 G X V κ) : Prop :=
  ∃ (e : ι ≃ κ) (A : Fam 𝕜 G X (V × I) ι), A.at' 0 = c ∧ A.at' 1 = d.reindex e

namespace Ht

variable {c : Fam 𝕜 G X V ι} {d : Fam 𝕜 G X V κ} {d' : Fam 𝕜 G X V ρ}

theorem of_eq (e : ι ≃ κ) (h : c = d.reindex e) : Ht c d :=
  ⟨e, c.comap Prod.fst isProperMap_fst_of_compactSpace, rfl, h⟩

theorem of_iso (e : ι ≃ κ) (hp : ∀ z i j, c.p z i j = d.p z (e i) (e j))
    (hq : ∀ z i j, c.q z i j = d.q z (e i) (e j))
    (hl : ∀ z i, c.lab i z = d.lab (e i) z) : Ht c d :=
  of_eq e (Fam.ext (funext fun z => Matrix.ext (hp z)) (funext fun z => Matrix.ext (hq z))
    (funext fun i => funext fun z => hl z i))

@[refl] theorem refl (c : Fam 𝕜 G X V ι) : Ht c c := of_eq (Equiv.refl _) rfl

theorem of_path (A : Fam 𝕜 G X (V × I) ι) : Ht (A.at' 0) (A.at' 1) :=
  ⟨Equiv.refl _, A, rfl, rfl⟩

@[symm] theorem symm (h : Ht c d) : Ht d c := by
  obtain ⟨e,A,hA,hB⟩ := h
  let B := (A.reindex e.symm).comap (Prod.map id unitInterval.symm)
    (isProperMap_id.prodMap unitInterval.symmHomeomorph.isProperMap)
  have hb (s : I) : B.at' s = (A.at' (unitInterval.symm s)).reindex e.symm := rfl
  refine ⟨e.symm,B,?_,?_⟩
  · rw [hb, unitInterval.symm_zero, hB]
    apply Fam.ext <;> simp [reindex, Matrix.submatrix_submatrix, Function.comp_def] <;> rfl
  · rw [hb, unitInterval.symm_one, hA]

@[trans] theorem trans (h : Ht c d) (k : Ht d d') : Ht c d' := by
  obtain ⟨e,A,hA,hB⟩ := h
  obtain ⟨e',B,hC,hD⟩ := k
  have eB : A.at' 1 = (B.reindex e).at' 0 := by rw [hB, ← hC]; rfl
  refine ⟨e.trans e', A.concat (B.reindex e) eB, (concat_start _ _ _).trans hA, ?_⟩
  rw [concat_end]
  exact congrArg (reindex e) hD

theorem add {a : Fam 𝕜 G X V ρ} {b : Fam 𝕜 G X V η}
    (h : Ht c d) (k : Ht a b) : Ht (c.add a) (d.add b) := by
  obtain ⟨e,A,hA,hB⟩ := h
  obtain ⟨e',B,hC,hD⟩ := k
  have ha (s : I) : (A.add B).at' s = (A.at' s).add (B.at' s) :=
    Fam.ext rfl rfl (funext fun i => by cases i <;> rfl)
  refine ⟨Equiv.sumCongr e e', A.add B, ?_, ?_⟩
  · rw [ha,hA,hC]
  · rw [ha,hB,hD]
    apply Fam.ext
    · funext z; apply Matrix.ext; rintro (i|i) (j|j) <;> rfl
    · funext z; apply Matrix.ext; rintro (i|i) (j|j) <;> rfl
    · funext i; cases i <;> rfl

theorem comm (c : Fam 𝕜 G X V ι) (d : Fam 𝕜 G X V κ) : Ht (c.add d) (d.add c) := by
  apply of_iso (Equiv.sumComm _ _)
  · rintro z (i|i) (j|j) <;> rfl
  · rintro z (i|i) (j|j) <;> rfl
  · rintro z (i|i) <;> rfl

theorem assoc (c : Fam 𝕜 G X V ι) (d : Fam 𝕜 G X V κ) (d' : Fam 𝕜 G X V ρ) :
    Ht ((c.add d).add d') (c.add (d.add d')) := by
  apply of_iso (Equiv.sumAssoc _ _ _)
  · rintro z ((i|i)|i) ((j|j)|j) <;> rfl
  · rintro z ((i|i)|i) ((j|j)|j) <;> rfl
  · rintro z ((i|i)|i) <;> rfl

theorem flip (c : Fam 𝕜 G X V ι) (d : Fam 𝕜 G X V κ) (a : Fam 𝕜 G X V ρ) :
    Ht ((c.add d).add a) ((c.add a).add d) :=
  (assoc _ _ _).trans (((refl _).add (comm _ _)).trans (assoc _ _ _).symm)

theorem add_zero (c : Fam 𝕜 G X V ι) : Ht (c.add (zero 𝕜 G X V)) c := by
  apply of_iso (Equiv.sumEmpty _ (Fin 0))
  · rintro z (i|i) (j|j) <;> first | rfl | exact Fin.elim0 i | exact Fin.elim0 j
  · rintro z (i|i) (j|j) <;> first | rfl | exact Fin.elim0 i | exact Fin.elim0 j
  · rintro z (i|i) <;> first | rfl | exact Fin.elim0 i

theorem toCyc [BottData 𝕜] (c : Fam 𝕜 G X V ι) {n : ℕ} (e : ι ≃ Fin n) : Ht c (c.toCyc e).fam :=
  of_iso e (fun z i j => (c.toCyc_p_apply e z i j).symm)
    (fun z i j => (c.toCyc_q_apply e z i j).symm) (fun z i => (c.toCyc_lab_apply e z i).symm)

theorem cyc_add [BottData 𝕜] (x y : Cyc 𝕜 G X V) : Ht (x.add y).fam (x.fam.add y.fam) := by
  apply Ht.symm
  apply of_iso finSumFinEquiv
  · exact fun z i j => (Cyc.add_p_apply x y z i j).symm
  · exact fun z i j => (Cyc.add_q_apply x y z i j).symm
  · intro z i
    refine Eq.trans ?_ (Cyc.add_lab_apply x y z i).symm
    cases i <;> rfl

theorem cls_eq [BottData 𝕜] (h : Ht c d) : c.cls = d.cls := by
  obtain ⟨e,A,hA,hB⟩ := h
  rw [← hA,cls_htpy,hB,cls_reindex]

end Ht
end Bost.Fam
