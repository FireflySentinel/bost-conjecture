module

public import Bost.Index.SummableForms

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff Topology

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

namespace RegularFamily
variable {S} {ι κ : Type*}

def reindex (F : S.RegularFamily ι) (e : κ ≃ ι) : S.RegularFamily κ where
  term k := F.term (e k)
  smooth k := F.smooth (e k)
  input k := F.input (e k)
  degree := F.degree
  degreeBound k := F.degreeBound (e k)
  summableJets q := by
    obtain ⟨u,hu,hu₀,huB⟩ := F.summableJets q
    exact ⟨u ∘ e,e.summable_iff.mpr hu,fun k => hu₀ (e k),fun k => huB (e k)⟩

omit [Countable X] in
theorem reindex_eval (F : S.RegularFamily ι) (e : κ ≃ ι) : (F.reindex e).eval = F.eval := by
  funext b v
  ext I
  exact e.tsum_eq (fun i => F.term i b v I)

def neg (F : S.RegularFamily ι) : S.RegularFamily ι where
  term i := -F.term i
  smooth i := by
    intro κ L s hs I
    have H := F.smooth i L s hs I
    simpa only [Pi.neg_apply,Gr.neg_apply,neg_one_zsmul] using H.zsmul (-1)
  input i := by
    have h := F.input i
    refine ⟨fun b hb => (h.smooth b hb).neg,?_,?_,?_,?_,?_,?_⟩
    · intro b b' hl; simp only [Pi.neg_apply,h.lab _ _ hl]
    · intro b v w hp; simp only [Pi.neg_apply,h.past _ _ _ hp]
    · intro b v I hI; simp only [Pi.neg_apply,Gr.neg_apply,h.deg _ _ _ hI,neg_zero]
    · intro p hp c b v hb hv
      simp only [Pi.neg_apply,pull,map_neg]
      exact congrArg Neg.neg (h.compat _ hp c b v hb hv)
    · intro I
      obtain ⟨M,hM⟩ := h.bdd I
      exact ⟨M,fun b v hb hv => by simpa only [Pi.neg_apply,Gr.neg_apply,norm_neg] using hM b v hb hv⟩
    · intro I
      obtain ⟨M,hM⟩ := h.bdd_pd I
      exact ⟨M,fun b v j hb hv => by simpa only [Pi.neg_apply,Gr.neg_apply,pd_neg,norm_neg] using hM b v j hb hv⟩
  degree := F.degree
  degreeBound i b v hb := (F.degreeBound i b v hb).neg
  summableJets q := by
    obtain ⟨u,hu,hu₀,hB⟩ := F.summableJets q
    refine ⟨u,hu,hu₀,fun i b v hb hv I L hL => ?_⟩
    change ‖clockJet L (fun w => -(F.term i b w I)) v‖ ≤ u i
    rw [← show (fun w => (-1:ℤ) • F.term i b w I) = (fun w => -(F.term i b w I)) from funext fun w => neg_one_zsmul _]
    rw [clockJet_zsmul_vector L _ (FormSmooth.gcd S (F.smooth i) hb I)]
    change ‖(-1:ℤ) • clockJet L (fun v => F.term i b v I) v‖ ≤ u i
    rw [neg_one_zsmul,norm_neg]
    exact hB i b v hb hv I L hL

omit [Countable X] in
theorem neg_eval (F : S.RegularFamily ι) : F.neg.eval = -F.eval := by
  funext b v
  ext I
  exact tsum_neg

def sum (F : S.RegularFamily ι) (H : S.RegularFamily κ) : S.RegularFamily (ι ⊕ κ) where
  term := Sum.elim F.term H.term
  smooth i := by cases i with | inl i => exact F.smooth i | inr i => exact H.smooth i
  input i := by cases i with | inl i => exact F.input i | inr i => exact H.input i
  degree := max F.degree H.degree
  degreeBound i := by
    cases i with
    | inl i => exact fun b v hb => (F.degreeBound i b v hb).mono (le_max_left _ _)
    | inr i => exact fun b v hb => (H.degreeBound i b v hb).mono (le_max_right _ _)
  summableJets q := by
    obtain ⟨u,hu,hu₀,huB⟩ := F.summableJets q
    obtain ⟨v,hv,hv₀,hvB⟩ := H.summableJets q
    refine ⟨Sum.elim u v,Summable.sum _ hu hv,?_,?_⟩
    · intro i; cases i with | inl i => exact hu₀ i | inr i => exact hv₀ i
    · intro i; cases i with | inl i => exact huB i | inr i => exact hvB i

omit [Countable X] in
theorem sum_eval [Countable ι] [Countable κ] (F : S.RegularFamily ι) (H : S.RegularFamily κ) :
    EvalEq (F.sum H).eval (F.eval+H.eval) := by
  intro b v I hb hv hI
  have hm := (collapse_monoTo (p := 0) le_rfl (m := 0) hv).1
  have HH := HasSum.sum (f := fun i : ι ⊕ κ => (F.sum H).term i b v I)
    (F.eval_hasSum hb hm I) (H.eval_hasSum hb hm I)
  exact HH.tsum_eq

omit [Countable X] in
theorem singleTerm (F : S.RegularFamily ι) (i : ι) :
    ∃ F' : S.RegularFamily PUnit, (∀ j, F'.term j = F.term i) ∧ F'.eval = F.term i := by
  have hJ (q : ℕ) : ∃ M, 0 ≤ M ∧ UniformJets q M (F.term i) := by
    obtain ⟨u,_,hU,hB⟩ := F.summableJets q
    exact ⟨u i,hU i,hB i⟩
  exact ⟨single (F.term i) (F.smooth i) (F.input i) F.degree (F.degreeBound i) hJ,
    fun _ => rfl,single_eval _ _ _ _ _ _⟩

end RegularFamily

structure RegularTransform (τ : Type) [Countable τ] where
  operator : Form X D → Form X D
  term : τ → Form X D → Form X D
  congr : ∀ {f g}, EvalEq f g → EvalEq (operator f) (operator g)
  mapFamily : ∀ {ι : Type} [Countable ι], S.RegularFamily ι → S.RegularFamily (τ × ι)
  map_term : ∀ {ι : Type} [Countable ι] (F : S.RegularFamily ι) (p : τ × ι),
    (mapFamily F).term p = term p.1 (F.term p.2)
  map_eval : ∀ {ι : Type} [Countable ι] (F : S.RegularFamily ι), EvalEq (mapFamily F).eval (operator F.eval)

namespace RegularTransform
variable {S} {τ σ : Type} [Countable τ] [Countable σ]

def id : S.RegularTransform PUnit where
  operator := fun f => f
  term := fun _ f => f
  congr := fun h => h
  mapFamily F := F.reindex (Equiv.punitProd _)
  map_term F p := rfl
  map_eval F := fun b v I hb hv hI => by rw [RegularFamily.reindex_eval]

def comp (A : S.RegularTransform τ) (B : S.RegularTransform σ) : S.RegularTransform (τ × σ) where
  operator f := A.operator (B.operator f)
  term p f := A.term p.1 (B.term p.2 f)
  congr h := A.congr (B.congr h)
  mapFamily F := (A.mapFamily (B.mapFamily F)).reindex (Equiv.prodAssoc _ _ _)
  map_term F p := by
    change (A.mapFamily (B.mapFamily F)).term (p.1.1,(p.1.2,p.2)) = _
    rw [A.map_term,B.map_term]
  map_eval F := by
    rw [RegularFamily.reindex_eval]
    exact (A.map_eval (B.mapFamily F)).trans (A.congr (B.map_eval F))

def neg (A : S.RegularTransform τ) : S.RegularTransform τ where
  operator f := -A.operator f
  term p f := -A.term p f
  congr h := fun b v I hb hv hI => congrArg Neg.neg (A.congr h b v I hb hv hI)
  mapFamily F := (A.mapFamily F).neg
  map_term F p := congrArg Neg.neg (A.map_term F p)
  map_eval F := by
    rw [RegularFamily.neg_eval]
    exact fun b v I hb hv hI => congrArg Neg.neg (A.map_eval F b v I hb hv hI)

def add (A : S.RegularTransform τ) (B : S.RegularTransform σ) : S.RegularTransform (τ ⊕ σ) where
  operator f := A.operator f+B.operator f
  term p f := Sum.elim (fun i => A.term i f) (fun j => B.term j f) p
  congr h := (A.congr h).add (B.congr h)
  mapFamily F := ((A.mapFamily F).sum (B.mapFamily F)).reindex (Equiv.sumProdDistrib _ _ _)
  map_term F p := by
    cases p with
    | mk p i =>
      cases p with
      | inl j => exact A.map_term F (j,i)
      | inr j => exact B.map_term F (j,i)
  map_eval F := by
    rw [RegularFamily.reindex_eval]
    exact (RegularFamily.sum_eval (A.mapFamily F) (B.mapFamily F)).trans
      ((A.map_eval F).add (B.map_eval F))

def sub (A : S.RegularTransform τ) (B : S.RegularTransform σ) : S.RegularTransform (τ ⊕ σ) :=
  A.add B.neg

omit [Countable X] in
theorem map_hasSum (A : S.RegularTransform τ) {ι : Type} [Countable ι] (F : S.RegularFamily ι)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenTo 0 v) (I : Finset ℤ)
    (hI : ∀ i ∈ I, i ≤ (0:ℤ)) :
    HasSum (fun i => A.operator (F.term i) b v I) (A.operator F.eval b v I) := by
  have hm := (collapse_monoTo (p := 0) le_rfl (m := 0) hv).1
  have h := (Equiv.prodComm ι τ).hasSum_iff.mpr ((A.mapFamily F).eval_hasSum hb hm I)
  rw [A.map_eval F b v I hb hv hI] at h
  refine h.prod_fiberwise fun i => ?_
  obtain ⟨F',hT,hE⟩ := F.singleTerm i
  have H := (Equiv.prodPUnit τ).symm.hasSum_iff.mpr ((A.mapFamily F').eval_hasSum hb hm I)
  rw [A.map_eval F' b v I hb hv hI,hE] at H
  have he : (fun j => (A.mapFamily F').term ((Equiv.prodPUnit τ).symm j) b v I) =
      fun j => (A.mapFamily F).term (j,i) b v I := by
    funext j
    rw [A.map_term,A.map_term,hT]
    rfl
  change HasSum (fun j => (A.mapFamily F').term ((Equiv.prodPUnit τ).symm j) b v I) _ at H
  rw [he] at H
  exact H

omit [Countable X] in
theorem lift_eq (A : S.RegularTransform τ) (B : S.RegularTransform σ)
    (h : ∀ f, S.FormSmooth f → InputForm 2 f → (∃ d, BoundedDegree d f) →
      (∀ q, ∃ M, 0 ≤ M ∧ UniformJets q M f) → EvalEq (A.operator f) (B.operator f))
    {ι : Type} [Countable ι] (F : S.RegularFamily ι) :
    EvalEq (A.operator F.eval) (B.operator F.eval) := by
  intro b v I hb hv hI
  have hA := A.map_hasSum F hb hv I hI
  have hB := B.map_hasSum F hb hv I hI
  have he : (fun i => A.operator (F.term i) b v I) = fun i => B.operator (F.term i) b v I := funext fun i => by
    refine h (F.term i) (F.smooth i) (F.input i) ⟨F.degree,F.degreeBound i⟩ ?_ b v I hb hv hI
    intro q
    obtain ⟨u,_,hu₀,hU⟩ := F.summableJets q
    exact ⟨u i,hu₀ i,hU i⟩
  rw [he] at hA
  exact hA.unique hB

end RegularTransform

variable (hS : Good S) (hCp : S.C.FinitePatterns)
  (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
  {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))

def Qtransform : S.RegularTransform ℕ where
  operator := S.Q
  term := S.Qterm
  congr := EvalEq.Q S
  mapFamily := RegularFamily.qFamily hS hCp hC hK hP
  map_term _ _ := rfl
  map_eval := RegularFamily.qFamily_eval hS hCp hC hK hP

def Rtransform : S.RegularTransform ℕ where
  operator := S.R
  term := S.evenTerm
  congr := EvalEq.R S
  mapFamily := RegularFamily.rFamily hS hCp hC hK hP
  map_term _ _ := rfl
  map_eval := RegularFamily.rFamily_eval hS hCp hC hK hP

def Ptransform : S.RegularTransform PUnit where
  operator := S.P
  term := fun _ => S.Pterm
  congr := EvalEq.P S
  mapFamily F := (F.pFamily hS hCp).reindex (Equiv.punitProd _)
  map_term F p := rfl
  map_eval F := by
    rw [RegularFamily.reindex_eval]
    exact F.pFamily_eval hS hCp

end Bost.Index.Setting
