module

public import Bost.Index.RegularTransforms

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

section
variable {ι : Type*} {F : ι → Form X D} (J : Finset ι)

omit [Countable X] in
theorem FormSmooth.finsetSum (hF : ∀ i ∈ J, S.FormSmooth (F i)) :
    S.FormSmooth (∑ i ∈ J, F i) := by
  intro κ L s hs I
  simp only [Finset.sum_apply,Gr.sum_apply]
  exact Rows.SmoothFamily.sum J fun i hi => hF i hi L s hs I

omit [CompleteSpace D] [Countable X] in
theorem InputForm.finsetSum (hF : ∀ i ∈ J, InputForm 2 (F i)) :
    InputForm 2 (∑ i ∈ J, F i) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro b hb
    convert GCD.sum (s := J) (f := fun i => F i b) (fun i hi => (hF i hi).smooth b hb) using 1
    funext v
    simp only [Finset.sum_apply]
  · intro b b' h
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (hF i hi).lab b b' h
  · intro b v w h
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (hF i hi).past b v w h
  · intro b v I h
    simp only [Finset.sum_apply,Gr.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (hF i hi).deg b v I h
  · intro p hp c b v hb hv
    simp only [Finset.sum_apply,pull,map_sum]
    exact Finset.sum_congr rfl fun i hi => (hF i hi).compat p hp c b v hb hv
  · intro I
    choose M hM using fun i : J => (hF i.val i.property).bdd I
    refine ⟨∑ i : J, M i,fun b v hb hv => ?_⟩
    simp only [Finset.sum_apply,Gr.sum_apply]
    rw [← Finset.sum_coe_sort]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hM i b v hb hv)
  · intro I
    choose M hM using fun i : J => (hF i.val i.property).bdd_pd I
    refine ⟨∑ i : J, M i,fun b v j hb hv => ?_⟩
    simp only [Finset.sum_apply,Gr.sum_apply]
    rw [pd_sum (fun i hi => (hF i hi).smooth b hb I |>.of_le (by norm_num))]
    rw [← Finset.sum_coe_sort]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hM i b v j hb hv)

omit [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem BoundedDegree.finsetSum {d : ℕ} (hF : ∀ i ∈ J, BoundedDegree d (F i)) :
    BoundedDegree d (∑ i ∈ J, F i) := by
  intro b v hb
  simp only [Finset.sum_apply]
  exact MaxDegree.sum fun i hi => hF i hi b v hb

omit [Countable X] in
theorem UniformJets.finsetSum {q : ℕ} (u : ι → ℝ) (hF : ∀ i ∈ J, S.FormSmooth (F i))
    (hf : ∀ i ∈ J, UniformJets q (u i) (F i)) :
    UniformJets q (∑ i ∈ J, u i) (∑ i ∈ J, F i) := by
  intro b v hb hv I L hL
  simp only [Finset.sum_apply,Gr.sum_apply]
  rw [clockJet_sum_vector J L _ (fun i hi => FormSmooth.gcd S (hF i hi) hb I)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hf i hi b v hb hv I L hL)

end

def oddGroup (m : ℕ) : Finset (ℕ × ℕ) :=
  insert (0,m) ((Finset.HasAntidiagonal.antidiagonal m).image fun p => (p.1+1,p.2))

theorem mem_oddGroup {m : ℕ} (p : ℕ × ℕ) : p ∈ oddGroup m ↔ p.1-1+p.2 = m := by
  rcases p with ⟨i,j⟩
  cases i with
  | zero => simp [oddGroup,Finset.mem_image,Prod.mk.injEq]
  | succ i =>
    simp only [oddGroup,Finset.mem_insert,Prod.mk.injEq,Nat.succ_ne_zero,false_and,false_or,Finset.mem_image,
      Finset.HasAntidiagonal.mem_antidiagonal,Nat.add_sub_cancel]
    constructor
    · rintro ⟨⟨a,b⟩,h,h₁,h₂⟩
      have ha : a=i := by omega
      change b = j at h₂
      subst a; subst b
      exact h
    · intro h
      exact ⟨(i,j),h,rfl,rfl⟩

def oddGroupProdEquiv (ι : Type*) : (Σ p : ℕ × ι, ↑(oddGroup p.1)) ≃ ℕ × (ℕ × ι) where
  toFun p := (p.2.val.1,(p.2.val.2,p.1.2))
  invFun p := ⟨(p.1-1+p.2.1,p.2.2),⟨(p.1,p.2.1),(mem_oddGroup _).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨⟨m,i⟩,⟨p,hp⟩⟩
    exact Sigma.subtype_ext (Prod.ext ((mem_oddGroup p).mp hp) rfl) rfl
  right_inv p := rfl

namespace RegularFamily
variable {S} {ι : Type*} [Countable ι]

def groupOdd (F : S.RegularFamily (ℕ × (ℕ × ι))) : S.RegularFamily (ℕ × ι) where
  term p := ∑ j ∈ oddGroup p.1, F.term (j.1,(j.2,p.2))
  smooth p := FormSmooth.finsetSum S _ (fun j _ => F.smooth (j.1,(j.2,p.2)))
  input p := InputForm.finsetSum _ (fun j _ => F.input (j.1,(j.2,p.2)))
  degree := F.degree
  degreeBound p := BoundedDegree.finsetSum _ (fun j _ => F.degreeBound (j.1,(j.2,p.2)))
  summableJets q := by
    obtain ⟨u,hu,hu₀,huB⟩ := F.summableJets q
    let U (p : ℕ × ι) := ∑ j ∈ oddGroup p.1, u (j.1,(j.2,p.2))
    have hh := (oddGroupProdEquiv ι).summable_iff.mpr hu
    have hg := hh.sigma
    have he : (fun p : ℕ × ι => ∑' j : oddGroup p.1, u (oddGroupProdEquiv ι ⟨p,j⟩)) = U := by
      funext p
      simp only [tsum_fintype,oddGroupProdEquiv,Equiv.coe_fn_mk,U]
      exact Finset.sum_coe_sort (oddGroup p.1) (fun j => u (j.1,(j.2,p.2)))
    change Summable (fun p : ℕ × ι => ∑' j : oddGroup p.1, u (oddGroupProdEquiv ι ⟨p,j⟩)) at hg
    rw [he] at hg
    exact ⟨U,hg,fun p => Finset.sum_nonneg fun j _ => hu₀ (j.1,(j.2,p.2)),
      fun p => UniformJets.finsetSum S _ _ (fun j _ => F.smooth (j.1,(j.2,p.2))) (fun j _ => huB (j.1,(j.2,p.2)))⟩

omit [Countable X] [Countable ι] in
theorem groupOdd_eval (F : S.RegularFamily (ℕ × (ℕ × ι))) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ}
    (hv : MonoTo 0 v) (I : Finset ℤ) : F.groupOdd.eval b v I = F.eval b v I := by
  have H := (oddGroupProdEquiv ι).hasSum_iff.mpr (F.eval_hasSum hb hv I)
  have HH := H.sigma (fun p => hasSum_fintype (fun j : oddGroup p.1 => F.term (oddGroupProdEquiv ι ⟨p,j⟩) b v I))
  have he : (fun p : ℕ × ι => ∑ j : oddGroup p.1, F.term (oddGroupProdEquiv ι ⟨p,j⟩) b v I) =
      fun p => F.groupOdd.term p b v I := by
    funext p
    simp only [groupOdd,Finset.sum_apply,Gr.sum_apply,oddGroupProdEquiv,Equiv.coe_fn_mk]
    rw [Finset.sum_coe_sort (oddGroup p.1) (fun j => F.term (j.1,(j.2,p.2)) b v I)]
  change HasSum (fun p : ℕ × ι => ∑ j : oddGroup p.1, F.term (oddGroupProdEquiv ι ⟨p,j⟩) b v I) (F.eval b v I) at HH
  rw [he] at HH
  exact (F.groupOdd.eval_hasSum hb hv I).unique HH

end RegularFamily

def groupedOddTerm (m : ℕ) (f : Form X D) : Form X D :=
  ∑ j ∈ oddGroup m, S.Qterm j.1 (S.evenTerm j.2 f)

omit [Countable X] in
theorem groupedOddTerm_expand (m : ℕ) (f : Form X D) :
    S.groupedOddTerm m f = S.Dterm (S.evenTerm m f) +
      ∑ i ∈ Finset.range (m+1), S.Wterm i (S.evenTerm (m-i) f) := by
  unfold groupedOddTerm oddGroup
  rw [Finset.sum_insert (by simp [Finset.mem_image,Prod.mk.injEq]),Finset.sum_image]
  · have he : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, S.Qterm (p.1+1) (S.evenTerm p.2 f)) =
        ∑ i ∈ Finset.range (m+1), S.Wterm i (S.evenTerm (m-i) f) := by
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => S.Wterm i (S.evenTerm j f)) m
    rw [he]
    rfl
  · intro x _ y _ h
    change (x.1+1,x.2) = (y.1+1,y.2) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.add_right_cancel h₁) h₂

end Bost.Index.Setting
