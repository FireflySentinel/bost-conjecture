module

public import Bost.An.Rows.AdmitR
public import Bost.An.Ops.Apply

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Bost.An.Rows
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}

theorem Z_congr (L : WordLen H) (n ρ ζ : ℝ) {v w : ℤ → ℝ} {b b' : ℤ → H} {I : Finset ℤ}
    (hv : ∀ i ∈ I, v i = w i) (hb : ∀ i ∈ I, b i = b' i ∧ b (i+1) = b' (i+1)) :
    Z L n ρ ζ v b I = Z L n ρ ζ w b' I := by
  rw [Z,Z,Wt,Wt]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hn : nbr n ρ v I i = nbr n ρ w I i := by
    unfold nbr
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hv i hi,hv j hj]
  rw [hn,ell,ell,(hb i hi).1,(hb i hi).2]

namespace Scale
variable (d : Scale L a M N ε) (τ : unitInterval) {p : H → A} {F : Sections H A}
    (x : Chart H) {t : Fin x.m → ℝ} (ht : Interior t)

theorem kernel_factor (k : H) (q : Fin m → H) (J : ↥(choices m)) (u : Fin m → ℝ) :
    d.kernel τ .r x t (Fin.cons k q) J.val u =
    (Z L d.n d.ρ d.ζ (x.v t) x.b x.mark)⁻¹ *
      (atomR (d.conn τ) (x.toRow t ht).x k q x.mark J.val (x.v t) u *
      (qLength L q J.val * qTime d.n d.ρ d.ζ J.val u)) := by
  let g : Fin (m+1) → H := Fin.cons k q
  have hb : x.path g = extendB (x.toRow t ht).x k q := rfl
  have hv (i : ℤ) (hi : i ≤ m) : x.clock t u i = extendT (x.v t) u i := by
    simp [Chart.clock,extendT,x.v_zero t,hi]
  have hs (i : ℤ) (hi : x.path g i ≠ x.path g (i+1)) :
      i ∈ (x.toRow t ht).x.cuts ∪ Finset.Icc 0 (m:ℤ) := extendB_jump (x:=(x.toRow t ht).x)
        (k:=k) (q:=q) hi
  have he : pureR (d.conn τ) m x.mark J.val (x.path g) (x.clock t u) =
      atomR (d.conn τ) (x.toRow t ht).x k q x.mark J.val (x.v t) u := by
    apply pureR_eq (x.tame_path g) hs (fun i hl hr =>
      Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hl,hr⟩))
    intro i hi
    apply hv
    rcases Finset.mem_union.mp hi with hi|hi
    · exact ((x.toRow t ht).x.old hi).trans (by omega)
    exact (Finset.mem_Icc.mp hi).2
  have hj : Z L d.n d.ρ d.ζ (x.clock t u) (x.path g) J.val =
      qLength L q J.val * qTime d.n d.ρ d.ζ J.val u := by
    rw [← Z_tail _ _ _ _ (x.toRow t ht).x k q J.property (x.v t) u]
    exact Z_congr _ _ _ _ (fun i hi => hv i (Finset.mem_Ioo.mp (mem_choices.mp J.property hi)).2.le)
      (fun _ _ => ⟨rfl,rfl⟩)
  have hi : Z L d.n d.ρ d.ζ (x.clock t u) (x.path g) x.mark =
      Z L d.n d.ρ d.ζ (x.v t) x.b x.mark :=
    Z_congr _ _ _ _ (fun i hi => x.clock_old _ _ (x.old i hi).le) (fun i hi => by
      have := x.old i hi
      simp [Chart.path,this.le,show i+1 ≤ 0 by omega])
  rw [← he,← hj,kernel,Chart.entry,coeff,weighted,Piece.form,pureR,Conn.z]
  dsimp only [g] at hi ⊢
  rw [hi]
  ring

include ht in
omit [CompleteSpace A] in
theorem summand_factor (hf : HeadInvariant F) (p : H → A) (k : H) (q : Fin m → H) :
    d.summand τ p .r x t F (Fin.cons k q) =
      (Z L d.n d.ρ d.ζ (x.v t) x.b x.mark)⁻¹ •
        (p k * ∑ J : ↥(choices m), d.integralR τ p F (x.toRow t ht).x k x.mark J (x.v t) q) := by
  rw [summand,Finset.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integralR,← integral_const_mul_of_integrable
    (d.integrableR τ p F (x.toRow t ht).x k x.mark J (x.v t) q),← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  rw [d.kernel_factor τ x ht,product_cons,hf _ (Fin.cons 1 q) (by simp),tailValue,mul_assoc]
  simp only [mul_smul,mul_smul_comm]

theorem act_state (hf : HeadInvariant F) (hp : Moment L a M (fun g => ‖p g‖ₑ)) (m : ℕ) :
    d.act τ p .r m x t F = (Z L d.n d.ρ d.ζ (x.v t) x.b x.mark)⁻¹ •
      (d.stateR τ p F m).read (x.toRow t ht) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => H)
  have hs := (d.term_summable τ hp (P:=.r) (.inl rfl) m x ht.1 F).of_norm
  change ∑' g : Fin (m+1) → H, d.summand τ p .r x t F g = _
  rw [← e.tsum_eq]
  refine (hs.comp_injective e.injective).tsum_prod.trans ?_
  change ∑' k, ∑' q : Fin m → H, d.summand τ p .r x t F (Fin.cons k q) =
    _ • d.stateR τ p F m (x.toRow t ht).x 1 (x.v t) x.mark
  simp only [stateR,Gr.mk_apply,ite_eq_left (show ∀ i ∈ x.mark, i ≤ 0 from fun i hi =>
    (x.old i hi).le),inv_one,one_mul]
  rw [← tsum_const_smul'']
  refine tsum_congr fun k => ?_
  simp_rw [d.summand_factor τ x ht hf p k]
  rw [tsum_const_smul'']
  congr 1
  have ha (J : ↥(choices m)) (_ : J ∈ Finset.univ) :=
    (d.integralR_sum τ F hp (x.toRow t ht).x k x.mark J (x.v t)).hasSum
  exact ((hasSum_sum ha).mul_left (p k)).tsum_eq

end Scale
end Bost.An.Rows
