import Bost.An.Finite.ScalarRow

/-! # A distinguished column and the initial corner -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
namespace Bost.An.Rows
variable {S : Type} [Fintype S] [DecidableEq S] {A : Type*} [NormedRing A]

def col (b : S) (f : S → Prop) (a : A) : Matrix S S A :=
  Matrix.of fun i j => if f i then spread b a i j else 0

omit [Fintype S] in
theorem col_apply (b : S) (f : S → Prop) (a : A) (i j : S) :
    col b f a i j = if f i then if j=b then a else 0 else 0 := rfl

theorem col_norm (b : S) (f : S → Prop) (a : A) : ‖col b f a‖ ≤ ‖a‖ := by
  refine Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_
  by_cases h : f i <;> simp [col_apply,h,apply_ite norm]

theorem col_mul_apply (b : S) (f : S → Prop) (a : A) (M : Matrix S S A) (i j : S) :
    (col b f a * M) i j = if f i then a * M b j else 0 := by
  by_cases h : f i <;> simp [Matrix.mul_apply,col_apply,h,ite_mul]

theorem col_mul (b : S) (f : S → Prop) {g : S → Prop} (hg : g b) (a c : A) :
    col b f a * col b g c = col b f (a*c) := by
  apply Matrix.ext; intro i j
  rw [col_mul_apply,col_apply,col_apply,ite_eq_left hg,mul_ite,mul_zero]

omit [Fintype S] in
theorem copy_col (b : S) (f : S → Prop) (a : A) (i : S) :
    copyRow i (col b f a) = if f i then spread b a else 0 := by
  apply Matrix.ext; intro j k
  by_cases h : f i <;> simp [h,col_apply]

namespace Scale
variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) [NormedAlgebra ℝ A] [CompleteSpace A]
    {p : Ell1 H A}

def embed (A : Type*) [NormedRing A] : d.Mat A := col d.baseIndex d.blank 1

def corner (a : A) := col d.baseIndex (fun i => i = d.baseIndex) a

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem embed_norm (h1 : ‖(1:A)‖ ≤ 1) : ‖d.embed A‖ ≤ 1 := (col_norm _ _ _).trans h1

theorem embed_r (p : H → A) : d.embed (Ell1 H A) * d.mat p .r 0 = d.mat p .r 0 := by
  apply Matrix.ext; intro i j
  rw [embed,col_mul_apply,one_mul]
  exact (d.mat_r p i j).symm

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem corner_embed (v : A) : d.corner v * d.embed A = d.corner v := by
  rw [corner,embed,col_mul _ _ d.blank_base,mul_one]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem embed_corner (v : A) : d.embed A * d.corner v = col d.baseIndex d.blank v := by
  rw [corner,embed,col_mul (g:=fun i => i = d.baseIndex) _ _ rfl,one_mul]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem corner_mul (u v : A) : d.corner u * d.corner v = d.corner (u*v) :=
  col_mul (g:=fun i => i = d.baseIndex) _ _ rfl u v

omit [NormedAlgebra ℝ A] in
theorem input_bound (hp : Moment L a M (fun i => ‖p i‖ₑ)) : ‖p‖ ≤ d.X := by
  apply (ENNReal.ofReal_le_ofReal_iff d.xpos.le).mp
  rw [Ell1.norm_eq_tsum,ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) p.summable_norm]
  refine le_trans ?_ (hp.trans (ENNReal.ofReal_le_ofReal d.m_le))
  refine ENNReal.tsum_le_tsum fun g => ?_
  rw [ofReal_norm]
  exact le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr ((L.isWeight d.ha.le).one_le g))

omit [NormedAlgebra ℝ A] in
theorem corner_bound (hp : Moment L a M (fun i => ‖p i‖ₑ)) :
    d.scale.Size 1 (d.corner p) :=
  Proj.Scale.Size.first ((col_norm _ _ _).trans (d.input_bound hp))

theorem lift_embed (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {x : Chart H} (hx : x ∈ d.keptCharts) {t : Fin x.m → ℝ} (ht : t ∈ simplex x.m) :
    ev x t (d.lift (d.embed A)) = ev x t (scalarInput (spread d.baseIndex (1:A))) := by
  rw [d.ev_lift _ ht,d.interp_in _ hx,scalarInput_apply _ ht,embed]
  simp_rw [copy_col]
  by_cases h : x.J = ∅
  · have hh (i : ↥(d.mesh x).nodes) : d.blank (d.node hx i) := h
    simp only [hh, ite_true, ite_eq_left h]
    rw [← Finset.sum_smul,(d.mesh x).sum t ht,one_smul]
  · have hh (i : ↥(d.mesh x).nodes) : ¬ d.blank (d.node hx i) := h
    simp [h,hh]

end Scale
end Bost.An.Rows
