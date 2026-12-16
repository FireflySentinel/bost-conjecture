import Bost.An.Finite.Propagate
import Bost.Projection.Pair
import Bost.Projection.Compression

/-! # Passing the two operator identities to the compressed matrices -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

def scale : Proj.Scale := ⟨d.X,d.eight⟩

theorem long_r : Piece.Long .r := Or.inl rfl
theorem long_s : Piece.Long .s := Or.inr rfl

def OnRange : Prop :=
  ∀ (V : Type) [NormedRing V] [NormedAlgebra ℝ V] [CompleteSpace V]
    (τ : I) (q : H → V) (_ : ∀ i, HasSum (fun g => q g * q (g⁻¹*i)) (q i))
    (hq : Moment L a M (fun i => ‖q i‖ₑ)),
    let U := d.op (p:=q) τ hq long_r
    let V' := d.op (p:=q) τ hq long_s
    (U*V'-V'*U)*U^2 = 0 ∧ (V'^2-U^2+U^3)*U^2 = 0

def compression (h1 : ‖(1:A)‖ ≤ 1) : Proj.Compression d.scale (Sections H (d.Mat A)) (d.Mat A) where
  lift := d.lift
  samp := d.samp
  samp_sub := d.samp_sub
  samp_le := d.samp_norm
  seed := Proj.Scale.Size.unit ((d.lift_norm _).trans (norm_one_matrix d.Index h1))

variable [CompleteSpace A] {p : Ell1 H A}
    (hp : Moment L a M (fun i => ‖p i‖ₑ)) (h1 : ‖(1:A)‖ ≤ 1)

def wideOp (hp : Moment L a M (fun i => ‖p i‖ₑ)) (τ : I) (hP : P.Long) :=
  d.op (p:=wide d.baseIndex p) τ (wide_moment d.baseIndex hp) hP

theorem realizes (τ : I) (hP : P.Long) :
    (d.compression (ell_norm_one H h1)).Realizes (d.wideOp hp τ hP) (d.mat p P τ) :=
  ⟨Proj.Scale.Size.first (d.mat_norm hp hP τ h1),
    d.op_apply_bound (u:=wide d.baseIndex p) (wide_moment d.baseIndex hp) hP τ,
    d.mat_mul hp hP τ⟩

theorem inserts (τ : I) (hP : P.Long) (hQ : Q.Long) :
    (d.compression (ell_norm_one H h1)).Inserts (d.wideOp hp τ hP) (d.wideOp hp τ hQ) :=
  d.insertion (q:=wide d.baseIndex p) (wide_moment d.baseIndex hp) (fun i => by simp [wide])
    hP hQ τ

end Bost.An.Rows.Scale

namespace Bost.An.Rows.Scale
variable {H A : Type} [Group H] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {L : WordLen H} {a M ε : ℝ} {N : ℕ} (d : Scale L a M N ε) {p : Ell1 H A}

theorem compressed (hr : d.OnRange) (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (h1 : ‖(1:A)‖ ≤ 1) (he : p*p=p) (τ : I) :
    Proj.Compressed d.scale (d.mat p .r τ) (d.mat p .s τ) := by
  have hh := hr _ τ (wide d.baseIndex p) (wide_convolution d.baseIndex he) (wide_moment d.baseIndex hp)
  have hu := d.realizes hp h1 τ long_r
  have hv := d.realizes hp h1 τ long_s
  have hb := Proj.Compression.right_identities hu hv (d.inserts hp h1 τ long_r long_r)
    (d.inserts hp h1 τ long_r long_s) (d.inserts hp h1 τ long_s long_r)
    (d.inserts hp h1 τ long_s long_s) hh.1 hh.2
  exact ⟨hu.mat,hv.mat,hb.1,hb.2⟩

theorem cut_close (hp : Moment L a M (fun i => ‖p i‖ₑ)) (h1 : ‖(1:A)‖ ≤ 1)
    {P : Piece} (hP : P.Long) :
    d.scale.Err 1 (d.mat p P 1) ((d.cutKer P).eval p) :=
  Proj.Scale.Err.first (d.discarded hp hP h1)

end Bost.An.Rows.Scale
