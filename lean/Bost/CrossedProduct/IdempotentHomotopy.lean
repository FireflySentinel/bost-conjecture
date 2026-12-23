module

public import Bost.CoefficientAssembly.CrossedProduct

@[expose] public section

noncomputable section

open scoped unitInterval Matrix.Norms.Operator

namespace Bost.CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def rotationCos (𝕜 : Type) [RCLike 𝕜] (t : I) : 𝕜 :=
  algebraMap ℝ 𝕜 (Real.cos (Real.pi / 2 * (t : ℝ)))

def rotationSin (𝕜 : Type) [RCLike 𝕜] (t : I) : 𝕜 :=
  algebraMap ℝ 𝕜 (Real.sin (Real.pi / 2 * (t : ℝ)))

private theorem rotationCosSin (t : I) :
    rotationCos 𝕜 t * rotationCos 𝕜 t + rotationSin 𝕜 t * rotationSin 𝕜 t = 1 := by
  rw [rotationCos, rotationSin, ← map_mul, ← map_mul, ← map_add, ← map_one (algebraMap ℝ 𝕜)]
  congr 1
  simpa only [pow_two] using Real.cos_sq_add_sin_sq (Real.pi / 2 * (t : ℝ))

section Matrix

open Matrix

variable {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]

def imageRotation (t : I) (p : Matrix ι ι R) (q : Matrix κ κ R)
    (u : Matrix κ ι R) (v : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  let c := rotationCos 𝕜 t
  let s := rotationSin 𝕜 t
  fromBlocks ((c * c) • p) ((c * s) • v) ((c * s) • u) ((s * s) • q)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem imageRotation_zero (p : Matrix ι ι R) (q : Matrix κ κ R)
    (u : Matrix κ ι R) (v : Matrix ι κ R) :
    imageRotation (𝕜 := 𝕜) 0 p q u v = fromBlocks p 0 0 0 := by
  simp [imageRotation, rotationCos, rotationSin]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem imageRotation_one (p : Matrix ι ι R) (q : Matrix κ κ R)
    (u : Matrix κ ι R) (v : Matrix ι κ R) :
    imageRotation (𝕜 := 𝕜) 1 p q u v = fromBlocks (0 : Matrix ι ι R) 0 0 q := by
  simp [imageRotation, rotationCos, rotationSin]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem absorb_intertwiner {p : Matrix ι ι R} {q : Matrix κ κ R}
    {v : Matrix ι κ R} (hp : p * p = p) (hq : q * q = q) (hv : p * v * q = v) :
    p * v = v ∧ v * q = v := by
  constructor
  · calc
      p * v = p * (p * v * q) := congrArg (p * ·) hv.symm
      _ = p * v * q := by rw [← Matrix.mul_assoc p (p * v) q, ← Matrix.mul_assoc p p v, hp]
      _ = v := hv
  · calc
      v * q = (p * v * q) * q := congrArg (· * q) hv.symm
      _ = p * v * q := by rw [Matrix.mul_assoc (p * v) q q, hq]
      _ = v := hv

omit [DecidableEq ι] [DecidableEq κ] in
theorem imageRotation_idempotent (t : I)
    {p : Matrix ι ι R} {q : Matrix κ κ R} {u : Matrix κ ι R} {v : Matrix ι κ R}
    (hp : p * p = p) (hq : q * q = q) (hu : q * u * p = u) (hv : p * v * q = v)
    (huv : u * v = q) (hvu : v * u = p) :
    imageRotation (𝕜 := 𝕜) t p q u v * imageRotation (𝕜 := 𝕜) t p q u v =
      imageRotation (𝕜 := 𝕜) t p q u v := by
  obtain ⟨hqu, hup⟩ := absorb_intertwiner hq hp hu
  obtain ⟨hpv, hvq⟩ := absorb_intertwiner hp hq hv
  let c := rotationCos 𝕜 t
  let s := rotationSin 𝕜 t
  have hc : c * c + s * s = 1 := rotationCosSin t
  have h₁ : (c * c) * (c * c) + (c * s) * (c * s) = c * c := by
    linear_combination (c * c) * hc
  have h₂ : (c * c) * (c * s) + (c * s) * (s * s) = c * s := by
    linear_combination (c * s) * hc
  have h₃ : (c * s) * (c * c) + (s * s) * (c * s) = c * s := by
    linear_combination (c * s) * hc
  have h₄ : (c * s) * (c * s) + (s * s) * (s * s) = s * s := by
    linear_combination (s * s) * hc
  let m := fromBlocks ((c * c) • p) ((c * s) • v) ((c * s) • u) ((s * s) • q)
  change m * m = m
  simp only [m, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hp, hq, hqu, hup, hpv, hvq, huv, hvu, ← add_smul, h₁, h₂, h₃, h₄]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem continuous_imageRotation {Z : Type*} [TopologicalSpace Z] {t : Z → I}
    {p : Z → Matrix ι ι R} {q : Z → Matrix κ κ R} {u : Z → Matrix κ ι R}
    {v : Z → Matrix ι κ R} (ht : Continuous t) (hp : Continuous p) (hq : Continuous q)
    (hu : Continuous u) (hv : Continuous v) :
    Continuous fun z => imageRotation (𝕜 := 𝕜) (t z) (p z) (q z) (u z) (v z) := by
  have ht' : Continuous fun z => (t z : ℝ) := continuous_subtype_val.comp ht
  have hAngle : Continuous fun z => Real.pi / 2 * (t z : ℝ) := continuous_const.mul ht'
  have hc : Continuous fun z => rotationCos 𝕜 (t z) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp (Real.continuous_cos.comp hAngle)
  have hs : Continuous fun z => rotationSin 𝕜 (t z) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp (Real.continuous_sin.comp hAngle)
  exact ((hc.mul hc).smul hp).matrix_fromBlocks ((hc.mul hs).smul hv)
    ((hc.mul hs).smul hu) ((hs.mul hs).smul hq)

end Matrix

section Positions

open CoefficientAssembly

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} {X : Type*} [MulAction G X]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CompleteSpace A] in
def MatchesPositions (x : ι → X) (y : κ → X) (m : Matrix ι κ (CrossedProduct α)) : Prop :=
  ∀ i j (g : G), m i j g ≠ 0 → x i = g • y j

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem MatchesPositions.smul {x : ι → X} {y : κ → X} {m : Matrix ι κ (CrossedProduct α)}
    (hm : MatchesPositions x y m) (c : 𝕜) : MatchesPositions x y (c • m) := by
  intro i j g hg
  apply hm i j g
  intro hzero
  exact hg (by rw [Matrix.smul_apply, smul_apply, hzero, smul_zero])

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem matches_imageRotation (t : I) {x : ι → X} {y : κ → X}
    {p : Matrix ι ι (CrossedProduct α)} {q : Matrix κ κ (CrossedProduct α)}
    {u : Matrix κ ι (CrossedProduct α)} {v : Matrix ι κ (CrossedProduct α)}
    (hp : MatchesPositions x x p) (hq : MatchesPositions y y q)
    (hu : MatchesPositions y x u) (hv : MatchesPositions x y v) :
    MatchesPositions (Sum.elim x y) (Sum.elim x y) (imageRotation (𝕜 := 𝕜) t p q u v) := by
  rintro (i | i) (j | j) g hg
  · exact (hp.smul _) i j g hg
  · exact (hv.smul _) i j g hg
  · exact (hu.smul _) i j g hg
  · exact (hq.smul _) i j g hg

variable [TopologicalSpace X]

@[simps] def positionedImageRotation (t : I) (x : ι → X) (y : κ → X)
    {p : Matrix ι ι (CrossedProduct α)} {q : Matrix κ κ (CrossedProduct α)}
    {u : Matrix κ ι (CrossedProduct α)} {v : Matrix ι κ (CrossedProduct α)}
    (hp : p * p = p) (hq : q * q = q) (hu : q * u * p = u) (hv : p * v * q = v)
    (huv : u * v = q) (hvu : v * u = p)
    (hpx : MatchesPositions x x p) (hqy : MatchesPositions y y q)
    (huyx : MatchesPositions y x u) (hvxy : MatchesPositions x y v) :
    CrossedPositioned α X (ι ⊕ κ) :=
  ⟨(Sum.elim x y, ⟨imageRotation (𝕜 := 𝕜) t p q u v, imageRotation_idempotent t hp hq hu hv huv hvu⟩),
    (mem_crossedEndomorphisms _ _).mpr (matches_imageRotation t hpx hqy huyx hvxy)⟩

variable {Z : Type*} [TopologicalSpace Z]
  {x : Z → ι → X} {y : Z → κ → X}
  {p : Z → Matrix ι ι (CrossedProduct α)} {q : Z → Matrix κ κ (CrossedProduct α)}
  {u : Z → Matrix κ ι (CrossedProduct α)} {v : Z → Matrix ι κ (CrossedProduct α)}

@[simps] def imageRotationHomotopy (hx : Continuous x) (hy : Continuous y)
    (cp : Continuous p) (cq : Continuous q) (cu : Continuous u) (cv : Continuous v)
    (hp : ∀ z, p z * p z = p z) (hq : ∀ z, q z * q z = q z)
    (hu : ∀ z, q z * u z * p z = u z) (hv : ∀ z, p z * v z * q z = v z)
    (huv : ∀ z, u z * v z = q z) (hvu : ∀ z, v z * u z = p z)
    (hpx : ∀ z, MatchesPositions (x z) (x z) (p z))
    (hqy : ∀ z, MatchesPositions (y z) (y z) (q z))
    (huyx : ∀ z, MatchesPositions (y z) (x z) (u z))
    (hvxy : ∀ z, MatchesPositions (x z) (y z) (v z)) :
    C(I × Z, CrossedPositioned α X (ι ⊕ κ)) where
  toFun w := positionedImageRotation w.1 (x w.2) (y w.2) (hp w.2) (hq w.2) (hu w.2) (hv w.2)
    (huv w.2) (hvu w.2) (hpx w.2) (hqy w.2) (huyx w.2) (hvxy w.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi
      rintro (i | i)
      · exact (continuous_apply i).comp (hx.comp continuous_snd)
      · exact (continuous_apply i).comp (hy.comp continuous_snd)
    · exact (continuous_imageRotation (𝕜 := 𝕜) continuous_fst (cp.comp continuous_snd)
        (cq.comp continuous_snd) (cu.comp continuous_snd) (cv.comp continuous_snd)).subtype_mk _

end Positions

end Bost.CrossedProduct
