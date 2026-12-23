module

public import Bost.An.Interface

@[expose] public section

open scoped BigOperators ContDiff
open MeasureTheory

noncomputable section

namespace Bost.An.Cn

variable {H : Type*} [Group H]

def psiB : ContDiffBump (-(1 / 2) : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
def psi (x : ℝ) : ℝ := psiB x

def muB : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def mu (x : ℝ) : ℝ := muB.normed volume x

def mo (d t : ℝ) : ℝ := d⁻¹ * mu (t / d)

def rho (t : ℝ) : ℝ := ∫ x, mu x * mu (t - x)

def lag (t : ℝ) : ℝ := 2 * ∫ x in (0 : ℝ)..t, rho x

def Us (d σ t : ℝ) : ℝ := σ - lag (t / d)

def U (d t : ℝ) : ℝ := Us d (Real.sign t) t

def heav (t : ℝ) : ℝ := if 0 < t then 1 else 0

def cdf (δ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => ∫ w, mo (δ 0) w * heav (t - w)
  | j + 1 => fun t => ∫ w, mo (δ (j + 1)) w * cdf δ j (t - w)

def jmp (b : ℤ → H) (i : ℤ) : H →₀ ℝ := jump (b i) (b (i + 1))

def bL (b : ℤ → H) : H := b (sInf {i | b i ≠ b (i + 1)})

def avg (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (u : ℝ) : H →₀ ℝ :=
  Finsupp.single (bL b) 1 - ∑ᶠ i, E (u - v i) • jmp b i

def dY (F : SmoothField H) (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (i : ℤ) (u : ℝ) (o : F.Lab) : ℝ :=
  deriv E (u - v i) * dirD F.Y [jmp b i] (avg E v b u) o

def tY (F : SmoothField H) (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (u : ℝ) (o : F.Lab) : ℝ :=
  deriv (fun u => F.Y (avg E v b u) o) u

def tdY (F : SmoothField H) (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (i : ℤ) (u : ℝ) (o : F.Lab) : ℝ :=
  deriv (fun u => dY F E v b i u o) u

def lay (F : SmoothField H) (K : F.Lab → F.Lab → ℝ) (E : ℝ → ℝ) (d : ℝ)
    (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) : ℝ :=
  -(1 / 2) * ∫ p : ℝ × ℝ, psi p.1 * psi p.2 * U d (p.2 - p.1) *
    pair K (dY F E v b i (s + p.1)) (F.Y (avg E v b (s + p.2)))

def K0 (L : WordLen H) (r : ℝ) (h h' : H) : ℝ := tent r (L.len (h⁻¹ * h'))

def K0J (L : WordLen H) (r : ℝ) (b : ℤ → H) (i m : ℤ) : ℝ :=
  K0 L r (b i) (b m) - K0 L r (b i) (b (m + 1)) -
    (K0 L r (b (i + 1)) (b m) - K0 L r (b (i + 1)) (b (m + 1)))

def Hs (d σ x y : ℝ) : ℝ :=
  (∫ w in Set.Iic y, psi w * Us d σ (w - x)) - (σ + 1) / 2 * ∫ w, psi w * Us d 1 (w - x)

def raw (L : WordLen H) (r d : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) : ℝ :=
  -(1 / 2) * psi (v i - s) * ∑ᶠ m, K0J L r b i m * Hs d ((m - i).sign : ℝ) (v i - s) (v m - s)

def cen (F : SmoothField H) (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) : ℝ :=
  ∑ᶠ o, tY F E v b (s - 1 / 2) o * dY F E v b i (s - 1 / 2) o

def rawM (L : WordLen H) (r d : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i j : ℤ) : ℝ :=
  psi (v i - s) * psi (v j - s) * Us d ((j - i).sign : ℝ) (v j - v i) * K0J L r b i j

def layM (F : SmoothField H) (K : F.Lab → F.Lab → ℝ) (E : ℝ → ℝ) (d : ℝ)
    (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i j : ℤ) : ℝ :=
  ∫ p : ℝ × ℝ, psi p.1 * psi p.2 * U d (p.2 - p.1) *
    pair K (dY F E v b i (s + p.1)) (dY F E v b j (s + p.2))

def cenM (F : SmoothField H) (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i j : ℤ) : ℝ :=
  ∑ᶠ o, (tdY F E v b i (s - 1 / 2) o * dY F E v b j (s - 1 / 2) o -
    tdY F E v b j (s - 1 / 2) o * dY F E v b i (s - 1 / 2) o)

def rad (R J j : ℕ) : ℕ := 6 ^ min j J * R

def bs (R J : ℕ) : ℕ → ℝ
  | 0 => R
  | j + 1 => if j < J then bs R J j ^ (3 / 2 : ℝ) else 2 * bs R J j

structure Fix where
  δs : ℝ
  εs : ℝ
  C₀ : ℝ
  J : ℕ
  δs_pos : 0 < δs
  δs_le : δs ≤ 1 / 100
  εs_pos : 0 < εs
  εs_le : εs ≤ 1 / 1000
  C₀_pos : 0 < C₀
  J_big : 200 < (3 / 2 : ℝ) ^ J

def Fix.eps (f : Fix) (j : ℕ) : ℝ := f.εs / (1 + j) ^ 2

def Fix.ach (f : Fix) (R j : ℕ) : ℝ :=
  if j < f.J then f.C₀ * (f.eps j)⁻¹ ^ 10 else f.C₀ * (rad R f.J j : ℝ) ^ 10 * (f.eps j)⁻¹ ^ 10

structure Par (L : WordLen H) (f : Fix) where
  R : ℕ
  R_ge : 4 ≤ R
  B : ℝ
  e : ℕ
  B_ge : 1 ≤ B
  chan : ∀ j : ℕ, SpatialChannel L (rad R f.J j) (rad R f.J (j + 1)) (f.eps j) (f.ach R j)
    (B * (1 + j) ^ e)
  N : ℕ
  cf : CentreField L (rad R f.J f.J) N B

def CF.toSF {L : WordLen H} {r N : ℕ} {B : ℝ} (hr : 0 < r) (C : CentreField L r N B) :
    SmoothField H where
  Lab := H
  Y := C.Y
  equivar g P o := C.equivar g P o
  finite_supp S := by
    classical
    refine ⟨S.biUnion fun h => ((L.finite_ball (2 * r)).toFinset).image (h * ·), ?_⟩
    intro P hP o ho
    by_contra hne
    have h1 := C.supp P o hne
    have h2 : score L r P o = 0 := by
      unfold score
      refine Finset.sum_eq_zero fun h hh => ?_
      have hlen : ¬ L.len (h⁻¹ * o) ≤ 2 * r := by
        intro hle
        apply ho
        rw [Finset.mem_biUnion]
        refine ⟨h, hP hh, Finset.mem_image.2 ⟨h⁻¹ * o, ?_, by simp⟩⟩
        simpa using hle
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      have : (2 * r : ℝ) < L.len (h⁻¹ * o) := by exact_mod_cast not_le.1 hlen
      have h3 : (2 : ℝ) - (L.len (h⁻¹ * o) : ℝ) / r ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hr']
        exact this.le
      simp [tent, max_eq_left h3]
    rw [h2] at h1
    norm_num at h1
  smooth := C.smooth
  nonneg := C.nonneg

namespace Par

variable {L : WordLen H} {f : Fix} (p : Par L f)

theorem rad_pos : 0 < rad p.R f.J f.J := by
  have := p.R_ge
  unfold rad
  positivity

def cF : SmoothField H := CF.toSF p.rad_pos p.cf

def dl (n : ℕ) (j : ℕ) : ℝ := bs p.R f.J j / n

def lev (n : ℕ) : ℕ := Nat.findGreatest (fun j => bs p.R f.J j ≤ f.δs * n) n

def E (n j : ℕ) : ℝ → ℝ := cdf (p.dl n) j

open Classical in
def co (n : ℕ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) : ℝ :=
  if Tame b then
    n * raw L p.R (p.dl n 0) v b s i +
      n * ∑ j ∈ Finset.range (p.lev n),
        lay (p.chan j).toSmoothField (p.chan j).K (p.E n j) (p.dl n (j + 1)) v b s i -
      (n : ℝ) ^ (9 / 8 : ℝ) * cen p.cF (p.E n (p.lev n)) v b s i
  else 0

open Classical in
def coM (n : ℕ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i j : ℤ) : ℝ :=
  if Tame b then
    n * rawM L p.R (p.dl n 0) v b s i j +
      n * ∑ k ∈ Finset.range (p.lev n),
        layM (p.chan k).toSmoothField (p.chan k).K (p.E n k) (p.dl n (k + 1)) v b s i j -
      (n : ℝ) ^ (9 / 8 : ℝ) * cenM p.cF (p.E n (p.lev n)) v b s i j
  else 0

open Classical in
def tP (n : ℕ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) : H →₀ ℝ :=
  if Tame b then avg (p.E n (p.lev n)) v b (s - 1 / 2) else 0

def qq (n : ℕ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) : ℝ := qmax L (rad p.R f.J f.J) (p.tP n v b s)

def Yq (n : ℕ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) : H → ℝ := p.cf.Y (p.tP n v b s)

structure Adm (n : ℕ) : Prop where
  pos : 0 < n
  scale : bs p.R f.J f.J ≤ f.δs * n

end Par

end Bost.An.Cn
