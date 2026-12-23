module

public import Bost.KTheory.WoodNormalized

@[expose] public section
noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec Bost.Analytic GenLoop
open Bost.KTheory.WoodProjection Bost.KTheory.WoodTwistPaths Bost.KTheory.WoodNormalized

namespace Bost.KTheory.WoodMobius

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency true

abbrev padWidth (ι : Type) (n : ℕ) := (ι⊕Fin n)⊕(ι⊕Fin n)

section Padding
variable {D : Type*} [NormedRing D] {ι N : Type} [Fintype ι] [DecidableEq ι]

def padProj (n : ℕ) (p : Proj D ι) : Proj D (padWidth ι n) :=
  blockSum (blockSum p (reference D (Fin n))) (reference D (ι⊕Fin n))

theorem continuous_padProj (n : ℕ) : Continuous (padProj (D:=D) (ι:=ι) n) :=
  continuous_blockSum (continuous_blockSum continuous_id continuous_const) continuous_const

@[simp] theorem padProj_ref (n : ℕ) : padProj n (reference D ι)=reference D (padWidth ι n) := by
  rw [padProj,blockSum_ref,blockSum_ref]

def padCube (n : ℕ) (p : Cubes D ι N) : Cubes D (padWidth ι n) N :=
  Cubes.right (ι⊕Fin n) (Cubes.right (Fin n) p)

@[simp] theorem padCube_apply (n : ℕ) (p : Cubes D ι N) (x : N→I) : padCube n p x=padProj n (p x) := rfl

variable {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 D] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]

theorem onPad (f : D →A[𝕜] R) (n : ℕ) (p : Proj D ι) :
    onProj f (padProj n p) = padProj n (onProj f p) := by
  simp [padProj,onBlockSum,onProj_ref]

end Padding

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]


variable (qR : A →A[ℝ] ℝ) (qC : (Cplx A) →A[ℂ] ℂ)
variable (hinc : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (p : Proj A κ),
    onProj (𝕜:=ℝ) qR p=reference ℝ κ → onProj (𝕜:=ℂ) qC (onProj (𝕜:=ℝ) inclUnit p)=reference ℂ κ)
variable (hconj : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (p : Proj (Cplx A) κ),
    onProj (𝕜:=ℂ) qC p=reference ℂ κ → onProj (𝕜:=ℂ) qC (onProj (𝕜:=ℝ) conjugateUnit p)=reference ℂ κ)
variable (hreal : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (t : I) (p : Proj (Cplx A) κ),
    onProj (𝕜:=ℂ) qC p=reference ℂ κ → onProj (𝕜:=ℝ) qR (realProj t p)=reference ℝ (width κ))
variable (h : ∀ {κ M : Type} [Fintype κ] [DecidableEq κ] [Fintype M]
    (p : Cubes (Cplx A) κ M), IsNormalized (𝕜:=ℂ) qC p →
    ∃ n : ℕ, ∃ H : I×(M→I) → Proj (Cplx A) (padWidth κ n), Continuous H ∧
      (∀ z, onProj (𝕜:=ℂ) qC (H z)=reference ℂ (padWidth κ n)) ∧
      (∀ x, H (0,x)=padCube n p x) ∧
      (∀ x, H (1,x)=reference (Cplx A) (padWidth κ n)) ∧
      (∀ s x, x∈Cube.boundary M → H (s,x)=reference (Cplx A) (padWidth κ n)))

def mobiusFirst (H : I×(N→I) → Proj (Cplx A) ι) (w : I×(I×(N→I))) : Proj A (width ι) :=
  realProj w.2.1 (twist H w.1 w.2.1 w.2.2)

def mobiusSecond (J : I×((Unit⊕N)→I) → Proj (Cplx A) ι) (w : I×(I×(N→I))) : Proj A (width ι) :=
  realProj w.2.1 (J (w.1,cubeJoin w.2.2 w.2.1))

omit [Fintype N] in
theorem continuous_mobiusFirst (p : Cubes A ι N) (H : I×(N→I) → Proj (Cplx A) ι)
    (hc : Continuous H) (h0 : ∀ x,H (0,x)=inclProj (p x)) : Continuous (mobiusFirst H) :=
  continuous_realProj_of (A:=A) (ι:=ι) (continuous_fst.comp continuous_snd) (continuous_twist p H hc h0)

omit [Fintype N] in
theorem continuous_mobiusSecond (J : I×((Unit⊕N)→I) → Proj (Cplx A) ι) (hc : Continuous J) : Continuous (mobiusSecond J) :=
  continuous_realProj_of (A:=A) (ι:=ι) (continuous_fst.comp continuous_snd)
    (hc.comp (continuous_fst.prodMk (continuous_cubeJoin.comp continuous_snd)))

omit [Fintype N] in
theorem mobiusFirst_start (p : Cubes A ι N) (H : I×(N→I) → Proj (Cplx A) ι)
    (h0 : ∀ x,H (0,x)=inclProj (p x)) (t : I) (x : N→I) :
    mobiusFirst H (0,t,x)=realProjIncl t (p x) := by
  change realProj t (twist H 0 t x)=realProj t (onProj (𝕜:=ℝ) inclUnit (p x))
  rw [twist_start p H h0]

omit [Fintype N] in
theorem mobiusSecond_end (J : I×((Unit⊕N)→I) → Proj (Cplx A) ι)
    (h1 : ∀ x,J (1,x)=reference (Cplx A) ι) (t : I) (x : N→I) :
    mobiusSecond J (1,t,x)=reference A (width ι) := by
  change realProj t (J (1,cubeJoin x t)) = _
  rw [h1,realProj_ref]

omit [Fintype N] in
theorem mobius_first_loop (H : I×(N→I) → Proj (Cplx A) ι) (s : I) (x : N→I) :
    mobiusFirst H (s,1,x)=mobiusFirst H (s,0,x) := by
  change realProj 1 (twist H s 1 x)=realProj 0 (twist H s 0 x)
  rw [twist_endpoint,realProj_end]

omit [Fintype N] in
theorem mobius_second_loop (J : I×((Unit⊕N)→I) → Proj (Cplx A) ι)
    (hb : ∀ s y,y∈Cube.boundary (Unit⊕N) → J (s,y)=reference (Cplx A) ι) (s : I) (x : N→I) :
    mobiusSecond J (s,1,x)=mobiusSecond J (s,0,x) := by
  change realProj 1 (J (s,cubeJoin x 1))=realProj 0 (J (s,cubeJoin x 0))
  rw [hb _ _ ((cubeJoin_boundary _ _).2 (Or.inr (Or.inr rfl))),
      hb _ _ ((cubeJoin_boundary _ _).2 (Or.inr (Or.inl rfl))),realProj_ref,realProj_ref]

omit [Fintype N] in
include hreal hconj in
theorem mobius_first_normalized (H : I×(N→I) → Proj (Cplx A) ι)
    (hn : ∀ w,onProj (𝕜:=ℂ) qC (H w)=reference ℂ ι) (w : I×(I×(N→I))) :
    onProj (𝕜:=ℝ) qR (mobiusFirst H w)=reference ℝ (width ι) := by
  change onProj (𝕜:=ℝ) qR (realProj w.2.1 (twist H w.1 w.2.1 w.2.2))=reference ℝ (width ι)
  apply hreal
  unfold twist
  split
  · exact hn _
  · exact hconj _ (hn _)

omit [Fintype N] in
include hreal in
theorem mobius_second_normalized (J : I×((Unit⊕N)→I) → Proj (Cplx A) ι)
    (hn : ∀ w,onProj (𝕜:=ℂ) qC (J w)=reference ℂ ι) (w : I×(I×(N→I))) :
    onProj (𝕜:=ℝ) qR (mobiusSecond J w)=reference ℝ (width ι) := hreal _ _ (hn _)

omit [Fintype N] in
theorem mobius_first_boundary (H : I×(N→I) → Proj (Cplx A) ι)
    (hb : ∀ s x,x∈Cube.boundary N → H (s,x)=reference (Cplx A) ι) (s t : I) (x : N→I) (hx : x∈Cube.boundary N) :
    mobiusFirst H (s,t,x)=reference A (width ι) := by
  change realProj t (twist H s t x)=_
  rw [twist_reference H x (fun r => hb r x hx),realProj_ref]

omit [Fintype N] in
theorem mobius_second_boundary (J : I×((Unit⊕N)→I) → Proj (Cplx A) ι)
    (hb : ∀ s y,y∈Cube.boundary (Unit⊕N) → J (s,y)=reference (Cplx A) ι) (s t : I) (x : N→I) (hx : x∈Cube.boundary N) :
    mobiusSecond J (s,t,x)=reference A (width ι) := by
  change realProj t (J (s,cubeJoin x t))=_
  rw [hb _ _ ((cubeJoin_boundary _ _).2 (Or.inl hx)),realProj_ref]

omit [Fintype N] in
include hreal hconj in
theorem mobius_combine (p : Cubes A ι N)
    (H : I×(N→I) → Proj (Cplx A) ι) (hHc : Continuous H)
    (hHn : ∀ w, onProj (𝕜:=ℂ) qC (H w)=reference ℂ ι)
    (hH₀ : ∀ x, H (0,x)=inclProj (A:=A) (ι:=ι) (p x))
    (hHb : ∀ s x,x∈Cube.boundary N → H (s,x)=reference (Cplx A) ι)
    (J : I×((Unit⊕N)→I) → Proj (Cplx A) ι)
    (hJc : Continuous J) (hJn : ∀ w,onProj (𝕜:=ℂ) qC (J w)=reference ℂ ι)
    (hJ₀ : ∀ x t, J (0,cubeJoin x t)=twist H 1 t x)
    (hJ₁ : ∀ y,J (1,y)=reference (Cplx A) ι)
    (hJb : ∀ s y,y∈Cube.boundary (Unit⊕N) → J (s,y)=reference (Cplx A) ι) :
    ∃ R : I×(I×(N→I)) → Proj A (width ι),
      Continuous R ∧
      (∀ (t:I) (x:N→I),R (0,t,x)=realProjIncl (A:=A) (ι:=ι) t (p x)) ∧
      (∀ (t:I) (x:N→I),R (1,t,x)=reference A _) ∧
      (∀ (s:I) (x:N→I),R (s,1,x)=R (s,0,x)) ∧
      (∀ w : I×(I×(N→I)),onProj (𝕜:=ℝ) qR (R w)=reference ℝ _) ∧
      (∀ (s t:I) (x:N→I),x∈Cube.boundary N → R (s,t,x)=reference A _) := by
  let P := mobiusFirst H
  let Q := mobiusSecond J
  have hp : Continuous P := continuous_mobiusFirst p H hHc hH₀
  have hq : Continuous Q := continuous_mobiusSecond J hJc
  have he (w : I×(N→I)) : P (1,w)=Q (0,w) := by
    change realProj w.1 (twist H 1 w.1 w.2)=realProj w.1 (J (0,cubeJoin w.2 w.1))
    rw [hJ₀]
  refine ⟨fun w => concat P Q w.1 w.2,continuous_concat hp hq he,?_,?_,?_,?_,?_⟩
  · intro t x; change concat P Q 0 (t,x)=_; rw [concat_zero]; exact mobiusFirst_start p H hH₀ t x
  · intro t x; change concat P Q 1 (t,x)=_; rw [concat_one]; exact mobiusSecond_end J hJ₁ t x
  · intro s x; change concat P Q s (1,x)=concat P Q s (0,x); unfold concat; split_ifs
    · exact mobius_first_loop H _ _
    · exact mobius_second_loop J hJb _ _
  · intro w; change onProj (𝕜:=ℝ) qR (concat P Q w.1 w.2)=_; unfold concat; split_ifs
    · exact mobius_first_normalized qR qC hconj hreal H hHn _
    · exact mobius_second_normalized qR qC hreal J hJn _
  · intro s t x hx; change concat P Q s (t,x)=_; unfold concat; split_ifs
    · exact mobius_first_boundary H hHb _ _ _ hx
    · exact mobius_second_boundary J hJb _ _ _ hx

include hinc hconj hreal h in
theorem mobius_null
    (p : Cubes A ι N) (hp : IsNormalized (𝕜:=ℝ) qR p) :
    ∃ n₁ n₂ : ℕ, ∃ R : I × (I × (N→I)) → Proj A (width (padWidth (padWidth ι n₁) n₂)),
      Continuous R ∧
      (∀ (t:I) (x:N→I), R (0,t,x)=realProjIncl (A:=A) (ι:=padWidth (padWidth ι n₁) n₂) t (padCube n₂ (padCube n₁ p) x)) ∧
      (∀ (t:I) (x:N→I), R (1,t,x)=reference A _) ∧
      (∀ (s:I) (x:N→I), R (s,1,x)=R (s,0,x)) ∧
      (∀ w : I×(I×(N→I)), onProj (𝕜:=ℝ) qR (R w)=reference ℝ _) ∧
      (∀ (s t:I) (x:N→I), x ∈ Cube.boundary N → R (s,t,x)=reference A _) := by
  obtain ⟨n₁,H,hHc,hHn,hH₀,hH₁,hHb⟩ := h (onCubes (𝕜:=ℝ) inclUnit p) (fun x => hinc (p x) (hp x))
  let p₁ := padCube n₁ p
  have h0 (x : N→I) : H (0,x)=onProj (𝕜:=ℝ) inclUnit (p₁ x) := by
    rw [hH₀]; change padProj n₁ (inclProj (A:=A) (ι:=ι) (p x)) = onProj (𝕜:=ℝ) inclUnit (padProj n₁ (p x)); rw [onPad]; rfl
  have hc := continuous_twist p₁ H hHc h0
  have hb (x : N→I) (t : I) (hx : x ∈ Cube.boundary N ∨ t=0 ∨ t=1) :
      twist H 1 t x=reference (Cplx A) (padWidth ι n₁) := by
    rcases hx with hx|ht|ht
    · exact twist_reference H x (fun s => hHb s x hx) _ _
    · rw [ht,twist_zero,hH₁]
    · rw [ht,twist_one,hH₁,onProj_ref]
  let F := extraCube (fun w => twist H 1 w.1 w.2) (hc.comp (continuous_const.prodMk continuous_id)) hb
  have htw (s t : I) (x : N→I) : onProj (𝕜:=ℂ) qC (twist H s t x)=reference ℂ _ := by
    unfold twist
    split
    · exact hHn _
    · exact hconj _ (hHn _)
  have hFn : IsNormalized (𝕜:=ℂ) qC F := fun w => htw 1 (cubeSplit w).1 (cubeSplit w).2
  obtain ⟨n₂,J,hJc,hJn,hJ₀,hJ₁,hJb⟩ := h F hFn
  let p₂ := padCube n₂ p₁
  let H' := fun w => padProj n₂ (H w)
  have hH'c : Continuous H' := (continuous_padProj n₂).comp hHc
  have hH'n (w : I×(N→I)) : onProj (𝕜:=ℂ) qC (H' w)=reference ℂ _ := by
    change onProj qC (padProj n₂ (H w)) = _; rw [onPad,hHn,padProj_ref]
  have hH'₀ (x : N→I) : H' (0,x)=onProj inclUnit (p₂ x) := by
    change padProj n₂ (H (0,x))=onProj inclUnit (padProj n₂ (p₁ x)); rw [h0,onPad]
  have hH'b (s : I) (x : N→I) (hx : x∈Cube.boundary N) : H' (s,x)=reference (Cplx A) _ := by
    change padProj n₂ (H (s,x))=_; rw [hHb _ _ hx,padProj_ref]
  have hJ0' (x : N→I) (t : I) : J (0,cubeJoin x t)=twist H' 1 t x := by
    rw [hJ₀]
    change padProj n₂ (twist H 1 t x) = twist H' 1 t x
    unfold twist
    split_ifs
    · rfl
    · rw [onPad]
  obtain ⟨R,hR⟩ := mobius_combine qR qC hconj hreal p₂ H' hH'c hH'n hH'₀ hH'b J hJc hJn hJ0' hJ₁ hJb
  exact ⟨n₁,n₂,R,hR⟩

end Bost.KTheory.WoodMobius
