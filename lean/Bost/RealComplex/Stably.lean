module

public import Bost.TopK.Cubes
public import Bost.TopK.Sized
public import Bost.Period.Reindex
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {D : Type*} [NormedRing D]
    {ι κ γ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] {N M : Type}

theorem expands_relabel (p : Cubes D ι N) (e : ι ≃ κ) : Cubes.Expands p (Cubes.inCoords e p) :=
  ⟨(Equiv.sumEmpty ι Empty).trans e, by
    unfold Cubes.place
    rw [← Cubes.inCoords_trans]
    exact congrArg (Cubes.inCoords e) (Cubes.place_empty p)⟩

theorem expands_changeAxes {p : Cubes D ι N} {q : Cubes D κ N} (h : Cubes.Expands p q)
    (e : N ≃ M) : Cubes.Expands (Bost.Period.changeAxes e p) (Bost.Period.changeAxes e q) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, rfl⟩

def Stably (p : Cubes D ι N) (q : Cubes D κ N) : Prop :=
  ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (r r' : Cubes D γ N),
    Cubes.Expands p r ∧ Cubes.Expands q r' ∧ GenLoop.Homotopic r r'

theorem Stably.of_expands {p : Cubes D ι N} {q : Cubes D κ N} (h : Cubes.Expands p q) :
    Stably p q :=
  ⟨κ, inferInstance, inferInstance, q, q, h, Cubes.Expands.refl q, GenLoop.Homotopic.refl q⟩

theorem Stably.of_homotopic {p q : Cubes D ι N} (h : GenLoop.Homotopic p q) : Stably p q :=
  ⟨ι, inferInstance, inferInstance, p, q, Cubes.Expands.refl p, Cubes.Expands.refl q, h⟩

theorem Stably.symm {p : Cubes D ι N} {q : Cubes D κ N} (h : Stably p q) : Stably q p := by
  obtain ⟨γ, _, _, r, r', hp, hq, H⟩ := h
  exact ⟨γ, inferInstance, inferInstance, r', r, hq, hp, H.symm⟩

theorem Stably.trans [NormedAlgebra ℂ D] {ρ : Type} [Fintype ρ] [DecidableEq ρ] {p : Cubes D ι N} {q : Cubes D κ N}
    {s : Cubes D ρ N} (h₁ : Stably p q) (h₂ : Stably q s) : Stably p s := by
  obtain ⟨γ, _, _, r, r', hp, hq, H₁⟩ := h₁
  obtain ⟨δ, _, _, t, t', hq', hs, H₂⟩ := h₂
  let a := Cubes.right δ r
  let a' := Cubes.right δ r'
  let b := Cubes.inCoords (Equiv.sumComm δ γ) (Cubes.right γ t)
  let b' := Cubes.inCoords (Equiv.sumComm δ γ) (Cubes.right γ t')
  have ha' : Cubes.Expands q a' := hq.trans (Cubes.Expands.right_block r')
  have hb : Cubes.Expands q b :=
    (hq'.trans (Cubes.Expands.right_block t)).trans (expands_relabel _ _)
  have hm : GenLoop.Homotopic (Cubes.right (γ ⊕ δ) a') (Cubes.right (γ ⊕ δ) b) :=
    Cubes.Expands.padded (𝕜 := ℂ) ha' hb
  have h₁ : GenLoop.Homotopic (Cubes.right (γ ⊕ δ) a) (Cubes.right (γ ⊕ δ) a') :=
    Cubes.right_hom (Cubes.right_hom H₁)
  have h₂ : GenLoop.Homotopic (Cubes.right (γ ⊕ δ) b) (Cubes.right (γ ⊕ δ) b') :=
    Cubes.right_hom (Cubes.inCoords_hom _ (Cubes.right_hom H₂))
  refine ⟨(γ ⊕ δ) ⊕ (γ ⊕ δ), inferInstance, inferInstance, Cubes.right (γ ⊕ δ) a,
    Cubes.right (γ ⊕ δ) b', ?_, ?_, (h₁.trans hm).trans h₂⟩
  · exact (hp.trans (Cubes.Expands.right_block r)).trans (Cubes.Expands.right_block a)
  · exact ((hs.trans (Cubes.Expands.right_block t')).trans (expands_relabel _ _)).trans
      (Cubes.Expands.right_block b')

theorem Stably.changeAxes {p : Cubes D ι N} {q : Cubes D κ N} (h : Stably p q) (e : N ≃ M) :
    Stably (Bost.Period.changeAxes e p) (Bost.Period.changeAxes e q) := by
  obtain ⟨γ, _, _, r, r', hp, hq, H⟩ := h
  exact ⟨γ, inferInstance, inferInstance, _, _, expands_changeAxes hp e, expands_changeAxes hq e,
    Bost.Period.preservesHomotopy e H⟩

theorem Stably.susp {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NormedAlgebra 𝕜 D]
    {p : Cubes D ι N} {q : Cubes D κ N} (h : Stably p q) :
    Stably (Cubes.susp (𝕜 := 𝕜) p) (Cubes.susp (𝕜 := 𝕜) q) := by
  obtain ⟨γ, _, _, r, r', hp, hq, H⟩ := h
  exact ⟨_, inferInstance, inferInstance, Cubes.susp (𝕜 := 𝕜) r, Cubes.susp (𝕜 := 𝕜) r',
    hp.suspend, hq.suspend, Cubes.susp_hom H⟩

theorem Stably.classAt {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NormedAlgebra 𝕜 D]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] {j : ℤ} (a : ℕ)
    {p : Cubes D ι (axis 𝕜 j (a+1))} {q : Cubes D κ (axis 𝕜 j (a+1))} (h : Stably p q) :
    Bost.TopK.classAt (𝕜 := 𝕜) a p = Bost.TopK.classAt (𝕜 := 𝕜) a q := by
  obtain ⟨γ, _, _, r, r', hp, hq, H⟩ := h
  rw [classAt_expand (𝕜 := 𝕜) a hp, classAt_expand (𝕜 := 𝕜) a hq, classAt_hom (𝕜 := 𝕜) a H]

theorem conj_homotopic {p q : Cubes D ι N}
    (v w : C(I × (N → I), Matrix (ι ⊕ ι) (ι ⊕ ι) D))
    (hvw : ∀ z, v z * w z = 1) (hwv : ∀ z, w z * v z = 1)
    (hb : ∀ z, v z * base ι D = base ι D * v z) (h₀ : ∀ x, v (0, x) = 1)
    (h₁ : ∀ x, (q x).val = v (1, x) * (p x).val * w (1, x)) : GenLoop.Homotopic p q := by
  have hid (z : I × (N → I)) : (v z * (p z.2).val * w z) * (v z * (p z.2).val * w z) =
      v z * (p z.2).val * w z := by
    calc
      _ = v z * (p z.2).val * (w z * v z) * (p z.2).val * w z := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hwv, Matrix.mul_one, Matrix.mul_assoc (v z), (p z.2).property]
  let F (z : I × (N → I)) : Proj D ι := ⟨v z * (p z.2).val * w z, hid z⟩
  have hF : Continuous F :=
    ((v.continuous.matrix_mul (p.val.continuous.subtype_val.comp continuous_snd)).matrix_mul
      w.continuous).subtype_mk _
  refine post_hom F hF (fun x => ?_) (fun x => ?_) (fun t x hx => ?_)
  · apply Subtype.ext
    have hw : w (0, x) = 1 := by
      have h := hvw (0, x)
      rwa [h₀, Matrix.one_mul] at h
    change v (0, x) * (p x).val * w (0, x) = (p x).val
    rw [h₀, hw, Matrix.one_mul, Matrix.mul_one]
  · exact Subtype.ext (h₁ x).symm
  · apply Subtype.ext
    change v (t, x) * (p x).val * w (t, x) = base ι D
    rw [show p x = reference D ι from p.property x hx]
    change v (t, x) * base ι D * w (t, x) = base ι D
    rw [hb, Matrix.mul_assoc, hvw, Matrix.mul_one]

variable [NormedAlgebra ℂ D] {J : Type} [Fintype J] [DecidableEq J]

def cmat (G : Matrix J J ℂ) : Matrix J J D := (algebraMap ℂ D).mapMatrix G

theorem cmat_base : cmat (D := D) (base ι ℂ) = base ι D := by
  unfold cmat base
  rw [RingHom.mapMatrix_apply, fromBlocks_map,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]

theorem continuous_cmat : Continuous (cmat (D := D) (J := J)) :=
  continuous_id.matrix_map (continuous_algebraMap ℂ D)

theorem exists_det_path (G : Matrix J J ℂ) (hG : G.det ≠ 0) :
    ∃ g : C(I, ℂ), g 0 = 0 ∧ g 1 = 1 ∧ ∀ s, (1 + g s • (G - 1)).det ≠ 0 := by
  let P : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) • (G - 1).map Polynomial.C).det
  have hP (z : ℂ) : P.eval z = (1 + z • (G - 1)).det := by
    change (Polynomial.evalRingHom z) P = _
    rw [show P = (1 + (Polynomial.X : Polynomial ℂ) • (G - 1).map Polynomial.C).det from rfl,
      RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite (Polynomial.eval z)]
  have hP0 : P ≠ 0 := by
    intro h
    have h0 := hP 0
    rw [h] at h0
    simp at h0
  have hs : Set.Countable {z : ℂ | P.IsRoot z} := (Polynomial.finite_setOfPred_isRoot hP0).countable
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hc := hs.isPathConnected_compl_of_one_lt_rank hr
  have h0 : (0 : ℂ) ∈ {z : ℂ | P.IsRoot z}ᶜ := by
    change ¬ P.eval 0 = 0
    rw [hP]
    simp
  have h1 : (1 : ℂ) ∈ {z : ℂ | P.IsRoot z}ᶜ := by
    change ¬ P.eval 1 = 0
    rw [hP, one_smul, add_sub_cancel]
    exact hG
  obtain ⟨g, hg⟩ := hc.joinedIn 0 h0 1 h1
  refine ⟨g.toContinuousMap, g.source, g.target, fun s => ?_⟩
  rw [← hP]
  exact hg s

theorem conj_const {p q : Cubes D ι N} (G Gi : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (hGi : G * Gi = 1)
    (hb : G * base ι ℂ = base ι ℂ * G)
    (h : ∀ x, (q x).val = cmat G * (p x).val * cmat Gi) : GenLoop.Homotopic p q := by
  have hdet : G.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hGi
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  obtain ⟨g, g0, g1, hg⟩ := exists_det_path G hdet
  let m (s : I) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := 1 + g s • (G - 1)
  have hm : Continuous m := continuous_const.add (g.continuous.smul continuous_const)
  have hu (s : I) : IsUnit (m s).det := isUnit_iff_ne_zero.mpr (hg s)
  have hmi : Continuous fun s => (m s)⁻¹ := by
    have he : (fun s => (m s)⁻¹) = fun s => (m s).det⁻¹ • (m s).adjugate := by
      funext s
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [he]
    exact (hm.matrix_det.inv₀ hg).smul hm.matrix_adjugate
  let v : C(I × (N → I), Matrix (ι ⊕ ι) (ι ⊕ ι) D) :=
    ⟨fun z => cmat (m z.1), continuous_cmat.comp (hm.comp continuous_fst)⟩
  let w : C(I × (N → I), Matrix (ι ⊕ ι) (ι ⊕ ι) D) :=
    ⟨fun z => cmat (m z.1)⁻¹, continuous_cmat.comp (hmi.comp continuous_fst)⟩
  have cmul (a b : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : cmat (D := D) a * cmat b = cmat (a * b) :=
    (map_mul (algebraMap ℂ D).mapMatrix a b).symm
  have cone : cmat (D := D) (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = 1 := map_one (algebraMap ℂ D).mapMatrix
  have m0 : m 0 = 1 := by simp [m, g0]
  have m1 : m 1 = G := by simp [m, g1]
  refine conj_homotopic v w (fun z => ?_) (fun z => ?_) (fun z => ?_) (fun x => ?_) (fun x => ?_)
  · change cmat (m z.1) * cmat (m z.1)⁻¹ = 1
    rw [cmul, Matrix.mul_nonsing_inv _ (hu _), cone]
  · change cmat (m z.1)⁻¹ * cmat (m z.1) = 1
    rw [cmul, Matrix.nonsing_inv_mul _ (hu _), cone]
  · change cmat (m z.1) * base ι D = base ι D * cmat (m z.1)
    have hc : m z.1 * base ι ℂ = base ι ℂ * m z.1 := by
      simp only [m, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hb]
    rw [← cmat_base, cmul, cmul, hc]
  · change cmat (m 0) = 1
    rw [m0, cone]
  · change (q x).val = cmat (m 1) * (p x).val * cmat (m 1)⁻¹
    rw [m1, Matrix.inv_eq_right_inv hGi, h]

end Bost.RealComplex
