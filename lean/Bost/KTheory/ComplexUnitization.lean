module

public import Bost.KTheory.Complexification
public import Bost.KTheory.RelativeBottCancellation
public import Bost.KTheory.CubeTransfer
public import Bost.Analytic.NonUnitalComparison

@[expose] public section

noncomputable section
open scoped Classical
open Bost.TopK Bost.Spec Bost.Analytic WithLp Topology GenLoop

namespace Bost.KTheory

set_option synthInstance.maxSize 1024

variable {X : Type*} [NonUnitalNormedRing X] [NormedSpace ℝ X]
  [IsScalarTower ℝ X X] [SMulCommClass ℝ X X]

abbrev ComplexifiedUnitization (X : Type*) [NonUnitalNormedRing X] [NormedSpace ℝ X]
  [IsScalarTower ℝ X X] [SMulCommClass ℝ X X] := Cplx (BanachUnitization ℝ X)

def complexUnitizationAlg : BanachUnitization ℂ (Cplx X) →ₐ[ℂ] ComplexifiedUnitization X :=
  (Unitization.lift (Cplx.map (includeIdeal ℝ (I:=X)))).comp (unitizationAlgEquiv ℂ).toAlgHom

theorem complexUnitizationAlg_re (a : BanachUnitization ℂ (Cplx X)) :
    ofLp (complexUnitizationAlg a).re = ⟨(ofLp a).fst.re, (ofLp a).snd.re⟩ := by
  change ofLp (((ofLp a).fst • (1 : ComplexifiedUnitization X) +
    Cplx.map (includeIdeal ℝ (I:=X)) (ofLp a).snd).re) = _
  rw [Cplx.add_re,Cplx.smul_re,Cplx.one_re,Cplx.one_im,smul_zero,sub_zero,Cplx.map_re]
  apply Unitization.ext
  · simp [unitization_ofLp_one]
    exact scalarQuotient_includeIdeal ℝ (I:=X) (ofLp a).snd.re
  · simp [unitization_ofLp_one]

theorem complexUnitizationAlg_im (a : BanachUnitization ℂ (Cplx X)) :
    ofLp (complexUnitizationAlg a).im = ⟨(ofLp a).fst.im, (ofLp a).snd.im⟩ := by
  change ofLp (((ofLp a).fst • (1 : ComplexifiedUnitization X) +
    Cplx.map (includeIdeal ℝ (I:=X)) (ofLp a).snd).im) = _
  rw [Cplx.add_im,Cplx.smul_im,Cplx.one_re,Cplx.one_im,smul_zero,zero_add,Cplx.map_im]
  apply Unitization.ext
  · simp [unitization_ofLp_one]
    exact scalarQuotient_includeIdeal ℝ (I:=X) (ofLp a).snd.im
  · simp [unitization_ofLp_one]

def complexUnitizationInv (a : ComplexifiedUnitization X) :
    BanachUnitization ℂ (Cplx X) :=
  toLp 1 ⟨⟨(ofLp a.re).fst,(ofLp a.im).fst⟩,⟨(ofLp a.re).snd,(ofLp a.im).snd⟩⟩

theorem complexUnitization_left : Function.LeftInverse
    (complexUnitizationInv (X:=X)) complexUnitizationAlg := by
  intro a
  apply ofLp_injective 1
  change (⟨⟨(ofLp (complexUnitizationAlg a).re).fst,(ofLp (complexUnitizationAlg a).im).fst⟩,
    ⟨(ofLp (complexUnitizationAlg a).re).snd,(ofLp (complexUnitizationAlg a).im).snd⟩⟩ :
    Unitization ℂ (Cplx X)) = _
  rw [complexUnitizationAlg_re,complexUnitizationAlg_im]

theorem complexUnitization_right : Function.RightInverse
    (complexUnitizationInv (X:=X)) complexUnitizationAlg := by
  intro a
  apply Cplx.ext <;> apply ofLp_injective 1
  · rw [complexUnitizationAlg_re]
    rfl
  · rw [complexUnitizationAlg_im]
    rfl

theorem continuous_complexUnitizationAlg : Continuous (complexUnitizationAlg (X:=X)) := by
  have hu : Continuous (fun a : BanachUnitization ℂ (Cplx X) => (ofLp a).fst) :=
    (unitizationCoordinates (𝕜:=ℂ) (Cplx X)).continuous.fst
  have hv : Continuous (fun a : BanachUnitization ℂ (Cplx X) => (ofLp a).snd) :=
    (unitizationCoordinates (𝕜:=ℂ) (Cplx X)).continuous.snd
  have hi := Cplx.continuous_map (includeIdeal ℝ (I:=X))
    ((AddMonoidHomClass.isometry_of_norm (includeIdeal ℝ (I:=X)) (includeIdeal_norm ℝ)).continuous)
  change Continuous fun a : BanachUnitization ℂ (Cplx X) =>
    algebraMap ℂ (ComplexifiedUnitization X) (ofLp a).fst + Cplx.map (includeIdeal ℝ (I:=X)) (ofLp a).snd
  exact ((continuous_algebraMap ℂ _).comp hu).add (hi.comp hv)

theorem continuous_complexUnitizationInv : Continuous (complexUnitizationInv (X:=X)) := by
  apply (unitizationCoordinates (𝕜:=ℂ) (Cplx X)).isEmbedding.continuous_iff.mpr
  have hr := (unitizationCoordinates (𝕜:=ℝ) X).continuous.comp (Cplx.continuous_re (E:=BanachUnitization ℝ X))
  have hi := (unitizationCoordinates (𝕜:=ℝ) X).continuous.comp (Cplx.continuous_im (E:=BanachUnitization ℝ X))
  change Continuous fun a : ComplexifiedUnitization X =>
    ((⟨(ofLp a.re).fst,(ofLp a.im).fst⟩ : ℂ),(⟨(ofLp a.re).snd,(ofLp a.im).snd⟩ : Cplx X))
  exact (Complex.equivRealProdCLM.symm.continuous.comp (hr.fst.prodMk hi.fst)).prodMk (Cplx.continuous_mk hr.snd hi.snd)

def complexUnitizationEquiv : BanachUnitization ℂ (Cplx X) ≃ₐ[ℂ] ComplexifiedUnitization X :=
  AlgEquiv.ofBijective complexUnitizationAlg ⟨complexUnitization_left.injective,complexUnitization_right.surjective⟩

def complexUnitizationForward : BanachUnitization ℂ (Cplx X) →A[ℂ] ComplexifiedUnitization X :=
  ⟨complexUnitizationAlg, continuous_complexUnitizationAlg⟩

def complexUnitizationBackward : ComplexifiedUnitization X →A[ℂ] BanachUnitization ℂ (Cplx X) :=
  ⟨complexUnitizationEquiv.symm.toAlgHom, by
    have h : ((complexUnitizationEquiv (X:=X)).symm : ComplexifiedUnitization X → BanachUnitization ℂ (Cplx X)) = complexUnitizationInv := by
      funext a
      apply (complexUnitizationEquiv (X:=X)).injective
      rw [AlgEquiv.apply_symm_apply]
      exact (complexUnitization_right a).symm
    change Continuous ((complexUnitizationEquiv (X:=X)).symm : ComplexifiedUnitization X → BanachUnitization ℂ (Cplx X))
    rw [h]
    exact continuous_complexUnitizationInv⟩

def complexifiedAugmentation : ComplexifiedUnitization X →A[ℂ] ℂ :=
  (scalarQuotient ℂ (I:=Cplx X)).comp complexUnitizationBackward

theorem complexifiedAugmentation_apply (a : ComplexifiedUnitization X) :
    complexifiedAugmentation a = ⟨(ofLp a.re).fst,(ofLp a.im).fst⟩ := by
  change scalarQuotient ℂ (complexUnitizationEquiv.symm a) = _
  have h : complexUnitizationEquiv.symm a = complexUnitizationInv a := by
    apply (complexUnitizationEquiv (X:=X)).injective
    rw [AlgEquiv.apply_symm_apply]
    exact (complexUnitization_right a).symm
  rw [h]
  rfl

private theorem stablyNull_map {D E : Type*} [NormedRing D] [NormedRing E]
    [NormedAlgebra ℂ D] [NormedAlgebra ℂ E]
    {ι N : Type} [Fintype ι] [DecidableEq ι]
    (f : D →A[ℂ] E) (p : Cubes D ι N) (hp : StablyNull p) : StablyNull (onCubes f p) := by
  obtain ⟨n,hn⟩ := hp
  have he : onCubes f (Cubes.right (Fin n) p) = Cubes.right (Fin n) (onCubes f p) := by
    apply GenLoop.ext
    intro x
    change onProj f (blockSum (p x) (reference _ (Fin n))) = _
    rw [onBlockSum,onProj_ref]
    rfl
  have hh := post_congr (onProj f) (onProj_continuous f) (onProj_ref f) hn
  change GenLoop.Homotopic (onCubes f (Cubes.right (Fin n) p))
    (onCubes f GenLoop.const) at hh
  have hc : onCubes f (GenLoop.const : Cubes D (ι⊕Fin n) N) = GenLoop.const :=
    GenLoop.ext _ _ fun _ => onProj_ref _
  rw [he,hc] at hh
  exact ⟨n,hh⟩

private def complexUnitizationPullback {ι N : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (ComplexifiedUnitization X) ι N) : Cubes (BanachUnitization ℂ (Cplx X)) ι N :=
  onCubes complexUnitizationBackward p

private theorem complexUnitizationPullback_normalized {ι N : Type} [Fintype ι] [DecidableEq ι]
    {p : Cubes (ComplexifiedUnitization X) ι N} (hp : IsNormalized complexifiedAugmentation p) :
    IsNormalized (scalarQuotient ℂ (I := Cplx X)) (complexUnitizationPullback p) := by
  intro t
  exact hp t

private theorem complexUnitization_roundTrip {ι N : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (ComplexifiedUnitization X) ι N) :
    onCubes (complexUnitizationForward (X := X)) (complexUnitizationPullback p) = p := by
  apply GenLoop.ext
  intro x
  apply Subtype.ext
  exact Matrix.ext fun i j => (complexUnitizationEquiv (X := X)).apply_symm_apply ((p x).val i j)

set_option Elab.async false in
private theorem stablyNull_of_complexUnitizationPullback {ι N : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (ComplexifiedUnitization X) ι N) (h : StablyNull (complexUnitizationPullback p)) :
    StablyNull p := by
  let q := complexUnitizationPullback p
  let f := complexUnitizationForward (X := X)
  have hmap := stablyNull_map (D := BanachUnitization ℂ (Cplx X))
    (E := ComplexifiedUnitization X) (ι := ι) (N := N) f q h
  exact (complexUnitization_roundTrip p) ▸ hmap

set_option Elab.async false in
theorem normalized_cplxUnit_stablyNull [CompleteSpace X]
    {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]
    (h : ∀ j, Subsingleton (NonUnitalK ℂ (I := Cplx X) j))
    (p : Cubes (ComplexifiedUnitization X) ι N)
    (hp : IsNormalized complexifiedAugmentation p) : StablyNull p := by
  let q := complexUnitizationPullback p
  have hq : IsNormalized (scalarQuotient ℂ (I := Cplx X)) q :=
    complexUnitizationPullback_normalized hp
  have hnull := normalized_unitized_stablyNull (D := Cplx X) (ι := ι) (N := N) h q hq
  exact stablyNull_of_complexUnitizationPullback (ι := ι) (N := N) p hnull

def complexifiedScalarSection : ℂ →A[ℂ] ComplexifiedUnitization X :=
  complexUnitizationForward.comp (scalarSection ℂ (I:=Cplx X))

theorem complexifiedAugmentation_section :
    (complexifiedAugmentation (X:=X)).comp complexifiedScalarSection = ContinuousAlgHom.id ℂ ℂ := by
  apply ContinuousAlgHom.ext
  intro z
  change scalarQuotient ℂ ((complexUnitizationEquiv (X:=X)).symm
    (complexUnitizationEquiv (scalarSection ℂ z))) = z
  rw [AlgEquiv.symm_apply_apply]
  rfl

open scoped unitInterval

theorem normalized_cplxUnit_homotopy [CompleteSpace X]
    {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]
    (h : ∀ j, Subsingleton (NonUnitalK ℂ («I»:=Cplx X) j))
    (p : Cubes (ComplexifiedUnitization X) ι N)
    (hp : IsNormalized complexifiedAugmentation p) :
    ∃ n : ℕ, ∃ H : I×(N→I) → Proj (ComplexifiedUnitization X) ((ι⊕Fin n)⊕(ι⊕Fin n)),
      Continuous H ∧
      (∀ z, onProj complexifiedAugmentation (H z) = reference ℂ ((ι⊕Fin n)⊕(ι⊕Fin n))) ∧
      (∀ x, H (0,x) = Cubes.right (ι⊕Fin n) (Cubes.right (Fin n) p) x) ∧
      (∀ x, H (1,x) = reference _ ((ι⊕Fin n)⊕(ι⊕Fin n))) ∧
      (∀ t x, x ∈ Cube.boundary N → H (t,x) = reference _ ((ι⊕Fin n)⊕(ι⊕Fin n))) := by
  obtain ⟨n,hn⟩ := normalized_cplxUnit_stablyNull h p hp
  let q := complexifiedAugmentation (X:=X)
  let s := complexifiedScalarSection (X:=X)
  have hqs := complexifiedAugmentation_section (X:=X)
  obtain ⟨H,hc,hnorm,h0,h1,hb⟩ := homotopic_normalizeCube q s hqs hn
  have hp' := normalized_right q (Fin n) hp
  have hconst : IsNormalized q (GenLoop.const : Cubes (ComplexifiedUnitization X) (ι⊕Fin n) N) :=
    fun _ => onProj_ref _
  rw [normalizeCube_eq_right q s hqs hp'] at h0
  rw [normalizeCube_eq_right q s hqs hconst] at h1
  refine ⟨n,H,hc,hnorm,h0,?_,hb⟩
  intro x
  rw [h1]
  exact blockSum_ref

end Bost.KTheory
