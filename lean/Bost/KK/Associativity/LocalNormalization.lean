module

public import Bost.KK.Associativity.LocalNegativePart
public import Bost.KK.Associativity.PositiveSign
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Bost.Analytic.KasparovProductCalkin

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open CStarAlgebra
open scoped Ring CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

def positiveCutoff (h : D) (d : ℝ) : D :=
  CFC.sqrt (h*h+(h*h-d • (1 : D))⁻)

def normalizeCutoff (h : D) (d : ℝ) : D :=
  (positiveCutoff h d)⁻¹ʳ*h

omit [PartialOrder D] [StarOrderedRing D] in
private theorem commute_inverse {a b : D} (ha : IsUnit a) (h : Commute a b) : Commute a⁻¹ʳ b := by
  change a⁻¹ʳ*b=b*a⁻¹ʳ
  calc
    _ = a⁻¹ʳ*(b*a)*a⁻¹ʳ := by rw [mul_assoc a⁻¹ʳ (b*a), Ring.mul_inverse_cancel_right _ _ ha]
    _ = a⁻¹ʳ*(a*b)*a⁻¹ʳ := by rw [h.eq]
    _ = _ := by rw [Ring.inverse_mul_cancel_left _ _ ha]

theorem positiveCutoff_lower {h : D} (hh : IsSelfAdjoint h) {d : ℝ} (hd : 0<d) :
    (Real.sqrt d) • (1 : D) ≤ positiveCutoff h d := by
  let X := h*h-d • (1:D)
  have hX : IsSelfAdjoint X := by
    change star (h*h-d • (1:D)) = _
    rw [star_sub,star_mul,hh.star_eq,star_smul,star_trivial,star_one]
  have hLower : d • (1:D) ≤ h*h+X⁻ := by
    have hEq : h*h+X⁻=d • (1:D)+X⁺ := by
      have he := CFC.posPart_sub_negPart X hX
      calc
        _ = d • (1:D)+(X+X⁻) := by dsimp only [X]; abel
        _ = _ := congrArg (d • (1:D) + ·) ((congrArg (·+X⁻) he.symm).trans (sub_add_cancel _ _))
    rw [hEq]
    exact le_add_of_nonneg_right (CFC.posPart_nonneg X)
  have h := CFC.monotone_sqrt hLower
  have he : CFC.sqrt (d • (1 : D))=(Real.sqrt d) • (1:D) := by
    have hD : 0≤d • (1:D) := smul_nonneg hd.le zero_le_one
    rw [CFC.sqrt_eq_real_sqrt _ hD,cfcₙ_eq_cfc (hf0 := by simp),
      ← Algebra.algebraMap_eq_smul_one,cfc_algebraMap,Algebra.algebraMap_eq_smul_one]
  rwa [he] at h

theorem positiveCutoff_commute (h : D) (d : ℝ) {p : D} (hp : Commute p h) :
    Commute p (positiveCutoff h d) := by
  let X := h*h-d • (1:D)
  have hX : Commute p X := (hp.mul_right hp).sub_right (by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commute_algebraMap_left d p).symm)
  have hN : Commute p X⁻ := by
    rw [CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
    exact (hX.symm.cfc_real _).symm
  let R := h*h+X⁻
  have hR : Commute p R := (hp.mul_right hp).add_right hN
  change Commute p (CFC.sqrt R)
  by_cases hRpos : 0≤R
  · rw [CFC.sqrt_eq_real_sqrt _ hRpos,cfcₙ_eq_cfc (hf0 := by simp)]
    exact (hR.symm.cfc_real _).symm
  · rw [CFC.sqrt_of_not_nonneg hRpos]; exact Commute.zero_right _

theorem positiveCutoff_isUnit {h : D} (hh : IsSelfAdjoint h) {d : ℝ} (hd : 0<d) :
    IsUnit (positiveCutoff h d) := by
  let s := Real.sqrt d
  have hs : 0<s := Real.sqrt_pos.mpr hd
  have h := positiveCutoff_lower hh hd
  rw [← Algebra.algebraMap_eq_smul_one] at h
  exact CStarAlgebra.isUnit_of_le _ h ⟨by
    rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg hs.le zero_le_one,
      (isUnit_iff_ne_zero.mpr hs.ne').map _⟩

theorem normalizeCutoff_selfAdjoint {h : D} (hh : IsSelfAdjoint h) (d : ℝ) :
    IsSelfAdjoint (normalizeCutoff h d) := by
  let A := positiveCutoff h d
  have hA : IsSelfAdjoint A := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hC := positiveCutoff_commute h d (Commute.refl h)
  have hC' : Commute h A⁻¹ʳ := by
    by_cases hAu : IsUnit A
    · exact (commute_inverse hAu hC.symm).symm
    · rw [Ring.inverse_non_unit _ hAu]; exact Commute.zero_right _
  change star (A⁻¹ʳ*h)=A⁻¹ʳ*h
  rw [star_mul,hh.star_eq,← Ring.inverse_star,hA.star_eq,hC'.eq]

theorem normalizeCutoff_sq_local {h p : D} (hh : IsSelfAdjoint h) {d : ℝ} (hd : 0<d)
    (hp : Commute p h) (hLower : d • (p*star p) ≤ p*(h*h)*star p) :
    p*(normalizeCutoff h d*normalizeCutoff h d)=p := by
  let X := h*h-d • (1:D)
  let R := h*h+X⁻
  let A := positiveCutoff h d
  let S := normalizeCutoff h d
  have hX : IsSelfAdjoint X := by
    change star (h*h-d • (1:D)) = _
    rw [star_sub,star_mul,hh.star_eq,star_smul,star_trivial,star_one]
  have hXC : Commute p X := (hp.mul_right hp).sub_right (by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commute_algebraMap_left d p).symm)
  have hXPos : 0≤p*X*star p := by
    change 0≤p*(h*h-d • (1:D))*star p
    rw [mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc]
    exact sub_nonneg.mpr hLower
  have hX0 : p*X⁻=0 := negPart_annihilates_of_local_nonneg X p hX hXC hXPos
  have hR : p*R=p*(h*h) := by rw [show R=h*h+X⁻ from rfl,mul_add,hX0,add_zero]
  have hRpos : 0≤R := add_nonneg (by simpa only [hh.star_eq] using star_mul_self_nonneg h) (CFC.negPart_nonneg X)
  have hAsq : A*A=R := CFC.sqrt_mul_sqrt_self R hRpos
  have hAUnit : IsUnit A := positiveCutoff_isUnit hh hd
  have hC := (commute_inverse hAUnit (positiveCutoff_commute h d (Commute.refl h)).symm).symm
  have hP := (commute_inverse hAUnit (positiveCutoff_commute h d hp).symm).symm
  have hP' : p*A⁻¹ʳ*A⁻¹ʳ=(A⁻¹ʳ*A⁻¹ʳ)*p := by rw [hP.eq,mul_assoc,hP.eq,← mul_assoc]
  change p*(S*S)=p
  calc
    _ = p*(A⁻¹ʳ*(h*A⁻¹ʳ)*h) := by dsimp only [S,normalizeCutoff,A]; noncomm_ring
    _ = (p*A⁻¹ʳ*A⁻¹ʳ)*(h*h) := by rw [hC.eq]; noncomm_ring
    _ = (A⁻¹ʳ*A⁻¹ʳ)*(p*R) := by rw [hP',mul_assoc,← hR]
    _ = (p*A⁻¹ʳ*A⁻¹ʳ)*R := by rw [hP']; simp only [mul_assoc]
    _ = p*(A⁻¹ʳ*(A⁻¹ʳ*(A*A))) := by rw [hAsq]; noncomm_ring
    _ = _ := by rw [Ring.inverse_mul_cancel_left _ _ hAUnit,Ring.inverse_mul_cancel _ hAUnit,mul_one]

theorem normalizeCutoff_anticommutator_nonneg {h p x : D} (hh : IsSelfAdjoint h) (hx : IsSelfAdjoint x)
    {d : ℝ} (hd : 0<d) (hp : Commute p h)
    (hLower : d • (p*star p) ≤ p*(h*h)*star p) (hAnti : 0≤p*(h*x+x*h)*star p) :
    0≤p*(normalizeCutoff h d*x+x*normalizeCutoff h d)*star p := by
  let A := positiveCutoff h d
  let S := normalizeCutoff h d
  have hu : IsUnit A := positiveCutoff_isUnit hh hd
  have hS : IsSelfAdjoint S := normalizeCutoff_selfAdjoint hh d
  have hPS : Commute p S := ((commute_inverse hu (positiveCutoff_commute h d hp).symm).symm).mul_right hp
  have hAS : Commute A S := ((commute_inverse hu (Commute.refl A)).symm).mul_right
    (positiveCutoff_commute h d (Commute.refl h)).symm
  have hH : A*S=h := Ring.mul_inverse_cancel_left _ _ hu
  change 0≤p*(S*x+x*S)*star p
  apply localized_sign_anticommutator_nonneg A S x p (Real.sqrt d) (Real.sqrt_pos.mpr hd)
    (positiveCutoff_lower hh hd) hS hx (normalizeCutoff_sq_local hh hd hp hLower)
    hAS.symm hPS.symm (positiveCutoff_commute h d hp).symm
  rwa [hH]

theorem continuous_positiveCutoff {X : Type*} [TopologicalSpace X] (H : X → D)
    (hH : Continuous H) (hSA : ∀ x, IsSelfAdjoint (H x)) (d : ℝ) (_hd : 0<d) :
    Continuous fun x => positiveCutoff (H x) d := by
  let V (x : X) := H x*H x-d • (1:D)
  have hV : Continuous V := (hH.mul hH).sub continuous_const
  have hV' (x : X) : IsSelfAdjoint (V x) := by
    change star (H x*H x-d • (1:D))=_
    rw [star_sub,star_mul,(hSA x).star_eq,star_smul,star_trivial,star_one]
  have hN : Continuous fun x => (V x)⁻ := by
    have h := ((CFC.continuous_abs.comp hV).sub hV).const_smul (1/2 : ℝ)
    apply h.congr
    intro x
    change (1/2 : ℝ) • (CFC.abs (V x)-V x) = _
    rw [CFC.abs_sub_self _ (hV' x),two_nsmul,smul_add,← add_smul]
    norm_num
  apply (CFC.continuousOn_sqrt (A := D)).comp_continuous ((hH.mul hH).add hN)
  intro x
  change 0 ≤ H x*H x+(V x)⁻
  exact add_nonneg (by simpa only [(hSA x).star_eq] using star_mul_self_nonneg (H x)) (CFC.negPart_nonneg _)

theorem continuous_normalizeCutoff {X : Type*} [TopologicalSpace X] (H : X → D)
    (hH : Continuous H) (hSA : ∀ x, IsSelfAdjoint (H x)) (d : ℝ) (hd : 0<d) :
    Continuous fun x => normalizeCutoff (H x) d := by
  let A (x : X) := positiveCutoff (H x) d
  have hA : Continuous A := continuous_positiveCutoff H hH hSA d hd
  have hAI : Continuous fun x => (A x)⁻¹ʳ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hU : IsUnit (A x) := positiveCutoff_isUnit (hSA x) hd
    obtain ⟨u,hu⟩ := hU
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.comp hA.continuousAt
  exact hAI.mul hH

theorem map_normalizeCutoff {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (φ : D →⋆ₐ[ℂ] R) (h : D) (hh : IsSelfAdjoint h) (d : ℝ) (hd : 0<d) :
    φ (normalizeCutoff h d)=normalizeCutoff (φ h) d := by
  let X := h*h-d • (1:D)
  let A := positiveCutoff h d
  have hX : IsSelfAdjoint X := by
    change star (h*h-d • (1:D))=_
    rw [star_sub,star_mul,hh.star_eq,star_smul,star_trivial,star_one]
  have hXImage : φ X=φ h*φ h-d • (1:R) := by
    have he : φ (d • (1:D))=d • (1:R) := by
      rw [show φ (d • (1:D))=(φ.restrictScalars ℝ) (d • (1:D)) from rfl,map_smul,map_one]
    change φ (h*h-d • (1:D))=_
    rw [map_sub,map_mul,he]
  have hN : φ X⁻=(φ X)⁻ := by
    rw [CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp),CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
    exact φ.map_cfc _ X (ha := hX) (hφa := hX.map φ)
  have hA : φ A=positiveCutoff (φ h) d := by
    change φ (CFC.sqrt (h*h+X⁻))=_
    have hP : 0 ≤ h*h+X⁻ := add_nonneg (by simpa only [hh.star_eq] using star_mul_self_nonneg h) (CFC.negPart_nonneg X)
    rw [Bost.Analytic.starAlgHom_map_sqrt φ hP,map_add,map_mul,hN,hXImage]
    rfl
  change φ (A⁻¹ʳ*h)=(positiveCutoff (φ h) d)⁻¹ʳ*φ h
  have hU : IsUnit A := positiveCutoff_isUnit hh hd
  rw [map_mul,hU.map_ringInverse φ,hA]

theorem normalizeCutoff_eq_on_column (h x : D) (hh : IsSelfAdjoint h) {d : ℝ}
    (hd : 0<d) (hd₁ : d<1) (hx : (h*h)*x=x) :
    normalizeCutoff h d*x=h*x := by
  let X := h*h-d • (1:D)
  let N := X⁻
  let A := positiveCutoff h d
  let k := (1-d : ℝ)
  have hk : 0<k := sub_pos.mpr hd₁
  have hX : IsSelfAdjoint X := by
    change star (h*h-d • (1:D))=_
    rw [star_sub,star_mul,hh.star_eq,star_smul,star_trivial,star_one]
  have hᵪ : X*x=k • x := by
    dsimp only [X,k]
    rw [sub_mul,smul_mul_assoc,one_mul,hx,sub_smul,one_smul]
  have hNX : N*X=-(N*N) := by
    have he := CFC.posPart_sub_negPart X hX
    rw [← he,mul_sub,show N*X⁺=0 from CFC.negPart_mul_posPart X,zero_sub]
  have hNpos : 0≤N := CFC.negPart_nonneg X
  let V := N+k • (1:D)
  have hVUnit : IsUnit V := by
    have hV : k • (1:D) ≤ V := le_add_of_nonneg_left hNpos
    rw [← Algebra.algebraMap_eq_smul_one] at hV
    exact CStarAlgebra.isUnit_of_le _ hV ⟨by
      rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg hk.le zero_le_one,
        (isUnit_iff_ne_zero.mpr hk.ne').map _⟩
  have hVx : V*(N*x)=0 := by
    have he := congrArg (N*·) hᵪ
    rw [← mul_assoc,hNX,mul_smul_comm] at he
    change (N+k • (1:D))*(N*x)=0
    rw [add_mul,smul_mul_assoc,one_mul,← he,neg_mul,mul_assoc,add_neg_cancel]
  have hNx : N*x=0 := by
    calc
      _ = V⁻¹ʳ * (V*(N*x)) := (Ring.inverse_mul_cancel_left _ _ hVUnit).symm
      _ = _ := by rw [hVx,mul_zero]
  have hR : 0≤h*h+N := add_nonneg (by simpa only [hh.star_eq] using star_mul_self_nonneg h) hNpos
  have hA₂ : A*A=h*h+N := CFC.sqrt_mul_sqrt_self _ hR
  have hA₂x : (A*A)*x=x := by rw [hA₂,add_mul,hx,hNx,add_zero]
  have hApos : 0≤A := CFC.sqrt_nonneg _
  have hAplus : IsUnit (A+1) :=
    CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_left hApos) ⟨zero_le_one,isUnit_one⟩
  have hAx : A*x=x := by
    have he : (A+1)*(A*x-x)=0 := by
      rw [mul_sub,add_mul,add_mul,one_mul,one_mul,← mul_assoc,hA₂x]
      abel
    exact sub_eq_zero.mp (by
      calc
        A*x-x = (A+1)⁻¹ʳ * ((A+1)*(A*x-x)) := (Ring.inverse_mul_cancel_left _ _ hAplus).symm
        _ = 0 := by rw [he,mul_zero])
  have hAu : IsUnit A := positiveCutoff_isUnit hh hd
  have hAi : A⁻¹ʳ*x=x := by rw [← hAx,Ring.inverse_mul_cancel_left _ _ hAu,hAx]
  have hC := (commute_inverse hAu (positiveCutoff_commute h d (Commute.refl h)).symm).symm
  change (A⁻¹ʳ*h)*x=h*x
  rw [← hC.eq,mul_assoc,hAi]

end Bost.KK.Associativity
