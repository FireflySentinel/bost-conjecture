module

public import Bost.Analytic.FredholmClutchProjection
public import Bost.Analytic.Unitization
public import Bost.TopK.Relative

@[expose] public section

noncomputable section
open Matrix Bost.Spec Bost.TopK

namespace Bost.Analytic

variable {R U : Type*} [Ring R] [Ring U]

abbrev cornerBlock (p : R) : Matrix (Fin 2) (Fin 2) R := !![p, 0; 0, 0]

theorem cornerBlock_idem {p : R} (hp : p * p = p) : cornerBlock p * cornerBlock p = cornerBlock p := by
  rw [Matrix.mul_fin_two]
  congr! <;> simp [hp]

def fredholmCornerTransport (p a b : R) : Matrix (Fin 2) (Fin 2) R :=
  wMat a b * cornerBlock p * wInv a b

theorem fredholmCornerTransport_idem {p : R} (hp : p * p = p) (a b : R) :
    fredholmCornerTransport p a b * fredholmCornerTransport p a b = fredholmCornerTransport p a b := by
  calc
    _ = wMat a b * cornerBlock p * (wInv a b * wMat a b) * cornerBlock p * wInv a b := by
      simp only [fredholmCornerTransport, Matrix.mul_assoc]
    _ = _ := by rw [wInv_mul_wMat, Matrix.mul_one, Matrix.mul_assoc (wMat a b), cornerBlock_idem hp, fredholmCornerTransport]

private theorem wMat_explicit (a b : R) :
    wMat a b = !![a + a - a * b * a, a * b - 1; 1 - b * a, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_fin_two] <;> noncomm_ring

private theorem wInv_explicit (a b : R) :
    wInv a b = !![b, 1 - b * a; a * b - 1, a + a - a * b * a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wInv, Matrix.mul_fin_two] <;> noncomm_ring

theorem fredholmCornerTransport_inverse {p q a b : R} (hp : p * p = p)
    (ha : a * p = a) (hab : a * b = q) (hba : b * a = p) :
    fredholmCornerTransport p a b = cornerBlock q := by
  have hw : a * b * a = a := by rw [mul_assoc, hba, ha]
  have hp' : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have ha' : a * (1 - p) = 0 := by rw [mul_sub, mul_one, ha, sub_self]
  rw [fredholmCornerTransport, wMat_explicit, wInv_explicit, hw, hab, hba]
  simp only [add_sub_cancel_right, Matrix.mul_fin_two, mul_zero, zero_mul, add_zero, ha, hp', ha', hab, cornerBlock]

private theorem map_cornerBlock (f : R →+* U) (p : R) : f.mapMatrix (cornerBlock p) = cornerBlock (f p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerBlock, RingHom.mapMatrix_apply]

private theorem map_fredholmCornerTransport (f : R →+* U) (p a b : R) :
    f.mapMatrix (fredholmCornerTransport p a b) = fredholmCornerTransport (f p) (f a) (f b) := by
  simp only [fredholmCornerTransport, map_mul, map_cornerBlock]
  rw [wMat_explicit, wMat_explicit, wInv_explicit, wInv_explicit]
  congr 2 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply])

private theorem map_fromBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →+* U) (a b c d : Matrix ι ι R) :
    f.mapMatrix (fromBlocks a b c d) =
      fromBlocks (f.mapMatrix a) (f.mapMatrix b) (f.mapMatrix c) (f.mapMatrix d) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

private theorem map_difference {ι : Type} [Fintype ι] [DecidableEq ι] (f : R →+* U) (a b : Matrix ι ι R) :
    f.mapMatrix (difference a b) = difference (f.mapMatrix a) (f.mapMatrix b) := by
  simp only [difference, turn, upper, lower, map_mul, map_sub, map_neg, map_fromBlocks, map_zero, map_one]

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R] (J : Ideal R) [J.IsTwoSided]

def NormalizedIdealProjection.IsReference {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : NormalizedIdealProjection J (base ι 𝕜)) : Prop :=
  p.val = (reference (Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) J)) ι).val

theorem cornerDifference_mem {p q a b : R} (hp : p * p = p) (hq : q * q = q) (ha : a * p = a)
    (hab : a * b - q ∈ J) (hba : b * a - p ∈ J) (i j : Fin 2 ⊕ Fin 2) :
    difference (fredholmCornerTransport p a b) (cornerBlock q) i j -
      algebraMap 𝕜 R (base (Fin 2) 𝕜 i j) ∈ J := by
  let f := Ideal.Quotient.mk J
  have h₁ : f a * f b = f q := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hab
    simpa only [map_sub, map_mul, sub_eq_zero] using h
  have h₂ : f b * f a = f p := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hba
    simpa only [map_sub, map_mul, sub_eq_zero] using h
  have hp' : f p * f p = f p := (map_mul f p p).symm.trans (congrArg f hp)
  have hq' : f q * f q = f q := (map_mul f q q).symm.trans (congrArg f hq)
  have ha' : f a * f p = f a := (map_mul f a p).symm.trans (congrArg f ha)
  have hD : f.mapMatrix (difference (fredholmCornerTransport p a b) (cornerBlock q)) = base (Fin 2) (R ⧸ J) := by
    rw [map_difference, map_fredholmCornerTransport, map_cornerBlock, fredholmCornerTransport_inverse hp' ha' h₁ h₂,
      difference_self (cornerBlock_idem hq')]
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  rw [map_sub]
  apply sub_eq_zero.mpr
  have he : f (algebraMap 𝕜 R (base (Fin 2) 𝕜 i j)) = base (Fin 2) (R ⧸ J) i j := by
    rcases i with i | i <;> rcases j with j | j <;> simp [base, Matrix.one_apply]
  exact (congrArg (fun m : Matrix _ _ _ => m i j) hD).trans he.symm

def fredholmCornerProjection {p q a b : R} (hp : p * p = p) (hq : q * q = q) (ha : a * p = a)
    (hab : a * b - q ∈ J) (hba : b * a - p ∈ J) : NormalizedIdealProjection J (base (Fin 2) 𝕜) := by
  let d := difference (fredholmCornerTransport p a b) (cornerBlock q)
  have h := cornerDifference_mem (𝕜 := 𝕜) J hp hq ha hab hba
  exact ⟨normalizedIdealMatrix J d (base (Fin 2) 𝕜) h,
    normalizedIdealMatrix_idem J d (base (Fin 2) 𝕜) h
      (difference_idem (fredholmCornerTransport_idem hp a b) (cornerBlock_idem hq))
      (reference 𝕜 (Fin 2)).property,
    normalizedIdealMatrix_scalar J d (base (Fin 2) 𝕜) h⟩

theorem fredholmCornerProjection_eq_reference {p q a b : R} (hp : p * p = p) (hq : q * q = q)
    (ha : a * p = a) (hab : a * b - q ∈ J) (hba : b * a - p ∈ J)
    (hab' : a * b = q) (hba' : b * a = p) :
    (fredholmCornerProjection (𝕜 := 𝕜) J hp hq ha hab hba).val =
      (reference (Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) J)) (Fin 2)).val := by
  have hD : difference (fredholmCornerTransport p a b) (cornerBlock q) = base (Fin 2) R := by
    rw [fredholmCornerTransport_inverse hp ha hab' hba', difference_self (cornerBlock_idem hq)]
  apply Matrix.ext
  intro i j
  apply Unitization.ext
  · change base (Fin 2) 𝕜 i j = ((base (Fin 2) (Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) J))) i j).fst
    rcases i with i | i <;> rcases j with j | j <;> simp [base, Matrix.one_apply]
    split <;> rfl
  · apply Subtype.ext
    change difference (fredholmCornerTransport p a b) (cornerBlock q) i j -
      algebraMap 𝕜 R (base (Fin 2) 𝕜 i j) =
        (((base (Fin 2) (Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) J))) i j).snd : R)
    rw [hD]
    rcases i with i | i <;> rcases j with j | j <;> simp [base, Matrix.one_apply]
    split <;> simp

theorem corner_idem {e u : R} (he : e * e = e) (hu : u * u = u) (heu : e * u = u * e) :
    (u * e) * (u * e) = u * e := by
  calc
    _ = u * (e * u) * e := by noncomm_ring
    _ = (u * u) * (e * e) := by rw [heu]; noncomm_ring
    _ = _ := by rw [hu, he]

def gradedFredholmCornerProjection (e T u v : R) (he : e * e = e) (hu : u * u = u) (hv : v * v = v)
    (heu : e * u = u * e) (hev : e * v = v * e) (huT : u * T = T * v) (hvT : v * T = T * u)
    (hcomm : e * T - T * e ∈ J) (hsq : (T * T - 1) * e ∈ J) :
    NormalizedIdealProjection J (base (Fin 2) 𝕜) := by
  let p := u * e
  let q := v * e
  let a := q * T * p
  let b := p * T * q
  have hp : p * p = p := corner_idem he hu heu
  have hq : q * q = q := corner_idem he hv hev
  have ha : a * p = a := by change (q*T*p)*p = q*T*p; rw [mul_assoc (q*T), hp]
  let f := Ideal.Quotient.mk J
  have hcomm' : f e * f T = f T * f e := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hcomm
    simpa only [map_sub, map_mul, sub_eq_zero] using h
  have hsq' : f T * f T * f e = f e := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hsq
    simpa only [map_sub, map_mul, map_one, sub_mul, one_mul, sub_eq_zero] using h
  have huT' : f u * f T = f T * f v := by simpa only [map_mul] using congrArg f huT
  have hvT' : f v * f T = f T * f u := by simpa only [map_mul] using congrArg f hvT
  have hfT (s t : R) (hm : f s * f T = f T * f t) : f (s * e) * f T = f T * f (t * e) := by
    simp only [map_mul]
    calc
      _ = f s * (f e * f T) := by noncomm_ring
      _ = (f s * f T) * f e := by rw [hcomm']; noncomm_ring
      _ = _ := by rw [hm]; noncomm_ring
  have hfp : f p * f p = f p := (map_mul f p p).symm.trans (congrArg f hp)
  have hfq : f q * f q = f q := (map_mul f q q).symm.trans (congrArg f hq)
  have hfa : f a = f T * f p := by
    change f (q * T * p) = _
    rw [map_mul, map_mul, hfT v u hvT', mul_assoc, hfp]
  have hfb : f b = f T * f q := by
    change f (p * T * q) = _
    rw [map_mul, map_mul, hfT u v huT', mul_assoc, hfq]
  have hsq'' (s : R) (hs : e * s = s * e) : f T * f T * f (s * e) = f (s * e) := by
    calc
      _ = (f T * f T * f e) * f s := by rw [← hs, map_mul]; noncomm_ring
      _ = _ := by rw [hsq', ← map_mul, hs]
  have hmul : f a * f b = f q := by
    rw [hfa, hfb]
    calc
      _ = f T * (f p * f T) * f q := by noncomm_ring
      _ = (f T * f T) * (f q * f q) := by rw [hfT u v huT']; noncomm_ring
      _ = _ := by rw [hfq, hsq'' v hev]
  have hmul' : f b * f a = f p := by
    rw [hfb, hfa]
    calc
      _ = f T * (f q * f T) * f p := by noncomm_ring
      _ = (f T * f T) * (f p * f p) := by rw [hfT v u hvT']; noncomm_ring
      _ = _ := by rw [hfp, hsq'' u heu]
  have hab : a * b - q ∈ J := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp (by rw [map_sub, map_mul, hmul, sub_self])
  have hba : b * a - p ∈ J := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp (by rw [map_sub, map_mul, hmul', sub_self])
  exact fredholmCornerProjection J hp hq ha hab hba

theorem gradedFredholmCornerProjection_eq_reference (e T u v : R)
    (he : e * e = e) (hu : u * u = u) (hv : v * v = v)
    (heu : e * u = u * e) (hev : e * v = v * e) (huT : u * T = T * v) (hvT : v * T = T * u)
    (hcomm : e * T - T * e ∈ J) (hsq : (T * T - 1) * e ∈ J)
    (hcomm' : e * T = T * e) (hsq' : (T * T) * e = e) :
    (gradedFredholmCornerProjection (𝕜 := 𝕜) J e T u v he hu hv heu hev huT hvT hcomm hsq).val =
      (reference (Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) J)) (Fin 2)).val := by
  let p := u * e
  let q := v * e
  have hp : p * p = p := corner_idem he hu heu
  have hq : q * q = q := corner_idem he hv hev
  have hT (s t : R) (h : s * T = T * t) : (s * e) * T = T * (t * e) := by
    rw [mul_assoc s, hcomm', ← mul_assoc s, h, mul_assoc]
  have hsq'' (s : R) (h : e * s = s * e) : T * T * (s * e) = s * e := by
    rw [← h, ← mul_assoc, hsq']
  have hpT : p * T = T * q := hT u v huT
  have hqT : q * T = T * p := hT v u hvT
  have ha : q * T * p = T * p := by rw [hqT, mul_assoc, hp]
  have hb : p * T * q = T * q := by rw [hpT, mul_assoc, hq]
  have hab : q * T * p * (p * T * q) = q := by
    rw [ha, hb]
    calc
      _ = T * (p * T) * q := by noncomm_ring
      _ = (T * T) * (q * q) := by rw [hpT]; noncomm_ring
      _ = _ := by rw [hq]; exact hsq'' v hev
  have hba : p * T * q * (q * T * p) = p := by
    rw [hb, ha]
    calc
      _ = T * (q * T) * p := by noncomm_ring
      _ = (T * T) * (p * p) := by rw [hqT]; noncomm_ring
      _ = _ := by rw [hp]; exact hsq'' u heu
  unfold gradedFredholmCornerProjection
  exact fredholmCornerProjection_eq_reference J _ _ _ _ _ hab hba

theorem gradedFredholmCornerProjection_zero_positive (e : R) (he : e * e = e) (heJ : e ∈ J)
    (h₁ : e * (1 : R) = 1 * e) (h₀ : e * (0 : R) = 0 * e)
    (hodd₁ : (1 : R) * 0 = 0 * 0) (hodd₀ : (0 : R) * 0 = 0 * 1)
    (hcomm : e * (0 : R) - 0 * e ∈ J) (hsq : ((0 : R) * 0 - 1) * e ∈ J) :
    (gradedFredholmCornerProjection (𝕜 := 𝕜) J e 0 1 0 he (one_mul 1) (zero_mul 0)
      h₁ h₀ hodd₁ hodd₀ hcomm hsq).val =
        fromBlocks 1 0 0
          (!![0, 0; 0, (⟨0, ⟨e, heJ⟩⟩ : Unitization 𝕜 (idealAlgebra (𝕜 := 𝕜) J))]) := by
  have hT : fredholmCornerTransport e (0 : R) 0 = !![0, 0; 0, e] := by
    rw [fredholmCornerTransport, wMat_explicit, wInv_explicit, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [cornerBlock]
  have hD (t : Matrix (Fin 2) (Fin 2) R) : difference t 0 = fromBlocks 1 0 0 t := by
    simp [difference, turn, upper, lower, fromBlocks_multiply]
  have hz : cornerBlock (0 : R) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply Matrix.ext
  intro i j
  have hd : difference
      (fredholmCornerTransport ((1 : R) * e) ((0 * e) * 0 * (1 * e)) ((1 * e) * 0 * (0 * e)))
      (cornerBlock (0 * e)) = fromBlocks 1 0 0 (!![0, 0; 0, e]) := by
    simpa only [one_mul, zero_mul, mul_zero, hz] using
      (hD _).trans (congrArg (fromBlocks 1 0 0) hT)
  apply Unitization.ext
  · change base (Fin 2) 𝕜 i j = _
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> rfl
  · apply Subtype.ext
    change difference
      (fredholmCornerTransport ((1 : R) * e) ((0 * e) * 0 * (1 * e)) ((1 * e) * 0 * (0 * e)))
      (cornerBlock (0 * e)) i j - algebraMap 𝕜 R (base (Fin 2) 𝕜 i j) = _
    rw [hd]
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [base, Matrix.one_apply]

section BanachProjection

variable {F S : Type*} [NormedField F] [NormedRing S] [NormedAlgebra F S]
    {I : Ideal S} {ι : Type} [Fintype ι] [DecidableEq ι]

def NormalizedIdealProjection.toBanachProjection (p : NormalizedIdealProjection I (base ι F)) :
    Proj (BanachUnitization F (idealAlgebra (𝕜 := F) I)) ι := by
  let e : Unitization F (idealAlgebra (𝕜 := F) I) ≃ₐ[F] BanachUnitization F (idealAlgebra (𝕜 := F) I) :=
    (WithLp.unitizationAlgEquiv F).symm
  refine ⟨e.toAlgHom.toRingHom.mapMatrix p.val, ?_⟩
  exact (map_mul _ _ _).symm.trans (congrArg (e.toAlgHom.toRingHom.mapMatrix) p.idem)

theorem NormalizedIdealProjection.toBanachProjection_scalar (p : NormalizedIdealProjection I (base ι F)) :
    (scalarQuotient F (I := idealAlgebra (𝕜 := F) I)).toRingHom.mapMatrix p.toBanachProjection.val = base ι F := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun m : Matrix _ _ F => m i j) p.scalar

end BanachProjection

end Bost.Analytic
