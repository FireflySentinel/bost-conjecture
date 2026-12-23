module

public import Bost.TopK.Periodicity
public import Bost.TopK.SizedMap
public import Bost.Analytic.RelativeK

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.KTheory

open Bost.TopK Bost.Analytic Bost.Spec Bost.Telescope

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {j k : ℤ}

section Unital

variable {A D : Type*} [NormedRing A] [NormedRing D] [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D]

theorem map_shift (f : A →A[𝕜] D) {r s : ℕ} (e : axis 𝕜 j r ≃ axis 𝕜 k s) (x : K 𝕜 A j) :
    map f k (shift e x) = shift e (map f j x) := by
  obtain ⟨a, p, rfl⟩ := exists_late r x
  rw [shift_family, map_classOf, shift_family]
  exact map_classAt f (s + a) _

theorem map_periodicity (f : A →A[𝕜] D) {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m) (x : K 𝕜 A j) :
    map f k (periodicity m h x) = periodicity m h (map f j x) := map_shift f _ x

theorem map_periodicity_symm (f : A →A[𝕜] D) {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m) (y : K 𝕜 A k) :
    map f j ((periodicity m h).symm y) = (periodicity m h).symm (map f k y) := by
  apply (periodicity (A := D) m h).injective
  rw [AddEquiv.apply_symm_apply, ← map_periodicity f h, AddEquiv.apply_symm_apply]

def relativePeriodicity (q : A →A[𝕜] D) (m : ℤ) (h : k = j + (bdim 𝕜 : ℤ) * m) :
    RelativeK q j ≃+ RelativeK q k where
  toFun x := ⟨periodicity m h x.1, by
    rw [AddMonoidHom.mem_ker, map_periodicity q h, (AddMonoidHom.mem_ker).mp x.2, map_zero]⟩
  invFun y := ⟨(periodicity m h).symm y.1, by
    rw [AddMonoidHom.mem_ker, map_periodicity_symm q h, (AddMonoidHom.mem_ker).mp y.2, map_zero]⟩
  left_inv x := Subtype.ext ((periodicity m h).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((periodicity m h).apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add (periodicity m h) x.1 y.1)

theorem relativePeriodicity_apply (q : A →A[𝕜] D) (m : ℤ) (h : k = j + (bdim 𝕜 : ℤ) * m)
    (x : RelativeK q j) : (relativePeriodicity q m h x).1 = periodicity m h x.1 := rfl

end Unital

section NonUnital

variable (𝕜) (I : Type*) [NonUnitalNormedRing I] [NormedSpace 𝕜 I] [IsScalarTower 𝕜 I I]
    [SMulCommClass 𝕜 I I]

def nonUnitalPeriodicity (m : ℤ) (h : k = j + (bdim 𝕜 : ℤ) * m) :
    NonUnitalK 𝕜 (I := I) j ≃+ NonUnitalK 𝕜 (I := I) k :=
  relativePeriodicity (scalarQuotient 𝕜 (I := I)) m h

end NonUnital

section Fields

variable (I : Type*) [NonUnitalNormedRing I]

def complexNonUnitalPeriodicity [NormedSpace ℂ I] [IsScalarTower ℂ I I] [SMulCommClass ℂ I I]
    (j : ℤ) : NonUnitalK ℂ (I := I) j ≃+ NonUnitalK ℂ (I := I) (j + 2) :=
  nonUnitalPeriodicity ℂ I 1 (by rw [show bdim ℂ = 2 from rfl]; norm_num)

def realNonUnitalPeriodicity [NormedSpace ℝ I] [IsScalarTower ℝ I I] [SMulCommClass ℝ I I]
    (j : ℤ) : NonUnitalK ℝ (I := I) j ≃+ NonUnitalK ℝ (I := I) (j + 8) :=
  nonUnitalPeriodicity ℝ I 1 (by rw [show bdim ℝ = 8 from rfl]; norm_num)

end Fields

end Bost.KTheory
