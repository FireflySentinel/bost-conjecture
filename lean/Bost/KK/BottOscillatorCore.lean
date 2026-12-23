module
public import Bost.KK.BottOscillatorWeak
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap MeasureTheory Filter
namespace Bost.KK.BottOscillator
open Amenable
variable (𝕜 : Type) [RCLike 𝕜]

abbrev CoreIndex := Level × Occupation

def coreSection (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (x : Eu 8) : SpinSpace 𝕜 :=
  ∑ a ∈ S, hermD a.1 x • (c a • spinVector 𝕜 a.2)

def coreDerivative (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (i : Fin 8) (x : Eu 8) : SpinSpace 𝕜 :=
  ∑ a ∈ S, derivativeHermite a.1 i x • (c a • spinVector 𝕜 a.2)

def coreVector (S : Finset CoreIndex) (c : CoreIndex → 𝕜) : ActualSpace 𝕜 :=
  ∑ a ∈ S, c a • actualTensor 𝕜 a.1 (spinVector 𝕜 a.2)

def coreBVector (S : Finset CoreIndex) (c : CoreIndex → 𝕜) : ActualSpace 𝕜 :=
  ∑ a ∈ S, c a • coreB 𝕜 a.1 a.2

theorem memLp_hermite_real (α : Level) : MemLp (hermD α) 2 volume := by
  refine (memLp_hermD α).congr_norm (continuous_hermD α).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by rw [Complex.norm_real]

theorem continuous_derivativeHermite (α : Level) (i : Fin 8) : Continuous (derivativeHermite α i) := by
  unfold derivativeHermite
  exact (continuous_const.mul (continuous_hermD _)).sub (continuous_const.mul (continuous_hermD _))

theorem memLp_derivativeHermite (α : Level) (i : Fin 8) : MemLp (derivativeHermite α i) 2 volume := by
  exact ((memLp_hermite_real (dn i α)).const_mul _).sub ((memLp_hermite_real (up i α)).const_mul _)

theorem memLp_positionHermite (α : Level) (i : Fin 8) : MemLp (fun x : Eu 8 => x i*hermD α x) 2 volume := by
  simp_rw [coord_mul_hermD]
  exact ((memLp_hermite_real (up i α)).const_mul _).add ((memLp_hermite_real (dn i α)).const_mul _)

theorem memLp_scalarVec {f : Eu 8→ℝ} (hf : Continuous f) (hLp : MemLp f 2 volume) (v : SpinSpace 𝕜) :
    MemLp (fun x => f x • v) 2 volume := by
  apply (hLp.norm.const_mul ‖v‖).mono' (hf.smul continuous_const).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖f x • v‖ ≤ ‖v‖*‖f x‖
    rw [norm_smul,mul_comm]

theorem coreSection_cont (S : Finset CoreIndex) (c : CoreIndex → 𝕜) : Continuous (coreSection 𝕜 S c) := by
  exact continuous_finsetSum _ (fun a _ => (continuous_hermD _).smul continuous_const)

theorem coreDerivative_cont (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (i : Fin 8) : Continuous (coreDerivative 𝕜 S c i) := by
  exact continuous_finsetSum _ (fun a _ => (continuous_derivativeHermite _ _).smul continuous_const)

theorem coreSection_memLp (S : Finset CoreIndex) (c : CoreIndex → 𝕜) : MemLp (coreSection 𝕜 S c) 2 volume :=
  memLp_finsetSum _ (fun a _ => memLp_scalarVec 𝕜 (continuous_hermD a.1) (memLp_hermite_real a.1) _)

theorem coreDerivative_memLp (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (i : Fin 8) : MemLp (coreDerivative 𝕜 S c i) 2 volume :=
  memLp_finsetSum _ (fun a _ => memLp_scalarVec 𝕜 (continuous_derivativeHermite a.1 i) (memLp_derivativeHermite a.1 i) _)

theorem corePosition_memLp (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (i : Fin 8) :
    MemLp (fun x : Eu 8 => x i • coreSection 𝕜 S c x) 2 volume := by
  simp_rw [coreSection,Finset.smul_sum,smul_smul]
  exact memLp_finsetSum _ (fun a _ => memLp_scalarVec 𝕜 ((continuous_coord i).mul (continuous_hermD _)) (memLp_positionHermite _ _) _)

theorem coreSection_hasLineDerivAt (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (i : Fin 8) (x : Eu 8) :
    HasLineDerivAt ℝ (coreSection 𝕜 S c) (coreDerivative 𝕜 S c i x) x (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt coreSection coreDerivative
  have h (a : CoreIndex) := by
    have hh := hasLineDerivAt_hermD a.1 i x
    unfold HasLineDerivAt at hh
    exact hh.smul_const (c a • spinVector 𝕜 a.2)
  have he := HasDerivAt.sum (u:=S) (fun a _ => h a)
  convert he using 1
  · funext t
    simp only [Finset.sum_apply]
  · rfl

def pointB (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (x : Eu 8) : SpinSpace 𝕜 :=
  potential 𝕜 x (coreSection 𝕜 S c x) + ∑ i : Fin 8,Yop 𝕜 i (coreDerivative 𝕜 S c i x)

theorem pointPotential_memLp (S : Finset CoreIndex) (c : CoreIndex → 𝕜) : MemLp (fun x : Eu 8 => potential 𝕜 x (coreSection 𝕜 S c x)) 2 volume := by
  unfold potential
  apply memLp_finsetSum
  intro i _
  have h := ((Xop 𝕜 i).restrictScalars ℝ).comp_memLp' (corePosition_memLp 𝕜 S c i)
  refine h.ae_eq (ae_of_all _ fun x => ?_)
  change Xop 𝕜 i (x i • coreSection 𝕜 S c x) = x i • Xop 𝕜 i (coreSection 𝕜 S c x)
  rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),RCLike.real_smul_eq_coe_smul (K:=𝕜),map_smul]

theorem pointB_memLp (S : Finset CoreIndex) (c : CoreIndex → 𝕜) : MemLp (pointB 𝕜 S c) 2 volume :=
  (pointPotential_memLp 𝕜 S c).add (memLp_finsetSum _ (fun i _ => memLp_Yop 𝕜 (coreDerivative_memLp 𝕜 S c i) i))

end Bost.KK.BottOscillator

namespace Bost.KK.BottOscillator
open Amenable
variable (𝕜 : Type) [RCLike 𝕜]

theorem coreVector_ae (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (j : SpinPair) :
    ⇑(coreVector 𝕜 S c j) =ᵐ[volume] fun x => coreSection 𝕜 S c x j := by
  have he : coreVector 𝕜 S c j = ∑ a ∈ S,c a • actualTensor 𝕜 a.1 (spinVector 𝕜 a.2) j := by
    simp only [coreVector,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply]
  rw [he]
  have hf : (fun x => coreSection 𝕜 S c x j) = ∑ a ∈ S,fun x => (hermD a.1 x • (c a • spinVector 𝕜 a.2) : SpinSpace 𝕜) j := by
    funext x
    simp only [coreSection,WithLp.ofLp_sum,Finset.sum_apply]
  rw [hf]
  refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun a _ => ?_)
  filter_upwards [Lp.coeFn_smul (c a) (actualTensor 𝕜 a.1 (spinVector 𝕜 a.2) j),actualTensor_ae 𝕜 a.1 (spinVector 𝕜 a.2) j] with x h h'
  rw [h,Pi.smul_apply,h',smul_eq_mul,RCLike.real_smul_eq_coe_smul (K:=𝕜)]
  simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
  ring

def basisPointB (α : Level) (v : SpinSpace 𝕜) (x : Eu 8) : SpinSpace 𝕜 :=
  ∑ i : Fin 8, ((x i*hermD α x) • Xop 𝕜 i v + derivativeHermite α i x • Yop 𝕜 i v)

theorem pointB_eq_sum (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (x : Eu 8) :
    pointB 𝕜 S c x = ∑ a ∈ S,basisPointB 𝕜 a.1 (c a • spinVector 𝕜 a.2) x := by
  unfold pointB potential coreSection coreDerivative basisPointB
  simp only [map_sum,Finset.smul_sum,map_smul_of_tower,smul_smul]
  rw [Finset.sum_comm,Finset.sum_comm,← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_comm

theorem coreBVector_ae (S : Finset CoreIndex) (c : CoreIndex → 𝕜) (j : SpinPair) :
    ⇑(coreBVector 𝕜 S c j) =ᵐ[volume] fun x => pointB 𝕜 S c x j := by
  have he : coreBVector 𝕜 S c j = ∑ a ∈ S,c a • coreB 𝕜 a.1 a.2 j := by
    simp only [coreBVector,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply]
  rw [he]
  have hf : (fun x => pointB 𝕜 S c x j) = ∑ a ∈ S,fun x => basisPointB 𝕜 a.1 (c a • spinVector 𝕜 a.2) x j := by
    funext x
    simp only [pointB_eq_sum,WithLp.ofLp_sum,Finset.sum_apply]
  rw [hf]
  refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun a _ => ?_)
  filter_upwards [Lp.coeFn_smul (c a) (coreB 𝕜 a.1 a.2 j),coreB_ae 𝕜 a.1 a.2 j] with x h h'
  rw [h,Pi.smul_apply,h',smul_eq_mul,basisPointB,Finset.mul_sum]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_add,Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),RCLike.real_smul_eq_coe_smul (K:=𝕜),map_smul,map_smul]
  simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
  ring

end Bost.KK.BottOscillator

namespace Bost.KK.BottOscillator
open Amenable
variable (𝕜 : Type) [RCLike 𝕜]

theorem pointB_lower (S : Finset CoreIndex) (c : CoreIndex→𝕜) :
    -128*(∫ x,‖coreSection 𝕜 S c x‖^2) ≤
      2*(∫ x,realPair 𝕜 (pointB 𝕜 S c x) (radialP 𝕜 x (coreSection 𝕜 S c x))) := by
  let u := coreSection 𝕜 S c
  let du := coreDerivative 𝕜 S c
  let p := fun x => radialP 𝕜 x (u x)
  have hu := coreSection_cont 𝕜 S c
  have hLu := coreSection_memLp 𝕜 S c
  have hp := memLp_radialP 𝕜 hu hLu
  have hpotInt : Integrable (fun x => realPair 𝕜 (potential 𝕜 x (u x)) (p x)) :=
    integrable_realPair 𝕜 (pointPotential_memLp 𝕜 S c) hp
  have hderInt (i : Fin 8) : Integrable (fun x => realPair 𝕜 (Yop 𝕜 i (du i x)) (p x)) :=
    integrable_realPair 𝕜 (memLp_Yop 𝕜 (coreDerivative_memLp 𝕜 S c i) i) hp
  have he : (∫ x,realPair 𝕜 (pointB 𝕜 S c x) (p x)) =
      (∫ x,realPair 𝕜 (potential 𝕜 x (u x)) (p x)) + ∑ i : Fin 8, (∫ x,realPair 𝕜 (Yop 𝕜 i (du i x)) (p x)) := by
    simp only [pointB,map_add,add_apply,map_sum,sum_apply]
    rw [integral_add hpotInt (integrable_finsetSum _ fun i _ => hderInt i),integral_finsetSum _ (fun i _ => hderInt i)]
  have hP : 0≤∫ x,realPair 𝕜 (potential 𝕜 x (u x)) (p x) := by
    apply integral_nonneg
    intro x
    change 0≤realPair 𝕜 (potential 𝕜 x (u x)) (p x)
    rw [realPair_apply]
    exact radialP_potential_nonneg 𝕜 x (u x)
  have hD (i : Fin 8) : -16*(∫ x,‖u x‖^2) ≤ 2*(∫ x,realPair 𝕜 (Yop 𝕜 i (du i x)) (p x)) :=
    derivative_weak_lower 𝕜 i hu (coreDerivative_cont 𝕜 S c i) hLu (coreDerivative_memLp 𝕜 S c i) (coreSection_hasLineDerivAt 𝕜 S c i)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hD i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum] at hs
  change -128*(∫ x,‖u x‖^2) ≤ 2*(∫ x,realPair 𝕜 (pointB 𝕜 S c x) (p x))
  rw [he]
  linarith

theorem actualInner_integral {v w : ActualSpace 𝕜} {u z : Eu 8→SpinSpace 𝕜}
    (hu : ∀ j : SpinPair, ⇑(v j) =ᵐ[volume] fun x => u x j)
    (hz : ∀ j : SpinPair, ⇑(w j) =ᵐ[volume] fun x => z x j) :
    RCLike.re ⟪v,w⟫_𝕜=∫ x,realPair 𝕜 (u x) (z x) := by
  have he (j : SpinPair) : (fun x : Eu 8 => ⟪(v j) x,(w j) x⟫_𝕜) =ᵐ[volume] fun x => ⟪u x j,z x j⟫_𝕜 := by
    filter_upwards [hu j,hz j] with x h h'
    rw [h,h']
  have hint (j : SpinPair) : Integrable (fun x : Eu 8 => ⟪u x j,z x j⟫_𝕜) := (MeasureTheory.L2.integrable_inner (v j) (w j)).congr (he j)
  have hsum : ⟪v,w⟫_𝕜=∫ x,⟪u x,z x⟫_𝕜 := by
    rw [PiLp.inner_apply]
    simp_rw [MeasureTheory.L2.inner_def]
    rw [show (fun x => ⟪u x,z x⟫_𝕜) = (fun x => ∑ j : SpinPair, ⟪u x j,z x j⟫_𝕜) from funext (fun x => PiLp.inner_apply _ _),integral_finsetSum _ (fun j _ => hint j)]
    exact Finset.sum_congr rfl fun j _ => integral_congr_ae (he j)
  rw [hsum]
  change RCLike.reCLM (∫ x,⟪u x,z x⟫_𝕜)=_
  have hi : Integrable (fun x : Eu 8 => ⟪u x,z x⟫_𝕜) := by
    simp_rw [PiLp.inner_apply]
    exact integrable_finsetSum _ (fun j _ => hint j)
  calc
    _ = ∫ x,RCLike.reCLM ⟪u x,z x⟫_𝕜 := ((RCLike.reCLM : 𝕜→L[ℝ]ℝ).integral_comp_comm hi).symm
    _ = _ := by simp only [realPair_apply,RCLike.reCLM_apply]

theorem coreVector_norm_sq (S : Finset CoreIndex) (c : CoreIndex→𝕜) :
    ‖coreVector 𝕜 S c‖^2=∫ x,‖coreSection 𝕜 S c x‖^2 := by
  have h := actualInner_integral 𝕜 (coreVector_ae 𝕜 S c) (coreVector_ae 𝕜 S c)
  simpa only [realPair_apply,← norm_sq_eq_re_inner] using h

end Bost.KK.BottOscillator
