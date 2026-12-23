module

public import Bost.KTheory.LaurentAffineSupport

@[expose] public noncomputable section
open Filter Topology

namespace Bost.KTheory.Toeplitz

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]


def affineDampingExponent (k : ℤ) : ℕ := if k<0 then (-k-1).toNat else k.toNat

def affineDamp (s : ℂ) (hs : ‖s‖≤1) (b : Laurent A) : Laurent A :=
  Ell1.mk (fun k => s^(affineDampingExponent (Multiplicative.toAdd k)) • b k)
    (b.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_smul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)))

omit [CompleteSpace A] in
theorem coeff_affineDamp_neg (s : ℂ) (hs : ‖s‖≤1) (b : Laurent A) (k : ℤ) (hk : k<0) :
    coeff (affineDamp s hs b) k=s^((-k-1).toNat) • coeff b k := by
  change s^(affineDampingExponent k) • coeff b k = _
  rw [affineDampingExponent,ite_eq_left hk]

omit [CompleteSpace A] in
theorem coeff_affineDamp_nonneg (s : ℂ) (hs : ‖s‖≤1) (b : Laurent A) (k : ℤ) (hk : 0≤k) :
    coeff (affineDamp s hs b) k=s^(k.toNat) • coeff b k := by
  change s^(affineDampingExponent k) • coeff b k = _
  rw [affineDampingExponent,ite_eq_right (not_lt.mpr hk)]

omit [CompleteSpace A] in
private theorem split_first_neg (p q x : A) (r s : ℂ) (hp : p*x=x) (hq : q*x=0) :
    (p+s•q)*(r•x)=r•x := by
  rw [mul_smul_comm,add_mul,hp,smul_mul_assoc,hq,smul_zero,add_zero]

omit [CompleteSpace A] in
private theorem split_first_pos (p q x : A) (r s : ℂ) (hp : p*x=0) (hq : q*x=x) :
    (p+s•q)*(r•x)=(r*s)•x := by
  rw [mul_smul_comm,add_mul,hp,smul_mul_assoc,hq,zero_add,smul_smul]

omit [CompleteSpace A] in
private theorem affine_first_neg (T p q x : A) (r s : ℂ) (hp : p*x=x) (hq : q*x=0) :
    (T*(p+s•q))*(r•x)=r•(T*x) := by
  rw [mul_assoc,split_first_neg p q x r s hp hq,mul_smul_comm]

omit [CompleteSpace A] in
private theorem affine_first_pos (T p q x : A) (r s : ℂ) (hp : p*x=0) (hq : q*x=x) :
    (T*(p+s•q))*(r•x)=(r*s)•(T*x) := by
  rw [mul_assoc,split_first_pos p q x r s hp hq,mul_smul_comm]

omit [CompleteSpace A] in
private theorem affine_second_neg (T p q x : A) (r s : ℂ) (hp : p*x=x) (hq : q*x=0) :
    (T*(s•p+q))*(r•x)=(r*s)•(T*x) := by
  rw [mul_assoc,add_comm (s•p) q,split_first_pos q p x r s hq hp,mul_smul_comm]

omit [CompleteSpace A] in
private theorem affine_second_pos (T p q x : A) (r s : ℂ) (hp : p*x=0) (hq : q*x=x) :
    (T*(s•p+q))*(r•x)=r•(T*x) := by
  rw [mul_assoc,add_comm (s•p) q,split_first_neg q p x r s hq hp,mul_smul_comm]

def affineDeformation (U V p : A) (s : ℂ) : Laurent A :=
  affineLaurent (U*(s•p+(1-p))) (V*(p+s•(1-p)))

theorem affineDeformation_one (U V p : A) : affineDeformation U V p 1=affineLaurent U V := by
  unfold affineDeformation
  rw [one_smul,one_smul,show p+(1-p)=1 by abel,mul_one,mul_one]

theorem affineDeformation_zero (U V p : A) : affineDeformation U V p 0=
    affineLaurent (U*(1-p)) (V*p) := by
  simp [affineDeformation]

theorem continuous_affineDeformation {X : Type*} [TopologicalSpace X]
    {U V p : X → A} {s : X → ℂ} (hU : Continuous U) (hV : Continuous V)
    (hp : Continuous p) (hs : Continuous s) : Continuous fun x => affineDeformation (U x) (V x) (p x) (s x) :=
  continuous_affineLaurent.comp ((hU.mul ((hs.smul hp).add (continuous_const.sub hp))).prodMk
    (hV.mul (hp.add (hs.smul (continuous_const.sub hp)))))

theorem affineDeformation_mul_damp {U V : A} (hUV : U+V=1) {b : Laurent A}
    (hL : affineLaurent U V*b=1) (hR : b*affineLaurent U V=1) (s : ℂ) (hs : ‖s‖≤1) :
    affineDeformation U V (affineProjection V b) s*affineDamp s hs b=1 := by
  let p := affineProjection V b
  have split := affineSplit hUV hL hR
  apply Ell1.ext
  intro j
  let k := Multiplicative.toAdd j
  change coeff (affineDeformation U V p s*affineDamp s hs b) k=coeff 1 k
  rw [affineDeformation,coeff_affine_mul,show (1 : Laurent A)=Ell1.single 1 1 from Ell1.one_def,coeff_affine_constant]
  by_cases hk : k<0
  · have hprev : k-1<0 := by omega
    obtain ⟨hp₁,_,hq₁,_⟩ := split.negative (k-1) hprev
    obtain ⟨hp₂,_,hq₂,_⟩ := split.negative k hk
    rw [coeff_affineDamp_neg s hs b (k-1) hprev,coeff_affineDamp_neg s hs b k hk,
      affine_second_neg U p (1-p) _ _ s hp₂ hq₂,
      affine_first_neg V p (1-p) _ _ s hp₁ hq₁]
    have hi : (-(k-1)-1).toNat=(-k-1).toNat+1 := by omega
    have hne : k≠0 := by omega
    have hr := affine_inverse_coeff_left hL k
    rw [ite_eq_right hne] at hr
    rw [hi,pow_succ,← smul_add,hr,smul_zero,ite_eq_right hne]
  · by_cases hz : k=0
    · rw [hz,show (0:ℤ)-1=-1 by norm_num]
      obtain ⟨hp₁,_,hq₁,_⟩ := split.negative (-1) (by norm_num)
      obtain ⟨hp₂,_,hq₂,_⟩ := split.nonnegative 0 (by norm_num)
      rw [coeff_affineDamp_neg s hs b (-1) (by norm_num),
        coeff_affineDamp_nonneg s hs b 0 (by norm_num),
        affine_second_pos U p (1-p) _ _ s hp₂ hq₂,
        affine_first_neg V p (1-p) _ _ s hp₁ hq₁]
      change (s^0)•(U*coeff b 0)+(s^0)•(V*coeff b (-1))=_
      simp only [pow_zero,one_smul,ite_true]
      simpa only [zero_sub,ite_true] using affine_inverse_coeff_left hL 0
    · have hk₀ : 0≤k := le_of_not_gt hk
      have hprev : 0≤k-1 := by omega
      obtain ⟨hp₁,_,hq₁,_⟩ := split.nonnegative (k-1) hprev
      obtain ⟨hp₂,_,hq₂,_⟩ := split.nonnegative k hk₀
      rw [coeff_affineDamp_nonneg s hs b (k-1) hprev,coeff_affineDamp_nonneg s hs b k hk₀,
        affine_second_pos U p (1-p) _ _ s hp₂ hq₂,
        affine_first_pos V p (1-p) _ _ s hp₁ hq₁]
      have hi : k.toNat=(k-1).toNat+1 := by omega
      have hr := affine_inverse_coeff_left hL k
      rw [ite_eq_right hz] at hr
      rw [hi,pow_succ,← smul_add,hr,smul_zero,ite_eq_right hz]

private theorem affineDeformation_commute_damp {U V : A} (hUV : U+V=1) {b : Laurent A}
    (hL : affineLaurent U V*b=1) (hR : b*affineLaurent U V=1) (s : ℂ) (hs : ‖s‖≤1) :
    Commute (affineDeformation U V (affineProjection V b) s) (affineDamp s hs b) := by
  let p := affineProjection V b
  let c := affineDamp s hs b
  have split := affineSplit hUV hL hR
  have hp (k : ℤ) : Commute p (coeff b k) := by
    by_cases hk : k < 0
    · obtain ⟨hl,hr,_,_⟩ := split.negative k hk
      exact hl.trans hr.symm
    · obtain ⟨hl,hr,_,_⟩ := split.nonnegative k (le_of_not_gt hk)
      exact hl.trans hr.symm
  have hsmul (r : ℂ) {a x : A} (h : Commute a x) : Commute (r • a) x := by
    change (r • a) * x = x * (r • a)
    rw [smul_mul_assoc, mul_smul_comm, h.eq]
  have h0 (k : ℤ) : Commute (U*(s•p+(1-p))) (coeff c k) := by
    let r := s^affineDampingExponent k
    change Commute (U*(s•p+(1-p))) (r•coeff b k)
    apply Commute.symm
    apply hsmul
    apply Commute.symm
    exact (affine_coeff_commute hUV hL hR k).1.mul_left
      ((hsmul s (hp k)).add_left ((Commute.one_left _).sub_left (hp k)))
  have h1 (k : ℤ) : Commute (V*(p+s•(1-p))) (coeff c k) := by
    let r := s^affineDampingExponent k
    change Commute (V*(p+s•(1-p))) (r•coeff b k)
    apply Commute.symm
    apply hsmul
    apply Commute.symm
    exact (affine_coeff_commute hUV hL hR k).2.mul_left
      ((hp k).add_left (hsmul s ((Commute.one_left _).sub_left (hp k))))
  apply Ell1.ext
  intro j
  let k := Multiplicative.toAdd j
  change coeff (affineDeformation U V p s*c) k = coeff (c*affineDeformation U V p s) k
  rw [affineDeformation, coeff_affine_mul, coeff_mul_affine, (h0 k).eq, (h1 (k-1)).eq]

theorem eval_affineDeformation_isUnit {U V : A} (hUV : U+V=1)
    {b : Laurent A} (hL : affineLaurent U V*b=1) (hR : b*affineLaurent U V=1)
    (s : ℂ) (hs : ‖s‖≤1) (t : LoopCircle) :
    IsUnit (evalLaurent (affineDeformation U V (affineProjection V b) s) t) := by
  let a := affineDeformation U V (affineProjection V b) s
  let c := affineDamp s hs b
  have h : a*c=1 := affineDeformation_mul_damp hUV hL hR s hs
  have hc : c*a=1 := (affineDeformation_commute_damp hUV hL hR s hs).eq.symm.trans h
  have h₁ : evalLaurent a t * evalLaurent c t = 1 := by
    rw [← ContinuousMap.mul_apply, ← evalLaurent_mul, h, evalLaurent_one]
    rfl
  have h₂ : evalLaurent c t * evalLaurent a t = 1 := by
    rw [← ContinuousMap.mul_apply, ← evalLaurent_mul, hc, evalLaurent_one]
    rfl
  exact ⟨⟨evalLaurent a t, evalLaurent c t, h₁, h₂⟩, rfl⟩

end Bost.KTheory.Toeplitz
