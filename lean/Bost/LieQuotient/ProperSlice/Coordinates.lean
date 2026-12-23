module

public import Bost.LieQuotient.Gleason.Main

@[expose] public noncomputable section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason.Chart

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {d : ℕ} (Φ : Chart G d)

local notation "E" => EuclideanSpace ℝ (Fin d)

def parameter (v : E) : OneParam G := ⟨Φ.Φ v,Φ.map_add v⟩

def exponential (v : E) : G := Φ.Φ v 1

@[simp] theorem parameter_apply (v : E) (t : ℝ) : Φ.parameter v t = Φ.Φ v t := rfl

@[simp] theorem exponential_zero : Φ.exponential 0 = 1 := Φ.zero_vec_apply 1

theorem parameter_zero : Φ.parameter 0=0 :=
  OneParam.ext (fun t => Φ.zero_vec_apply t)

theorem parameter_add [T2Space G] (v w : E) : Φ.parameter (v+w)=Φ.parameter v+Φ.parameter w := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), Tendsto (fun n : ℕ => (Φ.parameter v (t/n)*Φ.parameter w (t/n))^n)
      atTop (𝓝 (Φ.parameter (v+w) t)) := Φ.tendsto_add v w
  exact (OneParam.add_eq_of_tendsto h).symm

theorem parameter_smul (a : ℝ) (v : E) : Φ.parameter (a • v)=a • Φ.parameter v :=
  OneParam.ext (Φ.map_smul a v)

theorem exponential_smul (a : ℝ) (v : E) : Φ.exponential (a • v)=Φ.parameter v a := by
  unfold exponential
  rw [Φ.map_smul,mul_one]
  rfl

theorem exponential_neg (v : E) : Φ.exponential (-v)=(Φ.exponential v)⁻¹ := by
  rw [← neg_one_smul ℝ v,Φ.exponential_smul]
  exact Φ.apply_neg v 1

theorem exponential_natCast (n : ℕ) (v : E) : Φ.exponential ((n : ℝ) • v)=(Φ.exponential v)^n := by
  rw [Φ.exponential_smul]
  change Φ.parameter v (n:ℝ) = (Φ.parameter v 1)^n
  simpa only [mul_one] using (Φ.parameter v).map_natCast_mul n 1

theorem continuous_parameter : Continuous Φ.parameter := by
  rw [OneParam.isEmbedding_toContinuousMap.continuous_iff]
  exact Φ.isEmbedding.continuous

theorem continuous_exponential [IsTopologicalGroup G] : Continuous Φ.exponential := by
  exact OneParam.continuous_eval'.comp (Φ.continuous_parameter.prodMk continuous_const)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (N : GleasonNorm G)

omit [LocallyCompactSpace G] [T2Space G] in
theorem exists_parameter_supN_ball {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ v : E, ‖v‖ ≤ 2*r → N.supN (Φ.parameter v) ≤ ε := by
  have h₀ := Φ.continuous_parameter.tendsto (0:E)
  rw [Φ.parameter_zero] at h₀
  have h := h₀.eventually (OneParam.supN_mem_nhds N hε)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/3,by positivity,fun v hv => hb ?_⟩
  rw [dist_zero_right]
  linarith

omit [LocallyCompactSpace G] in
theorem exponential_ne_one_of_small {v : E} (hv : v ≠ 0)
    (hsmall : N.supN (Φ.parameter v) ≤ 1/(4*N.C^2)) : Φ.exponential v ≠ 1 := by
  intro hz
  have h : ∀ t : ℝ, |t| ≤ 1 → N.nrm (Φ.parameter v t)=0 := by
    intro t ht
    apply le_antisymm _ (N.nrm_nonneg _)
    have ht' := N.nrm_le_mul_nrm_one (Φ.parameter v).continuous (Φ.parameter v).map_add
      (le_rfl : 1/(4*N.C^2) ≤ 1/(4*N.C^2))
      (fun s hs => (N.nrm_le_supN _ (abs_le.mp hs)).trans hsmall) ht
    change N.nrm (Φ.parameter v t) ≤ N.C * |t| * N.nrm (Φ.exponential v) at ht'
    rw [hz,N.nrm_one,mul_zero] at ht'
    exact ht'
  apply hv
  apply Φ.eq_of_eventually
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with t ht
  rw [Φ.zero_vec_apply]
  exact N.nrm_eq_zero_iff.mp (h t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))

omit [LocallyCompactSpace G] [T2Space G] in
theorem nrm_exp_scale_le {v : E} (hv : N.supN (Φ.parameter v) ≤ 1/(4*N.C^2))
    {a : ℝ} (ha : |a|≤1) :
    N.nrm (Φ.exponential (a • v)) ≤ N.C * |a| * N.nrm (Φ.exponential v) := by
  rw [Φ.exponential_smul]
  exact N.nrm_le_mul_nrm_one (Φ.parameter v).continuous (Φ.parameter v).map_add
    (le_rfl : 1/(4*N.C^2) ≤ 1/(4*N.C^2))
    (fun t ht => (N.nrm_le_supN _ (abs_le.mp ht)).trans hv) ha



omit [LocallyCompactSpace G] in
private theorem positive_sphere_bound (r : ℝ) (hr : 0 < r)
    (hsmall : ∀ v : E, ‖v‖ ≤ 2*r → N.supN (Φ.parameter v) ≤ 1/(4*N.C^2)) :
    ∃ m > 0, ∀ v : E, ‖v‖=r → m ≤ N.nrm (Φ.exponential v) := by
  by_cases h : (Metric.sphere (0:E) r).Nonempty
  · obtain ⟨v,hv,hm⟩ := (isCompact_sphere (0:E) r).exists_isMinOn h
      (N.continuous_nrm.comp Φ.continuous_exponential).continuousOn
    rw [Metric.mem_sphere,dist_zero_right] at hv
    have hv0 : v ≠ 0 := by
      intro hz
      rw [hz,norm_zero] at hv
      exact hr.ne' hv.symm
    have hne := Φ.exponential_ne_one_of_small N hv0 (hsmall v (by linarith))
    refine ⟨N.nrm (Φ.exponential v),lt_of_le_of_ne (N.nrm_nonneg _) (fun hz => hne (N.nrm_eq_zero_iff.mp hz.symm)),?_⟩
    intro w hw
    apply hm
    rwa [Metric.mem_sphere,dist_zero_right]
  · refine ⟨1,one_pos,fun v hv => ?_⟩
    exact (h ⟨v,by rwa [Metric.mem_sphere,dist_zero_right]⟩).elim

omit [LocallyCompactSpace G] in
theorem exists_exp_linear_bounds :
    ∃ r > 0, ∃ a > 0, ∃ b > 0, ∀ v : E, ‖v‖ ≤ r →
      a*‖v‖ ≤ N.nrm (Φ.exponential v) ∧ N.supN (Φ.parameter v) ≤ b*‖v‖ := by
  have hC := N.C_pos
  let ε := 1/(4*N.C^2)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨r,hr,hsmall⟩ := Φ.exists_parameter_supN_ball N hε
  obtain ⟨m,hm,hmn⟩ := Φ.positive_sphere_bound N r hr hsmall
  refine ⟨r,hr,m/(N.C*r),by positivity,N.C*ε/r,by positivity,fun v hv => ?_⟩
  by_cases hv0 : v=0
  · subst v
    constructor
    · rw [norm_zero,mul_zero,Φ.exponential_zero,N.nrm_one]
    · rw [norm_zero,mul_zero,Φ.parameter_zero]
      exact N.supN_le fun t ht => by simp [OneParam.zero_apply,N.nrm_one]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let w := (r/‖v‖) • v
  let q := ‖v‖/r
  have hq : 0 < q := div_pos hn hr
  have hq1 : q ≤ 1 := div_le_one_of_le₀ hv hr.le
  have hw : ‖w‖=r := by
    dsimp only [w]
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hr.le hn.le),div_mul_cancel₀ _ hn.ne']
  have hve : q • w=v := by
    dsimp only [q,w]
    rw [smul_smul,show (‖v‖/r)*(r/‖v‖)=1 by field_simp,one_smul]
  have hws := hsmall w (by linarith)
  have hb : N.supN (Φ.parameter v) ≤ N.C*ε/r*‖v‖ := by
    apply N.supN_le
    intro t ht
    have ht' : |t| ≤ 1 := abs_le.mpr ht
    have hqt : |q*t| ≤ 1 := by rw [abs_mul,abs_of_pos hq]; exact (mul_le_mul_of_nonneg_left ht' hq.le).trans_eq (mul_one _)|>.trans hq1
    have he : Φ.parameter v t = Φ.parameter w (q*t) := by rw [← hve,Φ.parameter_smul,OneParam.smul_apply]
    rw [he]
    have h := N.nrm_le_mul_nrm_one (Φ.parameter w).continuous (Φ.parameter w).map_add
      (le_rfl : 1/(4*N.C^2) ≤ 1/(4*N.C^2))
      (fun u hu => (N.nrm_le_supN _ (abs_le.mp hu)).trans hws) hqt
    calc
      _ ≤ N.C * |q*t| * N.nrm (Φ.exponential w) := h
      _ ≤ N.C * q * ε := by
        have hw1 := (N.nrm_le_supN (Φ.parameter w) (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)).trans hws
        rw [abs_mul,abs_of_pos hq]
        have hqt' : q*|t| ≤ q := mul_le_of_le_one_right hq.le ht'
        exact mul_le_mul (mul_le_mul_of_nonneg_left hqt' hC.le) hw1 (N.nrm_nonneg _) (mul_nonneg hC.le hq.le)
      _ = _ := by dsimp only [q]; ring
  refine ⟨?_,hb⟩
  let k := ⌈q⁻¹⌉₊
  have hk : q⁻¹ ≤ k := Nat.le_ceil _
  have hk0 : 0 < (k:ℝ) := (inv_pos.mpr hq).trans_le hk
  have hkq : 1 ≤ (k:ℝ)*q := by
    have := mul_le_mul_of_nonneg_right hk hq.le
    rwa [inv_mul_cancel₀ hq.ne'] at this
  have hkq2 : (k:ℝ)*q ≤ 2 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ q⁻¹ from inv_nonneg.mpr hq.le)
    have h := mul_lt_mul_of_pos_right hh hq
    rw [add_mul,inv_mul_cancel₀ hq.ne',one_mul] at h
    linarith
  let z := (k:ℝ) • v
  have hz : z=((k:ℝ)*q) • w := by
    change (k:ℝ) • v = _
    rw [← hve,smul_smul]
  have hzs : ‖z‖ ≤ 2*r := by
    rw [hz,norm_smul,Real.norm_of_nonneg (by positivity),hw]
    exact mul_le_mul_of_nonneg_right hkq2 hr.le
  have hzsmall := hsmall z hzs
  have hwinv : (((k:ℝ)*q)⁻¹) • z=w := by
    rw [hz,smul_smul,inv_mul_cancel₀ (mul_pos hk0 hq).ne',one_smul]
  have hzinv : |((k:ℝ)*q)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hkq
  have h := Φ.nrm_exp_scale_le N hzsmall hzinv
  rw [hwinv,abs_of_pos (inv_pos.mpr (mul_pos hk0 hq))] at h
  have hpow : N.nrm (Φ.exponential z) ≤ k*N.nrm (Φ.exponential v) := by
    rw [show z=(k:ℝ) • v from rfl,Φ.exponential_natCast]
    exact N.nrm_pow_le _ _
  have hmle := hmn w hw
  have hcalc := h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have heq : N.C*((k:ℝ)*q)⁻¹*(k*N.nrm (Φ.exponential v)) =
      N.C/q*N.nrm (Φ.exponential v) := by field_simp
  rw [heq] at hcalc
  have hfin : m*q ≤ N.C*N.nrm (Φ.exponential v) := by
    have hh := mul_le_mul_of_nonneg_right (hmle.trans hcalc) hq.le
    have he : N.C/q*N.nrm (Φ.exponential v)*q=N.C*N.nrm (Φ.exponential v) := by field_simp
    rwa [he] at hh
  have hlast : m*q/N.C ≤ N.nrm (Φ.exponential v) := (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hfin)
  convert hlast using 1
  dsimp only [q]
  ring

end Bost.LieQuotient.Gleason.Chart
