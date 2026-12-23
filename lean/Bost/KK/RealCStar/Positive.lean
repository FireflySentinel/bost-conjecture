module

public import Bost.KK.RealCStar.Spectrum
public import Bost.KK.RealCStar.Sqrt
public import Bost.KK.RealCStar.Foundation

@[expose] public section

noncomputable section

namespace Bost.KK.RealCStar

open Statement

section Generic

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [CStarRing R]
  [StarModule ℝ R] [CompleteSpace R] [NormOneClass R] [Nontrivial R]

def Pos (h : R) : Prop := IsSelfAdjoint h ∧ spectrum ℝ h ⊆ Set.Ici 0

omit [StarRing R] [CStarRing R] [StarModule ℝ R] [Nontrivial R] in
theorem abs_le_norm_of_mem_spectrum {h : R} {t : ℝ} (ht : t ∈ spectrum ℝ h) : |t| ≤ ‖h‖ := by
  simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ht

omit [CStarRing R] [StarModule ℝ R] [Nontrivial R] in
theorem pos_of_norm_sub_le {h : R} (hh : IsSelfAdjoint h) {c : ℝ}
    (hc : ‖algebraMap ℝ R c - h‖ ≤ c) : Pos h := by
  refine ⟨hh, fun t ht => ?_⟩
  have hmem : c - t ∈ spectrum ℝ (algebraMap ℝ R c - h) := by
    rw [← spectrum.singleton_sub_eq]
    exact Set.sub_mem_sub (Set.mem_singleton c) ht
  have h1 := (abs_le_norm_of_mem_spectrum hmem).trans hc
  have h2 := le_abs_self (c - t)
  show 0 ≤ t
  linarith

theorem Pos.norm_sub_le (hR : SpecReal R) {h : R} (hp : Pos h) {c : ℝ} (hc : ‖h‖ ≤ c) :
    ‖algebraMap ℝ R c - h‖ ≤ c := by
  have hk : IsSelfAdjoint (algebraMap ℝ R c - h) :=
    (IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all c)).sub hp.1
  obtain ⟨t, ht, htn⟩ := exists_mem_spectrum_abs_eq_norm hR hk
  rw [← spectrum.singleton_sub_eq] at ht
  obtain ⟨x, hx, u, hu, hxu⟩ := Set.mem_sub.mp ht
  rw [Set.mem_singleton_iff] at hx
  subst hx hxu
  have hu0 : 0 ≤ u := hp.2 hu
  have hu1 := (le_abs_self u).trans (abs_le_norm_of_mem_spectrum hu)
  rw [← htn, abs_of_nonneg (by linarith)]
  linarith

theorem pos_iff_norm_sub_le (hR : SpecReal R) {h : R} (hh : IsSelfAdjoint h) {c : ℝ}
    (hc : ‖h‖ ≤ c) : Pos h ↔ ‖algebraMap ℝ R c - h‖ ≤ c :=
  ⟨fun hp => hp.norm_sub_le hR hc, pos_of_norm_sub_le hh⟩

omit [CStarRing R] [Nontrivial R] in
theorem pos_algebraMap_norm_sub {h : R} (hh : IsSelfAdjoint h) :
    Pos (algebraMap ℝ R ‖h‖ - h) :=
  pos_of_norm_sub_le ((IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all _)).sub hh)
    (c := ‖h‖) (by rw [sub_sub_cancel])

omit [CStarRing R] [Nontrivial R] in
theorem pos_algebraMap {c : ℝ} (hc : 0 ≤ c) : Pos (algebraMap ℝ R c) :=
  pos_of_norm_sub_le (IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all c)) (c := c)
    (by rw [sub_self, norm_zero]; exact hc)

theorem Pos.add (hR : SpecReal R) {h k : R} (hp : Pos h) (hq : Pos k) : Pos (h + k) := by
  refine pos_of_norm_sub_le (hp.1.add hq.1) (c := ‖h‖ + ‖k‖) ?_
  calc ‖algebraMap ℝ R (‖h‖ + ‖k‖) - (h + k)‖
      = ‖(algebraMap ℝ R ‖h‖ - h) + (algebraMap ℝ R ‖k‖ - k)‖ := by
        rw [map_add]; congr 1; abel
    _ ≤ ‖algebraMap ℝ R ‖h‖ - h‖ + ‖algebraMap ℝ R ‖k‖ - k‖ := norm_add_le _ _
    _ ≤ ‖h‖ + ‖k‖ := add_le_add (hp.norm_sub_le hR le_rfl) (hq.norm_sub_le hR le_rfl)

theorem Pos.smul (hR : SpecReal R) {h : R} (hp : Pos h) {r : ℝ} (hr : 0 ≤ r) : Pos (r • h) := by
  refine pos_of_norm_sub_le (IsSelfAdjoint.smul (IsSelfAdjoint.all r) hp.1) (c := r * ‖h‖) ?_
  have heq : algebraMap ℝ R (r * ‖h‖) - r • h = r • (algebraMap ℝ R ‖h‖ - h) := by
    rw [smul_sub, Algebra.smul_def r (algebraMap ℝ R ‖h‖), ← map_mul]
  rw [heq, norm_smul, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (hp.norm_sub_le hR le_rfl) hr

theorem pos_mul_self (hR : SpecReal R) {h : R} (hh : IsSelfAdjoint h) : Pos (h * h) :=
  ⟨isSelfAdjoint_mul_self hh, fun _ ht => spectrum_mul_self_nonneg hR hh ht⟩

omit [CStarRing R] [StarModule ℝ R] [CompleteSpace R] [NormOneClass R] [Nontrivial R] in
theorem pos_of_isUnit {x : R} (hx : IsSelfAdjoint x)
    (hu : ∀ c : ℝ, 0 < c → IsUnit (algebraMap ℝ R c + x)) : Pos x := by
  refine ⟨hx, fun t ht => ?_⟩
  by_contra hlt
  have hlt' : t < 0 := lt_of_not_ge hlt
  apply spectrum.mem_iff.mp ht
  have := (hu (-t) (neg_pos.mpr hlt')).neg
  convert this using 1
  rw [map_neg]
  abel

theorem Pos.sqrt (hR : SpecReal R) {h : R} (hp : Pos h) :
    ∃ s : R, Pos s ∧ s * s = h ∧ ∀ d : R, Commute d h → Commute d s := by
  have hc : ‖algebraMap ℝ R (‖h‖ + 1) - h‖ ≤ ‖h‖ + 1 := hp.norm_sub_le hR (by linarith)
  obtain ⟨s, hs, hss, hsn, hcomm⟩ :=
    exists_sqrt_of_norm_sub_le hp.1 (by positivity) hc
  exact ⟨s, pos_of_norm_sub_le hs hsn, hss, hcomm⟩

theorem Pos.norm_le (hR : SpecReal R) {h k : R} (hp : Pos h) (hq : Pos (k - h)) :
    ‖h‖ ≤ ‖k‖ := by
  have hk : Pos k := by simpa using hp.add hR hq
  have h2 : Pos (algebraMap ℝ R ‖k‖ - h) := by
    have := (pos_algebraMap_norm_sub hk.1).add hR hq
    rwa [sub_add_sub_cancel] at this
  obtain ⟨t, ht, htn⟩ := exists_mem_spectrum_abs_eq_norm hR hp.1
  have ht0 : 0 ≤ t := hp.2 ht
  have hmem : ‖k‖ - t ∈ spectrum ℝ (algebraMap ℝ R ‖k‖ - h) := by
    rw [← spectrum.singleton_sub_eq]
    exact Set.sub_mem_sub (Set.mem_singleton _) ht
  have h3 : 0 ≤ ‖k‖ - t := h2.2 hmem
  rw [← htn, abs_of_nonneg ht0]
  linarith

end Generic

section Unitization

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] [CompleteSpace A]

local notation "Ã" => Unitization ℝ A

omit [CStarRing A] [CompleteSpace A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] in
theorem isSelfAdjoint_inr {a : A} (ha : IsSelfAdjoint a) : IsSelfAdjoint (a : Ã) := by
  rw [IsSelfAdjoint, ← Unitization.inr_star, ha.star_eq]

omit [CStarRing A] [CompleteSpace A] [StarRing A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] in
theorem mul_inr_eq (x : Ã) (b : A) : x * (b : Ã) = ((x.fst • b + x.snd * b : A) : Ã) := by
  ext <;> simp

omit [CStarRing A] [CompleteSpace A] [StarRing A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] in
theorem inr_mul_eq (x : Ã) (b : A) : (b : Ã) * x = ((x.fst • b + b * x.snd : A) : Ã) := by
  ext <;> simp [add_comm]

omit [CompleteSpace A] in
theorem pos_inr_star_mul_self (hA : IsCStar ℝ A) (b : A) : Pos ((star b * b : A) : Ã) :=
  pos_of_isUnit (isSelfAdjoint_inr (IsSelfAdjoint.star_mul_self b))
    fun _ hc => isUnit_algebraMap_add_star_mul_self hA hc b

theorem isPos_iff_pos (hA : IsCStar ℝ A) {a : A} : IsPos a ↔ Pos (a : Ã) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact pos_inr_star_mul_self hA c
  · intro hp
    obtain ⟨s, hs, hss, -⟩ := hp.sqrt (specReal_unitization hA)
    have hfst : s.fst = 0 := by
      have := congrArg (fun x : Ã => x.fst) hss
      simpa using this
    have hsnd : star s.snd = s.snd := by
      have := congrArg (fun x : Ã => x.snd) hs.1
      simpa using this
    refine ⟨s.snd, ?_⟩
    have := congrArg (fun x : Ã => x.snd) hss
    simp only [Unitization.snd_mul, hfst, zero_smul, zero_add, Unitization.snd_inr] at this
    rw [hsnd]
    exact this.symm

theorem IsPos.add_of_real (hA : IsCStar ℝ A) {a b : A} (ha : IsPos a) (hb : IsPos b) :
    IsPos (a + b) := by
  rw [isPos_iff_pos hA] at ha hb ⊢
  rw [Unitization.inr_add]
  exact ha.add (specReal_unitization hA) hb

theorem IsPos.norm_le_of_real (hA : IsCStar ℝ A) {a b : A} (ha : IsPos a) (hab : IsPos (b - a)) :
    ‖a‖ ≤ ‖b‖ := by
  rw [isPos_iff_pos hA] at ha hab
  rw [Unitization.inr_sub] at hab
  have := ha.norm_le (specReal_unitization hA) hab
  rwa [Unitization.norm_inr, Unitization.norm_inr] at this

theorem IsPos.conj_le_of_real (hA : IsCStar ℝ A) {a : A} (ha : IsPos a) (c : A) :
    IsPos (‖a‖ • (star c * c) - star c * a * c) := by
  have hR := specReal_unitization hA
  have hsa : IsSelfAdjoint (a : Ã) := ((isPos_iff_pos hA).mp ha).1
  have hk := pos_algebraMap_norm_sub (R := Ã) hsa
  rw [Unitization.norm_inr] at hk
  obtain ⟨s, hs, hss, -⟩ := hk.sqrt hR
  set d : A := s.fst • c + s.snd * c
  refine ⟨d, Unitization.inr_injective (R := ℝ) ?_⟩
  have h1 : ((‖a‖ • (star c * c) - star c * a * c : A) : Ã) =
      star (c : Ã) * (algebraMap ℝ Ã ‖a‖ - (a : Ã)) * (c : Ã) := by
    ext <;> simp [Unitization.algebraMap_eq_inl, mul_sub, sub_mul, mul_assoc,
      mul_smul_comm]
  rw [h1, ← hss, Unitization.inr_mul, Unitization.inr_star, ← mul_inr_eq]
  rw [star_mul s (c : Ã), hs.1.star_eq]
  noncomm_ring

end Unitization

end Bost.KK.RealCStar
