module

public import Bost.Amenable.Asymptotic.ProductPath
public import Bost.Amenable.Asymptotic.QuotientTranslate
public import Bost.Amenable.Asymptotic.ContinuousSection

@[expose] public section

noncomputable section
open Set Filter Topology Real
open scoped unitInterval

namespace Bost.Asymptotic

open OAI.Pureness

variable {G D : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra D]
  (αD : IsometricAction ℂ G D) [αD.PreservesStar]

structure ProductData (C : D → Prop) (m n p r : D) : Prop where
  positive_left : ∃ b, m = star b * b
  positive_right : ∃ b, n = star b * b
  square : m * m + n * n = 1
  commute : Commute m n
  commute_left_first : C (m * p - p * m)
  commute_left_second : C (m * r - r * m)
  commute_right_first : C (n * p - p * n)
  commute_right_second : C (n * r - r * n)
  square_first : C (m * (p * p - p))
  adjoint_first : C (m * (star p - p))
  square_second : C (n * (r * r - r))
  adjoint_second : C (n * (star r - r))
  commutator : C (n * (p * r - r * p))
  continuous_left : Continuous fun g : G => αD g m
  continuous_right : Continuous fun g : G => αD g n
  invariant_left (g : G) : C (αD g m - m)
  invariant_right (g : G) : C (αD g n - n)
  invariant_first (g : G) : C (m * (αD g p - p))
  invariant_second (g : G) : C (n * (αD g r - r))
  continuous_first : Continuous fun g : G => m * (αD g p - p)
  continuous_second : Continuous fun g : G => n * (αD g r - r)

omit [TopologicalSpace G] [αD.PreservesStar] in
theorem action_mul_sub (a x : D) (g : G) :
    αD g (a * x) - a * x = (αD g a - a) * αD g x + a * (αD g x - x) := by
  rw [map_mul (αD g), sub_mul, mul_sub]
  abel

theorem mul_mem_contElems [ContinuousMul G] [ContinuousInv G] (a x : D)
    (ha : Continuous fun g : G => αD g a) (hx : Continuous fun g : G => a * (αD g x - x)) :
    a * x ∈ contElems αD := by
  refine mem_contElems_of_tendsto αD _ ?_
  have h1 : Tendsto (fun g : G => (αD g a - a) * αD g x) (𝓝 1) (𝓝 0) := by
    have e : αD 1 a = a := DFunLike.congr_fun (map_one αD.toMonoidHom) a
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp (ha.tendsto 1)).mul_const ‖x‖
    rw [zero_mul, e] at h
    refine squeeze_zero_norm (fun g => (norm_mul_le _ _).trans_eq ?_) h
    rw [αD.norm_toMonoidHom]
  have h2 : Tendsto (fun g : G => a * (αD g x - x)) (𝓝 1) (𝓝 0) := by
    have e : αD 1 x = x := DFunLike.congr_fun (map_one αD.toMonoidHom) x
    have h := hx.tendsto 1
    rwa [e, sub_self, mul_zero] at h
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3.congr fun g => (action_mul_sub αD a x g).symm

theorem continuous_action_of_mem_contElems (Γ : C(I, D)) (hΓ : ∀ s, Γ s ∈ contElems αD) :
    Continuous fun z : G × I => αD z.1 (Γ z.2) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun z : G × I => ‖Γ z.2 - Γ z₀.2‖) (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((Γ.continuous.comp continuous_snd).tendsto z₀)
  have h2 : Tendsto (fun z : G × I => ‖αD z.1 (Γ z₀.2) - αD z₀.1 (Γ z₀.2)‖) (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (((hΓ z₀.2 : Continuous fun g : G => αD g (Γ z₀.2)).comp continuous_fst).tendsto z₀)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3
  refine (norm_sub_le_norm_sub_add_norm_sub _ (αD z.1 (Γ z₀.2)) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub, αD.norm_toMonoidHom]

theorem exists_liftedPath (K : ClosedStarIdeal D) (hKD : ∀ x ∈ K.ideal, x ∈ contElems αD)
    (F₀ F₁ : D) (hF₁ : F₁ ∈ contElems αD) [PartialOrder K.Quotient] [StarOrderedRing K.Quotient]
    (γ : Path (K.quotientStarHom F₀) (K.quotientStarHom F₁))
    (hγ : ∀ s, γ s ∈ (contElems αD).map K.quotientStarHom) :
    ∃ Γ : C(I, D), Γ 0 = F₀ ∧ Γ 1 = F₁ ∧ (∀ s, Γ s ∈ contElems αD) ∧
      ∀ s, K.quotientStarHom (Γ s) = γ s := by
  let q := K.quotientStarHom
  have hq' {x y : D} (hx : q x = q y) : x - y ∈ K.ideal := by
    rw [← K.quotientStarHom_eq_zero, map_sub]
    exact sub_eq_zero.mpr hx
  have hF₀D : F₀ ∈ contElems αD := by
    obtain ⟨d, hd, hdq⟩ := hγ 0
    have hk : F₀ - d ∈ K.ideal := hq' (γ.source.symm.trans hdq.symm)
    have e : F₀ = d + (F₀ - d) := by abel
    rw [e]
    exact add_mem hd (hKD _ hk)
  let C : StarSubalgebra ℂ K.Quotient := (contElems αD).map q
  have hCc : IsClosed (C : Set K.Quotient) := isClosed_quotientImage_contElems αD K
  have : CompleteSpace C := hCc.completeSpace_coe
  let T : contElems αD →L[ℂ] C :=
    (((q.toAlgHom.toLinearMap.comp (contElems αD).toSubalgebra.val.toLinearMap).mkContinuous 1
      fun x => by
        rw [one_mul]
        exact K.quotientMap_norm_le x.val).codRestrict C.toSubalgebra.toSubmodule
          fun x => ⟨x.val, x.property, rfl⟩)
  have hT : Function.Surjective (T.restrictScalars ℝ) := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨sec, hsecc, hsec⟩ := exists_continuous_rightInverse (T.restrictScalars ℝ) hT
  let δ (s : I) : contElems αD := sec ⟨γ s, hγ s⟩
  have hδ (s : I) : q (δ s).val = γ s := congrArg Subtype.val (hsec ⟨γ s, hγ s⟩)
  have hδc : Continuous fun s => (δ s).val :=
    continuous_subtype_val.comp (hsecc.comp (γ.continuous.subtype_mk _))
  let e₀ : D := F₀ - (δ 0).val
  let e₁ : D := F₁ - (δ 1).val
  have he₀ : e₀ ∈ contElems αD := sub_mem hF₀D (δ 0).property
  have he₁ : e₁ ∈ contElems αD := sub_mem hF₁ (δ 1).property
  let Γ : C(I, D) := ⟨fun s => (δ s).val + ((1 - (s : ℝ) : ℝ) : ℂ) • e₀ + ((s : ℝ) : ℂ) • e₁,
    (hδc.add ((Complex.continuous_ofReal.comp (continuous_const.sub
      continuous_subtype_val)).smul continuous_const)).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)⟩
  have hqe₀ : q e₀ = 0 := by
    change q (F₀ - (δ 0).val) = 0
    rw [map_sub, hδ, γ.source, sub_self]
  have hqe₁ : q e₁ = 0 := by
    change q (F₁ - (δ 1).val) = 0
    rw [map_sub, hδ, γ.target, sub_self]
  refine ⟨Γ, ?_, ?_, fun s => ?_, fun s => ?_⟩
  · change (δ 0).val + ((1 - ((0 : I) : ℝ) : ℝ) : ℂ) • (F₀ - (δ 0).val) +
      (((0 : I) : ℝ) : ℂ) • e₁ = F₀
    rw [Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul,
      add_zero, add_sub_cancel]
  · change (δ 1).val + ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) • e₀ +
      (((1 : I) : ℝ) : ℂ) • (F₁ - (δ 1).val) = F₁
    rw [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_one,
      one_smul, add_sub_cancel]
  · exact add_mem (add_mem (δ s).property (SMulMemClass.smul_mem _ he₀))
      (SMulMemClass.smul_mem _ he₁)
  · change q ((δ s).val + ((1 - (s : ℝ) : ℝ) : ℂ) • e₀ + ((s : ℝ) : ℂ) • e₁) = γ s
    rw [map_add, map_add, map_smul, map_smul, hqe₀, hqe₁, smul_zero, smul_zero, add_zero,
      add_zero, hδ]

theorem exists_productOperatorPath [ContinuousMul G] [ContinuousInv G] (K : ClosedStarIdeal D)
    (hKD : ∀ x ∈ K.ideal, x ∈ contElems αD) (hKg : ∀ g, ∀ x ∈ K.ideal, αD g x ∈ K.ideal)
    {C : D → Prop} (hC : ∀ x, x ∈ K.ideal ↔ C x) {m n p r : D} (h : ProductData αD C m n p r) :
    ∃ Γ : C(I, D),
      Γ 0 = (cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1) * p * r + 1 ∧
      Γ 1 = m * (2 * p - 1) + Complex.I • (n * (2 * r - 1)) ∧
      (∀ s, Γ s ∈ contElems αD) ∧ (∀ s, C (star (Γ s) * Γ s - 1)) ∧
      (∀ s, C (Γ s * star (Γ s) - 1)) ∧ ∀ (g : G) s, C (αD g (Γ s) - Γ s) := by
  let : PartialOrder D := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
  let : PartialOrder K.Quotient := CStarAlgebra.spectralOrder _
  let : StarOrderedRing K.Quotient := CStarAlgebra.spectralOrderedRing _
  let q := K.quotientStarHom
  have hqc : Continuous q := K.quotientStarHom_continuous
  have hq0 {x : D} (hx : C x) : q x = 0 := K.quotientStarHom_eq_zero.mpr ((hC x).mpr hx)
  have hqC {x : D} (hx : q x = 0) : C x := (hC x).mp (K.quotientStarHom_eq_zero.mp hx)
  have hq {x y : D} (hx : C (x - y)) : q x = q y := by
    rw [← sub_eq_zero, ← map_sub]
    exact hq0 hx
  choose τ hτc hτq using fun g => exists_quotientTranslate αD K g (hKg g)
  have hcomm {a b : D} (hab : C (a * b - b * a)) : Commute (q a) (q b) := by
    change q a * q b = q b * q a
    rw [← map_mul, ← map_mul]
    exact hq hab
  have hzero {x : D} (hx : C x) {y : K.Quotient} (e : q x = y) : y = 0 := e ▸ hq0 hx
  have hm : 0 ≤ q m := by
    obtain ⟨b, hb⟩ := h.positive_left
    rw [hb, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hn : 0 ≤ q n := by
    obtain ⟨b, hb⟩ := h.positive_right
    rw [hb, map_mul, map_star]
    exact star_mul_self_nonneg _
  obtain ⟨γ, hγ⟩ := exists_unitary_path_product (q m) (q n) (q p) (q r) hm hn
    (by rw [← map_mul, ← map_mul, ← map_add, h.square, map_one]) (h.commute.map q)
    (hcomm h.commute_left_first) (hcomm h.commute_left_second) (hcomm h.commute_right_first)
    (hcomm h.commute_right_second)
    (hzero h.square_first (by rw [map_mul, map_sub, map_mul]))
    (hzero h.adjoint_first (by rw [map_mul, map_sub, map_star]))
    (hzero h.square_second (by rw [map_mul, map_sub, map_mul]))
    (hzero h.adjoint_second (by rw [map_mul, map_sub, map_star]))
    (hzero h.commutator (by rw [map_mul, map_sub, map_mul, map_mul]))
  have hXmem : m * p ∈ contElems αD := mul_mem_contElems αD m p h.continuous_left h.continuous_first
  have hYmem : n * r ∈ contElems αD :=
    mul_mem_contElems αD n r h.continuous_right h.continuous_second
  have hmD : m ∈ contElems αD := h.continuous_left
  have hnD : n ∈ contElems αD := h.continuous_right
  let W : StarSubalgebra ℂ K.Quotient := (contElems αD).map q
  have hWc : IsClosed (W : Set K.Quotient) := isClosed_quotientImage_contElems αD K
  have hWm (x : D) (hx : x ∈ contElems αD) : q x ∈ W := ⟨x, hx, rfl⟩
  have hgenW : (StarAlgebra.adjoin ℂ {q m, q n, q m * q p, q n * q r}).topologicalClosure ≤ W := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hWc
    rintro x (rfl | rfl | rfl | rfl)
    · exact hWm m hmD
    · exact hWm n hnD
    · rw [← map_mul]
      exact hWm _ hXmem
    · rw [← map_mul]
      exact hWm _ hYmem
  have hfix (g : G) : (StarAlgebra.adjoin ℂ
      {q m, q n, q m * q p, q n * q r}).topologicalClosure ≤ StarAlgHom.equalizer (τ g)
        (StarAlgHom.id ℂ K.Quotient) := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
      (isClosed_eq (hτc g) continuous_id)
    have hXg (a x : D) (ha : C (αD g a - a)) (hx : C (a * (αD g x - x))) :
        τ g (q a * q x) = q a * q x := by
      rw [← map_mul, hτq]
      refine hq ((hC _).mp ?_)
      rw [action_mul_sub αD a x g]
      exact K.ideal.add_mem (K.ideal.mul_mem_right _ _ ((hC _).mpr ha)) ((hC _).mpr hx)
    rintro x (rfl | rfl | rfl | rfl)
    · exact (hτq g m).trans (hq (h.invariant_left g))
    · exact (hτq g n).trans (hq (h.invariant_right g))
    · exact hXg m p (h.invariant_left g) (h.invariant_first g)
    · exact hXg n r (h.invariant_right g) (h.invariant_second g)
  let F₀ : D := (cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1) * p * r + 1
  let F₁ : D := m * (2 * p - 1) + Complex.I • (n * (2 * r - 1))
  have hF₀ : q F₀ = (cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) (q m) - 1) *
      q p * q r + 1 := by
    have hmsa : IsSelfAdjoint m := by
      obtain ⟨b, hb⟩ := h.positive_left
      rw [hb]
      exact IsSelfAdjoint.star_mul_self b
    have : IsStarNormal m := hmsa.isStarNormal
    have : IsStarNormal (q m) := (hmsa.map q).isStarNormal
    have e := StarAlgHom.map_cfc (S := ℂ) q
      (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m
      (Continuous.continuousOn (by fun_prop)) hqc inferInstance inferInstance
    change q ((cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) m - 1) * p * r + 1) = _
    rw [map_add, map_mul, map_mul, map_sub, map_one, e]
  have hF₁ : q F₁ = q m * (2 * q p - 1) + Complex.I • (q n * (2 * q r - 1)) := by
    change q (m * (2 * p - 1) + Complex.I • (n * (2 * r - 1))) = _
    rw [map_add, map_smul, map_mul, map_mul, map_sub, map_sub, map_mul, map_mul, map_one,
      map_ofNat]
  have hF₁D : F₁ ∈ contElems αD := by
    have h2 : (2 : D) ∈ contElems αD := ofNat_mem _ 2
    have e : F₁ = 2 * (m * p) - m + Complex.I • (2 * (n * r) - n) := by
      have e (a b : D) : a * (2 * b - 1) = 2 * (a * b) - a := by
        rw [mul_sub, mul_one, two_mul, two_mul, mul_add]
      change m * (2 * p - 1) + Complex.I • (n * (2 * r - 1)) = _
      rw [e, e]
    rw [e]
    exact add_mem (sub_mem (mul_mem h2 hXmem) hmD)
      (SMulMemClass.smul_mem _ (sub_mem (mul_mem h2 hYmem) hnD))
  let γ' : Path (q F₀) (q F₁) := γ.cast hF₀ hF₁
  have hγ' (s : I) : γ' s = γ s := rfl
  have hKD' : ∀ x ∈ K.ideal, x ∈ contElems αD := hKD
  obtain ⟨Γ, h0, h1, hΓD, hΓq⟩ := exists_liftedPath αD K hKD' F₀ F₁ hF₁D γ'
    fun s => hgenW (hγ s).2
  refine ⟨Γ, h0, h1, hΓD, fun s => hqC ?_, fun s => hqC ?_, fun g s => hqC ?_⟩
  · rw [map_sub, map_mul, map_star, map_one, hΓq, hγ', sub_eq_zero]
    exact (Unitary.mem_iff.mp (hγ s).1).1
  · rw [map_sub, map_mul, map_star, map_one, hΓq, hγ', sub_eq_zero]
    exact (Unitary.mem_iff.mp (hγ s).1).2
  · have e : τ g (γ s) = γ s := hfix g (hγ s).2
    rw [map_sub, ← hτq, hΓq, hγ', e, sub_self]

end Bost.Asymptotic
