module

public import Bost.Amenable.Asymptotic.ProductLift
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

open OAI.Pureness

variable {G D : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra D]
  (αD : IsometricAction ℂ G D) [αD.PreservesStar]

theorem sqrt_mem_contElems [PartialOrder D] [StarOrderedRing D] (x : D) (hx : 0 ≤ x)
    (h : x ∈ contElems αD) : CFC.sqrt x ∈ contElems αD := by
  have : IsClosed (contElems αD : Set D) := isClosed_contElems αD
  rw [CFC.sqrt_eq_real_sqrt x hx, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    cfc_real_eq_complex Real.sqrt (.of_nonneg hx)]
  exact StarAlgebra.elemental.le_of_mem this h (cfc_mem_elemental _ x)

theorem exists_productData_of_weights [ContinuousMul G] (K : ClosedStarIdeal D)
    (hKg : ∀ g, ∀ x ∈ K.ideal, αD g x ∈ K.ideal) {C : D → Prop} (hC : ∀ x, x ∈ K.ideal ↔ C x)
    (m k P Q : D) [PartialOrder D] [StarOrderedRing D] (hm : 0 ≤ m) (hk : 0 ≤ k) (hmk : m + k = 1)
    (hmC : m ∈ contElems αD) (hEq : ∀ g, αD g m - m ∈ K.ideal ∧ αD g k - k ∈ K.ideal)
    (hP : P ∈ contElems αD) (hQ : Q ∈ contElems αD) (hkP2 : k * (P * P - P) ∈ K.ideal)
    (hkPs : k * (star P - P) ∈ K.ideal) (hkPg : ∀ g, k * (αD g P - P) ∈ K.ideal)
    (hmQ2 : m * (Q * Q - Q) ∈ K.ideal) (hmQs : m * (star Q - Q) ∈ K.ideal)
    (hmQg : ∀ g, m * (αD g Q - Q) ∈ K.ideal) (hmPQ : m * (P * Q - Q * P) ∈ K.ideal)
    (hmP : m * P - P * m ∈ K.ideal) (hmQ : m * Q - Q * m ∈ K.ideal) :
    ∃ M N : D, ProductData αD C M N P Q ∧ ∀ y, k * y ∈ K.ideal → C (M * y) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : G → K.Quotient →⋆ₐ[ℂ] K.Quotient,
      ∀ g x, τ g (K.quotientStarHom x) = K.quotientStarHom (αD g x) := by
    choose τ hτc hτ using fun g => exists_quotientTranslate αD K g (hKg g)
    exact ⟨τ, hτ⟩
  let : PartialOrder K.Quotient := CStarAlgebra.spectralOrder _
  let : StarOrderedRing K.Quotient := CStarAlgebra.spectralOrderedRing _
  let q := K.quotientStarHom
  have hq0 {x : D} (hx : x ∈ K.ideal) : q x = 0 := K.quotientStarHom_eq_zero.mpr hx
  have hqC {x : D} (hx : q x = 0) : C x := (hC x).mp (K.quotientStarHom_eq_zero.mp hx)
  have hsqrt {x : D} (hx : 0 ≤ x) : q (CFC.sqrt x) = CFC.sqrt (q x) := K.quotientStarHom_sqrt hx
  have hkm : k = 1 - m := eq_sub_of_add_eq' hmk
  have hkcom (X : D) (h : m * X - X * m ∈ K.ideal) : k * X - X * k ∈ K.ideal := by
    have e : k * X - X * k = -(m * X - X * m) := by
      rw [hkm, sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [e]
    exact K.ideal.neg_mem h
  let M := CFC.sqrt k
  let N := CFC.sqrt m
  have hMsq : M * M = k := CFC.sqrt_mul_sqrt_self k hk
  have hNsq : N * N = m := CFC.sqrt_mul_sqrt_self m hm
  have hMN : Commute M N := by
    have h : Commute k m := by
      rw [hkm]
      exact (Commute.one_left m).sub_left (Commute.refl m)
    have h1 : Commute M m := Commute.cfcₙ_nnreal h _
    exact (Commute.cfcₙ_nnreal h1.symm _).symm
  have hpos (x : D) (hx : 0 ≤ x) : ∃ b : D, x = star b * b :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have hcontM : M ∈ contElems αD :=
    sqrt_mem_contElems αD k hk (hkm ▸ sub_mem (one_mem _) hmC)
  have hcontN : N ∈ contElems αD := sqrt_mem_contElems αD m hm hmC
  have hinv (x : D) (hx : 0 ≤ x) (g : G) (hg : αD g x - x ∈ K.ideal) :
      C (αD g (CFC.sqrt x) - CFC.sqrt x) := by
    refine hqC ?_
    have h1 : q (αD g x) = q x := by
      rw [← sub_eq_zero, ← map_sub]
      exact hq0 hg
    have hmap (y : D) (hy : 0 ≤ y) : 0 ≤ αD g y := by
      obtain ⟨b, hb⟩ := hpos y hy
      rw [hb, map_mul, IsometricAction.PreservesStar.map_star (α := αD)]
      exact star_mul_self_nonneg _
    have h3 : αD g (CFC.sqrt x) = CFC.sqrt (αD g x) := by
      refine (CFC.sqrt_unique ?_ (hmap _ (CFC.sqrt_nonneg x))).symm
      rw [← map_mul (αD g), CFC.sqrt_mul_sqrt_self x hx]
    rw [map_sub, h3, hsqrt (hmap x hx), h1, ← hsqrt hx, sub_self]
  have hzero (x y : D) (hx : 0 ≤ x) (h : x * y ∈ K.ideal) : C (CFC.sqrt x * y) := by
    refine hqC ?_
    have h1 : q x * q y = 0 := by
      rw [← map_mul]
      exact hq0 h
    have hqx : 0 ≤ q x := K.quotientStarHom_nonneg hx
    have h2 : star (CFC.sqrt (q x) * q y) * (CFC.sqrt (q x) * q y) = 0 := by
      rw [star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (q x))).star_eq, mul_assoc,
        ← mul_assoc (CFC.sqrt (q x)), CFC.sqrt_mul_sqrt_self _ hqx, h1, mul_zero]
    rw [map_mul, hsqrt hx]
    exact star_mul_self_eq_zero.mp h2
  have hcom (x y : D) (hx : 0 ≤ x) (h : x * y - y * x ∈ K.ideal) :
      C (CFC.sqrt x * y - y * CFC.sqrt x) := by
    refine hqC ?_
    have h1 : Commute (q x) (q y) := by
      change q x * q y = q y * q x
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      exact hq0 h
    have h2 : Commute (CFC.sqrt (q x)) (q y) := Commute.cfcₙ_nnreal h1 _
    rw [map_sub, map_mul, map_mul, hsqrt hx, h2.eq, sub_self]
  refine ⟨M, N,
    { positive_left := hpos M (CFC.sqrt_nonneg _)
      positive_right := hpos N (CFC.sqrt_nonneg _)
      square := by rw [hMsq, hNsq, add_comm, hmk]
      commute := hMN
      commute_left_first := hcom k P hk (hkcom P hmP)
      commute_left_second := hcom k Q hk (hkcom Q hmQ)
      commute_right_first := hcom m P hm hmP
      commute_right_second := hcom m Q hm hmQ
      square_first := hzero k _ hk hkP2
      adjoint_first := hzero k _ hk hkPs
      square_second := hzero m _ hm hmQ2
      adjoint_second := hzero m _ hm hmQs
      commutator := hzero m _ hm hmPQ
      continuous_left := hcontM
      continuous_right := hcontN
      invariant_left := fun g => hinv k hk g (hEq g).2
      invariant_right := fun g => hinv m hm g (hEq g).1
      invariant_first := fun g => hzero k _ hk (hkPg g)
      invariant_second := fun g => hzero m _ hm (hmQg g)
      continuous_first := continuous_const.mul (Continuous.sub hP continuous_const)
      continuous_second := continuous_const.mul (Continuous.sub hQ continuous_const) },
    fun y hy => hzero k y hk hy⟩

end Bost.Asymptotic
