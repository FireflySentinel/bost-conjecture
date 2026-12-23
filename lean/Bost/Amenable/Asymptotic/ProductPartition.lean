module

public import Bost.Amenable.Asymptotic.ProductWeights
public import Bost.Amenable.Asymptotic.ProductNormalizer
public import Bost.Amenable.Asymptotic.ModuleAction
public import Bost.Analytic.KasparovCompactIdeal
public import Bost.LocallyCompact.KasparovEquivariantSeparableSelection

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped CStarAlgebra

namespace Bost.Asymptotic

open Analytic OAI.Pureness

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B}
  (E : EquivariantHilbertModule β) [E.StronglyContinuous] [SeparableSpace E.hilbert.V]

local notation "D" => E.hilbert.adjointable

theorem exists_productPartition {A : Type*} [NonUnitalCStarAlgebra A] [SeparableSpace A]
    (αA : IsometricAction ℂ G A) [αA.StronglyContinuous] (φ : A →⋆ₙₐ[ℂ] D)
    (hφg : ∀ g a, E.translate g (φ a) = φ (αA g a)) (P Q : D)
    (hP : Continuous fun g : G => E.translate g P) (hQ : Continuous fun g : G => E.translate g Q)
    (hPl : ∀ a, P * φ a ∈ range φ) (hPr : ∀ a, φ a * P ∈ range φ) (hP2 : P * P - P ∈ range φ)
    (hPs : star P - P ∈ range φ) (hPg : ∀ g, E.translate g P - P ∈ range φ)
    (hQc : ∀ a, (Q * φ a - φ a * Q).val ∈ E.hilbert.compactOperators)
    (hQ2 : ∀ a, (φ a * (Q * Q - Q)).val ∈ E.hilbert.compactOperators)
    (hQs : ∀ a, (φ a * (star Q - Q)).val ∈ E.hilbert.compactOperators)
    (hQg : ∀ g a, (φ a * (E.translate g Q - Q)).val ∈ E.hilbert.compactOperators) :
    ∃ m n : D, ProductData (multiplierAction E)
      (fun x => x.val ∈ E.hilbert.compactOperators) m n P Q ∧
      ∀ a, (m * φ a).val ∈ E.hilbert.compactOperators := by
  let : PartialOrder B := CStarAlgebra.spectralOrder _
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := MeasureTheory.Measure.haar
  let : PartialOrder D := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
  let αD := multiplierAction E
  let K := E.hilbert.compactClosedStarIdeal
  have hK (x : D) : x ∈ K.ideal ↔ x.val ∈ E.hilbert.compactOperators := E.hilbert.mem_compactIdeal x
  have hKJ (x : D) : x ∈ E.hilbert.compactIdeal ↔ x.val ∈ E.hilbert.compactOperators :=
    E.hilbert.mem_compactIdeal x
  have hKs (c : ℂ) (x : D) (hx : x ∈ K.ideal) : c • x ∈ K.ideal :=
    (hK _).mpr (E.hilbert.compactOperators.smul_mem c ((hK x).mp hx))
  have hKg (g : G) (x : D) (hx : x ∈ K.ideal) : αD g x ∈ K.ideal :=
    (hK _).mpr (E.translate_mem_compact g ((hK x).mp hx))
  have hφg' (g : G) (a : A) : αD g (φ a) = φ (αA g a) := hφg g a
  let R := productSubalgebra αD φ K
  let I := productIdeal αD φ K
  let ξ := productSubalgebraAction αD αA φ K hKg hφg'
  let : PartialOrder R := CStarAlgebra.spectralOrder _
  let : StarOrderedRing R := CStarAlgebra.spectralOrderedRing _
  have hQc' (a : A) : Q * φ a - φ a * Q ∈ K.ideal := (hK _).mpr (hQc a)
  have hPR : P ∈ R := mem_productSubalgebra_of_multiplier αD φ K P hP hPl hPs
  have hQR : Q ∈ R := mem_productSubalgebra_of_quasicommute αD φ K Q hQ hQc'
  let φR : R →⋆ₐ[ℂ] D := R.subtype
  let ψ (a : A) : R := ⟨φ a, map_mem_productSubalgebra αD αA φ K hφg' a⟩
  have hψc : Continuous ψ := (AddMonoidHomClass.continuous_of_bound φ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm).subtype_mk _
  have hQ2c : Continuous fun g : G => αD g Q - Q := Continuous.sub hQ continuous_const
  let S : Set D := range (fun g : G => αD g Q - Q) ∪ {Q * Q - Q, star Q - Q, P * Q - Q * P}
  have hQQ : Q * Q - Q ∈ contElems αD := sub_mem (mul_mem hQR.2 hQR.2) hQR.2
  have hQQs : star Q - Q ∈ contElems αD := sub_mem (star_mem hQR.2) hQR.2
  have hPQ : P * Q - Q * P ∈ contElems αD :=
    sub_mem (mul_mem hPR.2 hQR.2) (mul_mem hQR.2 hPR.2)
  have hSn : ∀ z ∈ S, z ∈ E.normContinuousEndomorphisms := by
    rintro z (⟨g, rfl⟩ | rfl | rfl | rfl)
    · exact sub_mem (contElemsTranslate αD g ⟨Q, hQR.2⟩).property hQR.2
    · exact hQQ
    · exact hQQs
    · exact hPQ
  have hφS : ∀ (a : A) z, z ∈ S → φ a * z ∈ K.ideal := by
    rintro a z (⟨g, rfl⟩ | rfl | rfl | rfl)
    · exact (hK _).mpr (hQg g a)
    · exact (hK _).mpr (hQ2 a)
    · exact (hK _).mpr (hQs a)
    · obtain ⟨c, hc⟩ := hPr a
      have h1 : φ c * Q - Q * φ c ∈ K.ideal := by
        have h := K.ideal.neg_mem (hQc' c)
        rwa [neg_sub] at h
      have h2 : (Q * φ a - φ a * Q) * P ∈ K.ideal := K.ideal.mul_mem_right _ _ (hQc' a)
      have e : φ a * (P * Q - Q * P) =
          (φ c * Q - Q * φ c) + (Q * φ a - φ a * Q) * P := by
        rw [mul_sub, ← mul_assoc, ← hc, sub_mul, mul_assoc Q (φ a), ← hc, mul_assoc (φ a) Q]
        abel
      rw [e]
      exact K.ideal.add_mem h1 h2
  have hB : ∀ x ∈ I.ideal, ∀ z ∈ S, φR x * z ∈ E.hilbert.compactIdeal := by
    intro x hx z hz
    exact mul_mem_of_star_mem_leftIdealClosure φ K hKs z x.val (fun a => hφS a z hz)
      ((mem_productIdeal αD φ K x).mp hx).2
  have hF : ∀ x ∈ range ψ, x ∈ I.ideal := by
    rintro x ⟨a, rfl⟩
    refine (mem_productIdeal αD φ K _).mpr ⟨mem_leftIdealClosure_of_mem_range φ K _ ⟨a, rfl⟩, ?_⟩
    change star (φ a) ∈ (leftIdealClosure φ K).submodule
    rw [← map_star]
    exact mem_leftIdealClosure_of_mem_range φ K _ ⟨_, rfl⟩
  have hSsep : IsSeparable S :=
    (isSeparable_range hQ2c).union (Set.toFinite _).isSeparable
  let PR : R := ⟨P, hPR⟩
  let QR : R := ⟨Q, hQR⟩
  obtain ⟨m, k, hm, hk, hmk, hmC, hkC, hEq, hkF, hmS, hmT⟩ :=
    E.exists_haarTechnicalPartitionOn μ ξ φR (fun g x => rfl) I
      (productSubalgebraAction_mem_productIdeal αD αA φ K hKg hφg') (range ψ) {PR, QR} S
      (isSeparable_range hψc) (Set.toFinite _).isSeparable hSsep ⟨_, ⟨0, rfl⟩⟩ ⟨PR, Or.inl rfl⟩
      ⟨_, Or.inr (Or.inl rfl)⟩ hF hB hSn
  have hkφ (y : D) (hy : y ∈ range φ) : k * y ∈ K.ideal := by
    obtain ⟨a, rfl⟩ := hy
    exact hkF (ψ a) ⟨a, rfl⟩
  have hmcom (X : R) (hX : X ∈ ({PR, QR} : Set R)) : m * X.val - X.val * m ∈ K.ideal := hmT X hX
  obtain ⟨M, N, hMN, hM⟩ := exists_productData_of_weights αD K hKg hK m k P Q hm hk hmk hmC
    (fun g => hEq g) hP hQ (hkφ _ hP2) (hkφ _ hPs) (fun g => hkφ _ (hPg g))
    (hmS _ (Or.inr (Or.inl rfl))) (hmS _ (Or.inr (Or.inr (Or.inl rfl))))
    (fun g => hmS _ (Or.inl ⟨g, rfl⟩)) (hmS _ (Or.inr (Or.inr (Or.inr rfl))))
    (hmcom PR (Or.inl rfl)) (hmcom QR (Or.inr rfl))
  exact ⟨M, N, hMN, fun a => hM _ (hkφ _ ⟨a, rfl⟩)⟩

end Bost.Asymptotic
