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

structure SelectedWeights {A : Type*} [NonUnitalCStarAlgebra A] (φ : A →⋆ₙₐ[ℂ] D) (S T : Set D)
    (m n : D) : Prop where
  positive_left : ∃ b, m = star b * b
  positive_right : ∃ b, n = star b * b
  square : m * m + n * n = 1
  commute : Commute m n
  continuous_left : Continuous fun g : G => multiplierAction E g m
  continuous_right : Continuous fun g : G => multiplierAction E g n
  invariant_left (g : G) : (multiplierAction E g m - m).val ∈ E.hilbert.compactOperators
  invariant_right (g : G) : (multiplierAction E g n - n).val ∈ E.hilbert.compactOperators
  kills (a : A) : (m * φ a).val ∈ E.hilbert.compactOperators
  annihilates : ∀ z ∈ S, (n * z).val ∈ E.hilbert.compactOperators
  central_left : ∀ x ∈ T, (m * x - x * m).val ∈ E.hilbert.compactOperators
  central_right : ∀ x ∈ T, (n * x - x * n).val ∈ E.hilbert.compactOperators

theorem exists_selectedWeights {A : Type*} [NonUnitalCStarAlgebra A] [SeparableSpace A]
    (αA : IsometricAction ℂ G A) [αA.StronglyContinuous] (φ : A →⋆ₙₐ[ℂ] D)
    (hφg : ∀ g a, E.translate g (φ a) = φ (αA g a)) (S T : Set D) (hS : IsSeparable S)
    (hSn : S.Nonempty) (hSc : ∀ z ∈ S, z ∈ E.normContinuousEndomorphisms)
    (hSφ : ∀ a, ∀ z ∈ S, (φ a * z).val ∈ E.hilbert.compactOperators) (hT : T.Finite)
    (hTn : T.Nonempty) (hTc : ∀ x ∈ T, Continuous fun g : G => multiplierAction E g x)
    (hTφ : ∀ x ∈ T, (∀ a, x * φ a ∈ range φ) ∧ star x - x ∈ range φ ∨
      ∀ a, (x * φ a - φ a * x).val ∈ E.hilbert.compactOperators) :
    ∃ m n : D, SelectedWeights E φ S T m n := by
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
  have hTR : ∀ x ∈ T, x ∈ R := fun x hx => by
    rcases hTφ x hx with ⟨h1, h2⟩ | h
    · exact mem_productSubalgebra_of_multiplier αD φ K x (hTc x hx) h1 h2
    · exact mem_productSubalgebra_of_quasicommute αD φ K x (hTc x hx) fun a => (hK _).mpr (h a)
  let φR : R →⋆ₐ[ℂ] D := R.subtype
  let ψ (a : A) : R := ⟨φ a, map_mem_productSubalgebra αD αA φ K hφg' a⟩
  have hψc : Continuous ψ := (AddMonoidHomClass.continuous_of_bound φ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm).subtype_mk _
  let TR : Set R := {X | X.val ∈ T}
  have hTRf : TR.Finite := hT.preimage Subtype.val_injective.injOn
  have hTRn : TR.Nonempty := hTn.elim fun x hx => ⟨⟨x, hTR x hx⟩, hx⟩
  have hB : ∀ x ∈ I.ideal, ∀ z ∈ S, φR x * z ∈ E.hilbert.compactIdeal := by
    intro x hx z hz
    exact mul_mem_of_star_mem_leftIdealClosure φ K hKs z x.val (fun a => (hK _).mpr (hSφ a z hz))
      ((mem_productIdeal αD φ K x).mp hx).2
  have hF : ∀ x ∈ range ψ, x ∈ I.ideal := by
    rintro x ⟨a, rfl⟩
    refine (mem_productIdeal αD φ K _).mpr ⟨mem_leftIdealClosure_of_mem_range φ K _ ⟨a, rfl⟩, ?_⟩
    change star (φ a) ∈ (leftIdealClosure φ K).submodule
    rw [← map_star]
    exact mem_leftIdealClosure_of_mem_range φ K _ ⟨_, rfl⟩
  obtain ⟨m, k, hm, hk, hmk, hmC, hkC, hEq, hkF, hmS, hmT⟩ :=
    E.exists_haarTechnicalPartitionOn μ ξ φR (fun g x => rfl) I
      (productSubalgebraAction_mem_productIdeal αD αA φ K hKg hφg') (range ψ) TR S
      (isSeparable_range hψc) hTRf.isSeparable hS ⟨_, ⟨0, rfl⟩⟩ hTRn hSn hF hB hSc
  obtain ⟨τ, hτ⟩ : ∃ τ : G → K.Quotient →⋆ₐ[ℂ] K.Quotient,
      ∀ g x, τ g (K.quotientStarHom x) = K.quotientStarHom (αD g x) := by
    choose τ _ hτ using fun g => exists_quotientTranslate αD K g (hKg g)
    exact ⟨τ, hτ⟩
  let : PartialOrder K.Quotient := CStarAlgebra.spectralOrder _
  let : StarOrderedRing K.Quotient := CStarAlgebra.spectralOrderedRing _
  let q := K.quotientStarHom
  have hq0 {x : D} (hx : x ∈ K.ideal) : q x = 0 := K.quotientStarHom_eq_zero.mpr hx
  have hqC {x : D} (hx : q x = 0) : x.val ∈ E.hilbert.compactOperators :=
    (hK x).mp (K.quotientStarHom_eq_zero.mp hx)
  have hsqrt {x : D} (hx : 0 ≤ x) : q (CFC.sqrt x) = CFC.sqrt (q x) := K.quotientStarHom_sqrt hx
  have hpos (x : D) (hx : 0 ≤ x) : ∃ b : D, x = star b * b :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have hinv (x : D) (hx : 0 ≤ x) (g : G) (hg : αD g x - x ∈ K.ideal) :
      (αD g (CFC.sqrt x) - CFC.sqrt x).val ∈ E.hilbert.compactOperators := by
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
  have hzero (x y : D) (hx : 0 ≤ x) (h : x * y ∈ K.ideal) :
      (CFC.sqrt x * y).val ∈ E.hilbert.compactOperators := by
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
      (CFC.sqrt x * y - y * CFC.sqrt x).val ∈ E.hilbert.compactOperators := by
    refine hqC ?_
    have h1 : Commute (q x) (q y) := by
      change q x * q y = q y * q x
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      exact hq0 h
    have h2 : Commute (CFC.sqrt (q x)) (q y) := Commute.cfcₙ_nnreal h1 _
    rw [map_sub, map_mul, map_mul, hsqrt hx, h2.eq, sub_self]
  have hkm : k = 1 - m := eq_sub_of_add_eq' hmk
  have hsq {x : D} (hx : 0 ≤ x) : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x hx
  have hmk' : Commute k m := by
    rw [hkm]
    exact (Commute.one_left m).sub_left (Commute.refl m)
  have hkcom (X : D) (h : m * X - X * m ∈ K.ideal) : k * X - X * k ∈ K.ideal := by
    have e : k * X - X * k = -(m * X - X * m) := by
      rw [hkm, sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [e]
    exact K.ideal.neg_mem h
  have hTm (x : D) (hx : x ∈ T) : m * x - x * m ∈ K.ideal := hmT ⟨x, hTR x hx⟩ hx
  refine ⟨CFC.sqrt k, CFC.sqrt m,
    { positive_left := hpos _ (CFC.sqrt_nonneg _)
      positive_right := hpos _ (CFC.sqrt_nonneg _)
      square := by rw [hsq hk, hsq hm, add_comm, hmk]
      commute := (Commute.cfcₙ_nnreal (Commute.cfcₙ_nnreal hmk' _).symm _).symm
      continuous_left := sqrt_mem_contElems αD k hk (hkm ▸ sub_mem (one_mem _) hmC)
      continuous_right := sqrt_mem_contElems αD m hm hmC
      invariant_left := fun g => hinv k hk g (hEq g).2
      invariant_right := fun g => hinv m hm g (hEq g).1
      kills := fun a => hzero k _ hk (hkF (ψ a) ⟨a, rfl⟩)
      annihilates := fun z hz => hzero m z hm (hmS z hz)
      central_left := fun x hx => hcom k x hk (hkcom x (hTm x hx))
      central_right := fun x hx => hcom m x hm (hTm x hx) }⟩

end Bost.Asymptotic
