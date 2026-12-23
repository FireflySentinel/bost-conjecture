module

public import Bost.KK.Homomorphism
public import Bost.KK.Unit.RotationClass
public import Bost.KK.Uniqueness

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic

section Unit

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

namespace KasparovCycle

omit [CStarRing A] in
theorem right_mem_mixedCompact (d : KasparovCycle α β) (ξ : d.E.hilbert.V) :
    d.E.hilbert.right.flip ξ ∈
      (selfHilbertModule (𝕜 := 𝕜) (B := B)).mixedCompactOperators d.E.hilbert := by
  obtain ⟨x, hx⟩ := d.countablyGenerated
  let K := (selfHilbertModule (𝕜 := 𝕜) (B := B)).mixedCompactOperators d.E.hilbert
  let L : d.E.hilbert.V →L[𝕜] (B →L[𝕜] d.E.hilbert.V) := d.E.hilbert.right.flip
  have hs : Submodule.span 𝕜 {z | ∃ n b, d.E.hilbert.right b (x n) = z} ≤
      K.comap (L : d.E.hilbert.V →ₗ[𝕜] (B →L[𝕜] d.E.hilbert.V)) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, b, rfl⟩
    have h : L (d.E.hilbert.right b (x n)) =
        (selfHilbertModule (𝕜 := 𝕜) (B := B)).mixedRankOne d.E.hilbert (x n) (star b) := by
      apply ContinuousLinearMap.ext
      intro z
      change d.E.hilbert.right z (d.E.hilbert.right b (x n)) =
        d.E.hilbert.right (star (star b) * z) (x n)
      rw [star_star, d.E.hilbert.right_mul]
    change L (d.E.hilbert.right b (x n)) ∈ K
    rw [h]
    exact HilbertModule.mixedRankOne_mem_compact _ _ _ _
  have hclosed : IsClosed ((L : d.E.hilbert.V → (B →L[𝕜] d.E.hilbert.V)) ⁻¹' (K : Set _)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  exact closure_minimal (fun z hz => hs hz) hclosed (hx ξ)

variable [β.PreservesStar] [SeparableSpace B]
  (hB : ∀ b : B, b ∈ closure (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) : Set B))

omit [CStarRing A] in
theorem isKasparovProduct_unit (d : KasparovCycle α β) (hd : star d.operator = d.operator) :
    IsKasparovProduct d
      (selfHomomorphismCycle (α := β) β (NonUnitalStarAlgHom.id 𝕜 B) (fun _ => le_rfl)
        (fun _ _ => rfl) hB) d := by
  have hF : ∀ (T : d.E.hilbert.adjointable) (e : d.E.hilbert.V) (b : B),
      T.val (d.E.hilbert.right b e) = d.E.hilbert.right b (T.val e) :=
    fun T e b => (d.E.hilbert.isAdjoint_star T).rightLinear e b
  refine ⟨hd, star_zero _, hd, d.E.hilbert.right.flip, fun e e' η η' => ?_, ?_,
    fun a e η => (d.representation_star a).rightLinear e η, fun e η => hF d.grading e η,
    fun g e η => d.E.act_right g e η, fun e => ?_, d.operator, fun e η => hF d.operator e η,
    fun a => ⟨0, Submodule.zero_mem _, fun v => ?_⟩⟩
  · have key : ∀ b b' : B, d.E.hilbert.inner (d.E.hilbert.right b e) (d.E.hilbert.right b' e') =
        star b * (d.E.hilbert.inner e e' * b') := fun b b' => by
      rw [d.E.hilbert.inner_right_left, d.E.hilbert.inner_right]
    exact key η η'
  · obtain ⟨x, hx⟩ := d.countablyGenerated
    refine hx.mono fun z hz => Submodule.span_mono ?_ hz
    rintro _ ⟨n, b, rfl⟩
    exact ⟨(x n, b), rfl⟩
  · have hmem : (d.E.hilbert.right.flip e).comp (0 : B →L[𝕜] B) -
        d.operator.val.comp (d.E.hilbert.right.flip (d.grading.val e)) ∈
          (selfHilbertModule (𝕜 := 𝕜) (B := B)).mixedCompactOperators d.E.hilbert := by
      have h1 : d.operator.val.comp (d.E.hilbert.right.flip (d.grading.val e)) =
          d.E.hilbert.right.flip (d.operator.val (d.grading.val e)) :=
        ContinuousLinearMap.ext fun b => hF d.operator _ b
      rw [ContinuousLinearMap.comp_zero, zero_sub, h1]
      exact Submodule.neg_mem _ (right_mem_mixedCompact d _)
    exact hmem
  · have hv : ∀ y, d.E.hilbert.inner v (d.representation a y) =
        d.E.hilbert.inner (d.representation (star a) v) y := by
      intro y
      have h := d.representation_star (star a) v y
      rw [star_star] at h
      exact h.symm
    have hS : ∀ u, d.E.hilbert.inner u (d.operator.val (d.operator.val u)) =
        d.E.hilbert.inner (d.operator.val u) (d.operator.val u) := by
      intro u
      have h := d.E.hilbert.isAdjoint_star d.operator u (d.operator.val u)
      rw [hd] at h
      exact h.symm
    obtain ⟨c, hc⟩ := d.E.hilbert.inner_positive (d.operator.val (d.representation (star a) v))
    refine ⟨((Real.sqrt 2 : ℝ) : 𝕜) • c, ?_⟩
    have hr : ((Real.sqrt 2 : ℝ) : 𝕜) * ((Real.sqrt 2 : ℝ) : 𝕜) = 2 := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt zero_le_two, RCLike.ofReal_ofNat]
    have hsq : star (((Real.sqrt 2 : ℝ) : 𝕜) • c) * (((Real.sqrt 2 : ℝ) : 𝕜) • c) =
        star c * c + star c * c := by
      rw [star_smul, smul_mul_smul_comm, RCLike.star_def, RCLike.conj_ofReal, hr, two_smul]
    rw [hsq]
    change d.E.hilbert.inner v (d.representation a
        (d.operator.val (d.operator.val (d.representation (star a) v)) +
          d.operator.val (d.operator.val (d.representation (star a) v))) + 0) = _
    rw [add_zero, hv, d.E.hilbert.inner_add, hS, hc]

end KasparovCycle

namespace ContinuousKasparovCycle

variable [TopologicalSpace G] {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D]
  [NormedSpace 𝕜 D] {δ : IsometricAction 𝕜 G D} [δ.StronglyContinuous]

def homPullback (c : ContinuousKasparovCycle α β) (φ : D →⋆ₙₐ[𝕜] A) (hn : ∀ d, ‖φ d‖ ≤ ‖d‖)
    (he : ∀ g d, φ (δ g d) = α g (φ d)) : ContinuousKasparovCycle δ β where
  toKasparovCycle := c.toKasparovCycle.pullback φ hn he
  continuous_domain := inferInstance
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect d := c.continuous_equivariance_defect (φ d)

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem homPullback_id [α.StronglyContinuous] (c : ContinuousKasparovCycle α β) :
    c.homPullback (NonUnitalStarAlgHom.id 𝕜 A) (fun _ => le_rfl) (fun _ _ => rfl) = c :=
  rfl

end ContinuousKasparovCycle

end Unit

end Bost.Analytic

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

def homCycle {A B : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous] [B.action.StronglyContinuous]
    [B.action.PreservesStar] [SeparableSpace B.carrier] (hB : IsCStar 𝕜 B.carrier)
    (φ : A.carrier →⋆ₙₐ[𝕜] B.carrier) (hn : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (A.action g a) = B.action g (φ a)) : GAlgebra.Cycle.{u, v, u} A B :=
  continuousSelfHomomorphismCycle B.action φ hn he
    (RealCStar.mem_closure_span_mul_star_rclike hB)

section HomCycle

variable {A B C : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous] [B.action.StronglyContinuous]
  [C.action.StronglyContinuous] [B.action.PreservesStar] [SeparableSpace B.carrier]
  (hB : IsCStar 𝕜 B.carrier)

theorem isHomomorphismCycle_homCycle (φ : A.carrier →⋆ₙₐ[𝕜] B.carrier) (hn : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (A.action g a) = B.action g (φ a)) :
    KasparovCycle.IsHomomorphismCycle φ (homCycle hB φ hn he).toKasparovCycle :=
  selfHomomorphismCycle_isHomomorphismCycle B.action φ hn he
    (RealCStar.mem_closure_span_mul_star_rclike hB)

omit [B.action.PreservesStar] [SeparableSpace B.carrier] in
theorem isHomomorphismCycle_homCycle_homPullback (ψ : B.carrier →⋆ₙₐ[𝕜] C.carrier)
    (hn' : ∀ b, ‖ψ b‖ ≤ ‖b‖) (he' : ∀ g b, ψ (B.action g b) = C.action g (ψ b))
    [C.action.PreservesStar] [SeparableSpace C.carrier] (hC : IsCStar 𝕜 C.carrier)
    (φ : A.carrier →⋆ₙₐ[𝕜] B.carrier) (hn : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (A.action g a) = B.action g (φ a)) :
    KasparovCycle.IsHomomorphismCycle (ψ.comp φ)
      ((homCycle hC ψ hn' he').homPullback φ hn he).toKasparovCycle :=
  ⟨ContinuousLinearMap.id 𝕜 C.carrier, Function.surjective_id, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl, rfl⟩

omit [A.action.StronglyContinuous] in
theorem isKasparovProduct_homCycle_id (d : GAlgebra.Cycle.{u, v, u} A B)
    (hd : star d.operator = d.operator) :
    KasparovCycle.IsKasparovProduct d.toKasparovCycle
      (homCycle hB (NonUnitalStarAlgHom.id 𝕜 B.carrier) (fun _ => le_rfl)
        (fun _ _ => rfl)).toKasparovCycle d.toKasparovCycle :=
  KasparovCycle.isKasparovProduct_unit (RealCStar.mem_closure_span_mul_star_rclike hB)
    d.toKasparovCycle hd

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [A.action.PreservesStar] [SeparableSpace A.carrier] [C.action.PreservesStar]
  [SeparableSpace C.carrier]

omit [A.action.PreservesStar] [SeparableSpace A.carrier] in
theorem exists_isKasparovProduct_homCycle (_hA : IsCStar 𝕜 A.carrier) (hC : IsCStar 𝕜 C.carrier)
    (φ : A.carrier →⋆ₙₐ[𝕜] B.carrier) (hn : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (A.action g a) = B.action g (φ a)) (d : GAlgebra.Cycle.{u, v, u} B C)
    (hd : star d.operator = d.operator) :
    ∃ e : GAlgebra.Cycle.{u, v, u} A C,
      KasparovCycle.IsKasparovProduct (homCycle hB φ hn he).toKasparovCycle d.toKasparovCycle
        e.toKasparovCycle ∧
      (Quotient.mk _ e : GAlgebra.KK.{u, v, u} A C) = Quotient.mk _ (d.homPullback φ hn he) := by
  let : Fact (IsCStar 𝕜 B.carrier) := ⟨hB⟩
  let : Fact (IsCStar 𝕜 C.carrier) := ⟨hC⟩
  let x := homCycle (A := B) (B := B) hB (NonUnitalStarAlgHom.id 𝕜 B.carrier) (fun _ => le_rfl)
    (fun _ _ => rfl)
  have hxsa : star x.operator = x.operator := by
    change star (0 : x.E.hilbert.adjointable) = 0
    exact star_zero _
  obtain ⟨e, hp⟩ := Uniqueness.exists_isKasparovProduct_cycle x d hxsa hd
  obtain ⟨hx, _, he', T, hI, hD, hR, hgr, hG, hK, P, hP, hPos⟩ := hp
  let R : Unit.RotationData d e :=
    { creation := T
      inner := hI
      dense := hD
      rep := hR
      grading := hgr
      action := hG
      connection := hK }
  have hprod (b : B.carrier) : b ∈ closure
      (Submodule.span 𝕜 (Set.range fun p : B.carrier × B.carrier => p.1 * p.2) : Set B.carrier) := by
    have hs : Set.range (fun p : B.carrier × B.carrier => p.1 * star p.2) ⊆
        Set.range (fun p : B.carrier × B.carrier => p.1 * p.2) := by
      rintro _ ⟨⟨a,c⟩,rfl⟩
      exact ⟨(a,star c),rfl⟩
    exact closure_mono (show
      (Submodule.span 𝕜 (Set.range fun p : B.carrier × B.carrier => p.1 * star p.2) : Set B.carrier) ⊆
        (Submodule.span 𝕜 (Set.range fun p : B.carrier × B.carrier => p.1 * p.2) : Set B.carrier) from
      Submodule.span_mono hs) (RealCStar.mem_closure_span_mul_star_rclike hB b)
  have hc := R.sameClass hprod hd he'
  refine ⟨e.homPullback φ hn he, ?_, ?_⟩
  · refine ⟨hx, hd, he', T, hI, hD, ?_, hgr, hG, hK, P, hP, ?_⟩
    · exact fun a => hR (φ a)
    · intro a
      obtain ⟨k,hk,h⟩ := hPos (φ a)
      refine ⟨k,hk,?_⟩
      change KasparovCycle.IsPositiveOperator (M := e.E.hilbert)
        (e.representation (φ a) * (P.val * e.operator.val + e.operator.val * P.val) *
          e.representation (φ (star a)) + k)
      rw [map_star]
      exact h
  · exact congrArg (ContinuousKasparovHomotopyClasses.pullbackCoefficients φ hn he) hc.symm

end HomCycle

end Bost.KK
