module

public import Bost.KK.Homomorphism
public import Bost.KK.Group.CycleEquiv

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic.KasparovCycle

section HomEquiv

variable {𝕜 : Type} {G B C : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}

omit [CStarRing B] in
theorem homomorphismWitness_norm {c : KasparovCycle β γ} {U : c.E.hilbert.V →L[𝕜] C}
    (hU : ∀ v w, star (U v) * U w = c.E.hilbert.inner v w) (v : c.E.hilbert.V) : ‖U v‖ = ‖v‖ := by
  have h1 : ‖U v‖ * ‖U v‖ = ‖v‖ * ‖v‖ := by
    rw [← CStarRing.norm_star_mul_self, hU, c.E.hilbert.inner_norm, pow_two]
  rcases mul_self_eq_mul_self_iff.mp h1 with h | h
  · exact h
  · have := norm_nonneg (U v)
    have := norm_nonneg v
    linarith

omit [CStarRing B] in
theorem homomorphismWitness_right {c : KasparovCycle β γ} {U : c.E.hilbert.V →L[𝕜] C}
    (hs : Function.Surjective U) (hU : ∀ v w, star (U v) * U w = c.E.hilbert.inner v w)
    (b : C) (v : c.E.hilbert.V) : U (c.E.hilbert.right b v) = U v * b := by
  have hx : ∀ x, star (U x) * (U (c.E.hilbert.right b v) - U v * b) = 0 := by
    intro x
    rw [mul_sub, hU, c.E.hilbert.inner_right, ← hU, mul_assoc, sub_self]
  obtain ⟨x, hx'⟩ := hs (U (c.E.hilbert.right b v) - U v * b)
  have h0 := hx x
  rw [hx'] at h0
  have hn : ‖U (c.E.hilbert.right b v) - U v * b‖ * ‖U (c.E.hilbert.right b v) - U v * b‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))

def homomorphismWitnessEquiv {c : KasparovCycle β γ} (U : c.E.hilbert.V →L[𝕜] C)
    (hs : Function.Surjective U) (hU : ∀ v w, star (U v) * U w = c.E.hilbert.inner v w) :
    c.E.hilbert.V ≃ₗᵢ[𝕜] C :=
  LinearIsometryEquiv.ofSurjective ⟨U.toLinearMap, homomorphismWitness_norm hU⟩ hs

omit [CStarRing B] in
theorem homomorphismWitnessEquiv_apply {c : KasparovCycle β γ} (U : c.E.hilbert.V →L[𝕜] C)
    (hs : Function.Surjective U) (hU : ∀ v w, star (U v) * U w = c.E.hilbert.inner v w)
    (v : c.E.hilbert.V) : homomorphismWitnessEquiv U hs hU v = U v := rfl

def homomorphismCycleEquiv {φ : B →⋆ₙₐ[𝕜] C} {c d : KasparovCycle β γ}
    (hc : IsHomomorphismCycle φ c) (hd : IsHomomorphismCycle φ d) :
    Bost.KK.Group.CycleEquiv c d :=
  let ec := homomorphismWitnessEquiv hc.choose hc.choose_spec.1 hc.choose_spec.2.1
  let ed := homomorphismWitnessEquiv hd.choose hd.choose_spec.1 hd.choose_spec.2.1
  have key : ∀ x, hd.choose ((ec.trans ed.symm) x) = hc.choose x := fun x =>
    (homomorphismWitnessEquiv_apply hd.choose hd.choose_spec.1 hd.choose_spec.2.1 _).symm.trans
      (ed.apply_symm_apply (ec x))
  have inj : ∀ p q, hd.choose p = hd.choose q → p = q := fun p q h => ed.injective h
  { map := (ec.trans ed.symm).toContinuousLinearEquiv
    right := fun x b => inj _ _ (by
      change hd.choose ((ec.trans ed.symm) _) = hd.choose (d.E.hilbert.right b ((ec.trans ed.symm) x))
      rw [key, homomorphismWitness_right hc.choose_spec.1 hc.choose_spec.2.1,
        homomorphismWitness_right hd.choose_spec.1 hd.choose_spec.2.1, key])
    inner := fun x y => by
      change d.E.hilbert.inner ((ec.trans ed.symm) x) ((ec.trans ed.symm) y) = _
      rw [← hd.choose_spec.2.1, key, key, hc.choose_spec.2.1]
    action := fun g x => inj _ _ (by
      change hd.choose ((ec.trans ed.symm) _) = hd.choose (d.E.act g ((ec.trans ed.symm) x))
      rw [key, hc.choose_spec.2.2.1, hd.choose_spec.2.2.1, key])
    grading := fun x => by
      rw [hc.choose_spec.2.2.2.2.1, hd.choose_spec.2.2.2.2.1]
      rfl
    representation := fun a x => inj _ _ (by
      change hd.choose ((ec.trans ed.symm) _) = hd.choose (d.representation a ((ec.trans ed.symm) x))
      rw [key, hc.choose_spec.2.2.2.1, hd.choose_spec.2.2.2.1, key])
    operator := fun x => by
      rw [hc.choose_spec.2.2.2.2.2, hd.choose_spec.2.2.2.2.2]
      change (ec.trans ed.symm) 0 = 0
      exact map_zero _ }

end HomEquiv

end Bost.Analytic.KasparovCycle

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

theorem homomorphismCycle_mk_eq {A B : GAlgebra.{u} 𝕜 G} (hB : IsCStar 𝕜 B.carrier)
    {φ : A.carrier →⋆ₙₐ[𝕜] B.carrier} {c d : GAlgebra.Cycle.{u, v, u} A B}
    (hc : KasparovCycle.IsHomomorphismCycle φ c.toKasparovCycle)
    (hd : KasparovCycle.IsHomomorphismCycle φ d.toKasparovCycle) :
    (Quotient.mk _ c : GAlgebra.KK.{u, v, u} A B) = Quotient.mk _ d := by
  have : Fact (IsCStar 𝕜 B.carrier) := ⟨hB⟩
  exact (KasparovCycle.homomorphismCycleEquiv hc hd).mk_eq

end Bost.KK
