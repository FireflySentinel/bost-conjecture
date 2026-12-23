module

public import Bost.KK.Descent.Factorization.Quasihom
public import Bost.KK.Homomorphism

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic Statement KK.Factorization


variable {𝕜 : Type} [RCLike 𝕜] {A G : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous]
  (E : EquivariantHilbertModule α) [E.StronglyContinuous]

local notation "M" => E.hilbert
local notation "D" => HilbertModule.adjointable E.hilbert

def greenProjectionRep (p : D) (hp : p*p=p) (hps : star p=p) : 𝕜 →⋆ₙₐ[𝕜] D where
  toFun z := z • p
  map_zero' := zero_smul _ _
  map_add' z w := add_smul z w p
  map_mul' z w := by rw [smul_mul_smul_comm,hp]
  map_smul' z w := smul_smul z w p |>.symm
  map_star' z := by rw [star_smul,hps]

omit [TopologicalSpace G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
  [Fact (IsCStar 𝕜 A)] [α.StronglyContinuous] [E.StronglyContinuous] in
theorem greenProjectionRep_bound (p : D) (hp : p*p=p) (hps : star p=p) (z : 𝕜) :
    ‖greenProjectionRep E p hp hps z‖ ≤ ‖z‖ := by
  have h := CStarRing.norm_star_mul_self (x := p)
  rw [hps,hp] at h
  have hle : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p]
  change ‖z • p.val‖ ≤ ‖z‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg z)).trans_eq (mul_one _)

omit [TopologicalSpace G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
  [Fact (IsCStar 𝕜 A)] [α.StronglyContinuous] [E.StronglyContinuous] in
theorem greenProjectionRep_equivariant (p : D) (hp : p*p=p) (hps : star p=p)
    (hpg : ∀ g : G, E.translate g p=p) (g : G) (z : 𝕜) :
    E.translate g (greenProjectionRep E p hp hps z) = greenProjectionRep E p hp hps z := by
  apply Subtype.ext
  change E.translateMap g (z • p.val) = z • p.val
  rw [map_smul]
  exact congrArg (fun q : D => z • q.val) (hpg g)

def greenRelativeProjectionCycle (hE : (M).CountablyGenerated) (p q : D)
    (hp : p*p=p) (hq : q*q=q) (hps : star p=p) (hqs : star q=q)
    (hpg : ∀ g : G, E.translate g p=p) (hqg : ∀ g : G, E.translate g q=q)
    (hpq : p.val-q.val ∈ (M).compactOperators) :
    ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜) α := by
  let τ : IsometricAction 𝕜 G 𝕜 := IsometricAction.trivial
  let : τ.StronglyContinuous := ⟨fun _ => continuous_const⟩
  let φ := greenProjectionRep E p hp hps
  let ψ := greenProjectionRep E q hq hqs
  have hcompact (z : 𝕜) : (φ z).val - (ψ z).val ∈ (M).compactOperators := by
    change z • p.val - z • q.val ∈ (M).compactOperators
    rw [← smul_sub]
    exact (M).compactOperators.smul_mem z hpq
  exact quasihomContinuous (α := τ) E hE φ ψ
    (greenProjectionRep_bound E p hp hps) (greenProjectionRep_bound E q hq hqs)
    (greenProjectionRep_equivariant E p hp hps hpg) (greenProjectionRep_equivariant E q hq hqs hqg) hcompact

end Bost.Criterion.Haar
