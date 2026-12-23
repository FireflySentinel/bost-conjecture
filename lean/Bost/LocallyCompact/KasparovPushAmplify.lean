module

public import Bost.LocallyCompact.KasparovPushCreation

@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter
open scoped Classical

namespace Bost.Analytic.CoefficientIdeal

open KK Statement

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {B C : Type u}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C]
  [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (f : B →⋆ₙₐ[𝕜] C)

variable [SeparableSpace B] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [γ.PreservesStar]
  (he : ∀ g b, f (β g b) = γ g (f b))
  (M : HilbertModule.{_,_,u} 𝕜 B)

local notation "J" => cycle f he
local notation "N" => KasparovCycle.tensorHilbert (cycle f he) M
local notation "T" => KasparovCycle.generalTensorCreation (cycle f he) M

local notation "amp" => KasparovCycle.tensorAmpHom (cycle f he) M

theorem amp_base (S : M.adjointable) (x : M.V) :
    ((amp) S).val (base f he M x) = base f he M (S.val x) := by
  have hc := isClosed_eq (((amp) S).val.continuous.comp (base f he M).continuous)
    ((base f he M).continuous.comp S.val.continuous)
  apply closure_minimal _ hc (M.right_closure Fact.out x)
  rintro _ ⟨b,rfl⟩
  change ((amp) S).val (base f he M (M.right b x)) = base f he M (S.val (M.right b x))
  rw [(M.isAdjoint_star S).rightLinear,base_right,base_right]
  exact (J).tensorAmpHom_creation M S x ⟨f b,mem f b⟩

theorem amp_creation (S : M.adjointable) (x : M.V) (a : C) :
    ((amp) S).val (creation f he M x a) = creation f he M (S.val x) a := by
  change ((amp) S).val ((N).right a (base f he M x)) = (N).right a (base f he M (S.val x))
  rw [((N).isAdjoint_star ((amp) S)).rightLinear,amp_base]

theorem amp_compact (S : M.adjointable) (hs : S.val ∈ M.compactOperators) :
    ((amp) S).val ∈ (N).compactOperators := by
  apply Amplify.mem_compact_of_intertwine (creation_inner f he M) (creation_dense f he M)
    (RealCStar.norm_map_le Fact.out f) _ ((amp) S).property hs (amp_creation f he M S)
  intro x ε hε
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := Metric.mem_closure_iff.mp (M.right_closure Fact.out x) ε hε
  exact ⟨b,by rwa [dist_eq_norm] at hb⟩

variable (E : EquivariantHilbertModule β)

theorem act_base (g : G) (x : E.hilbert.V) :
    ((J).tensorEquivariant E).act g (base f he E.hilbert x) = base f he E.hilbert (E.act g x) := by
  have hc := isClosed_eq ((((J).tensorEquivariant E).act g).continuous.comp
    (base f he E.hilbert).continuous) ((base f he E.hilbert).continuous.comp (E.act g).continuous)
  apply closure_minimal _ hc (E.hilbert.right_closure Fact.out x)
  rintro _ ⟨b,rfl⟩
  change ((J).tensorEquivariant E).act g (base f he E.hilbert (E.hilbert.right b x)) =
    base f he E.hilbert (E.act g (E.hilbert.right b x))
  rw [E.act_right,base_right,base_right]
  refine ((J).tensorEquivariant_creation E g x ⟨f b,mem f b⟩).trans ?_
  exact congrArg ((J).generalTensorCreation E.hilbert (E.act g x)) (Subtype.ext (he g b).symm)

theorem act_creation (g : G) (x : E.hilbert.V) (a : C) :
    ((J).tensorEquivariant E).act g (creation f he E.hilbert x a) =
      creation f he E.hilbert (E.act g x) (γ g a) := by
  let L := (J).tensorEquivariant E
  change L.act g (L.hilbert.right a (base f he E.hilbert x)) =
    L.hilbert.right (γ g a) (base f he E.hilbert (E.act g x))
  rw [L.act_right,act_base]

end Bost.Analytic.CoefficientIdeal
