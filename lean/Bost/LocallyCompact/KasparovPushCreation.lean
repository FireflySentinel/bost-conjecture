module

public import Bost.LocallyCompact.KasparovPushIdeal
public import Bost.LocallyCompact.KasparovPushSpan
public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.Descent.Amplify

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

def gen (p : M.V × B) := M.right p.2 p.1

omit [SeparableSpace B] in
theorem dense_gen : Dense (Submodule.span 𝕜 (range (gen M)) : Set M.V) := by
  intro x
  refine closure_mono ?_ (M.right_closure Fact.out x)
  rintro _ ⟨b,rfl⟩
  exact Submodule.subset_span ⟨(x,b),rfl⟩

def imageGen (p : M.V × B) : (N).V :=
  (T) p.1 ⟨f p.2,mem f p.2⟩

theorem inner_imageGen (p q : M.V × B) :
    (N).inner (imageGen f he M p) (imageGen f he M q) = f (M.inner (gen M p) (gen M q)) := by
  erw [imageGen,imageGen,(J).generalTensorCreation_inner M]
  change star (f p.2) * (f (M.inner p.1 q.1) * f q.2) =
    f (M.inner (M.right p.2 p.1) (M.right q.2 q.1))
  rw [M.inner_right_left,M.inner_right,map_mul,map_star,map_mul]

def base : M.V →L[𝕜] (N).V :=
  ModuleSpan.extend M (N) (gen M) (imageGen f he M)

theorem base_right (x : M.V) (b : B) :
    base f he M (M.right b x) = (T) x ⟨f b,mem f b⟩ :=
  ModuleSpan.extend_apply M (N) (gen M) (imageGen f he M) f (dense_gen M)
    (RealCStar.norm_map_le Fact.out f) (inner_imageGen f he M) (x,b)

theorem base_inner (x y : M.V) :
    (N).inner (base f he M x) (base f he M y) = f (M.inner x y) :=
  ModuleSpan.extend_inner M (N) (gen M) (imageGen f he M) f (dense_gen M)
    (RealCStar.norm_map_le Fact.out f) (inner_imageGen f he M) x y

def creation : M.V →L[𝕜] C →L[𝕜] (N).V :=
  (N).right.flip.comp (base f he M)

theorem creation_inner (x y : M.V) (a b : C) :
    (N).inner (creation f he M x a) (creation f he M y b) = star a * (f (M.inner x y) * b) := by
  change (N).inner ((N).right a (base f he M x)) ((N).right b (base f he M y)) = _
  rw [(N).inner_right_left,(N).inner_right,base_inner]

theorem creation_eq (x : M.V) (a : vectors f) : creation f he M x a.val = (T) x a := by
  have hc := isClosed_eq ((creation f he M).flip a.val).continuous ((T).flip a).continuous
  apply closure_minimal _ hc (M.right_closure Fact.out x)
  rintro _ ⟨b,rfl⟩
  change (N).right a.val (base f he M (M.right b x)) = (T) (M.right b x) a
  have hr : (J).E.hilbert.right a.val ⟨f b,mem f b⟩ = (J).representation b a := by
    apply Subtype.ext
    change f b * a.val = f b * a.val
    rfl
  exact (congrArg ((N).right a.val) (base_right f he M x b)).trans <|
    ((J).generalTensorCreation_right M x ⟨f b,mem f b⟩ a.val).symm.trans <|
    (congrArg ((T) x) hr).trans ((J).generalTensorCreation_balanced M b x a).symm

theorem creation_dense :
    Dense (Submodule.span 𝕜 (range fun p : M.V × C => creation f he M p.1 p.2) : Set (N).V) := by
  apply (J).generalTensorCreation_dense M |>.mono
  apply Submodule.span_mono
  rintro _ ⟨⟨x,a⟩,rfl⟩
  exact ⟨(x,a.val),creation_eq f he M x a⟩

end Bost.Analytic.CoefficientIdeal
