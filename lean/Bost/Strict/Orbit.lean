import Bost.Strict.Reduced
open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc


universe u
/-- An object of the orbit category: a nonempty transitive `G`-set. -/
structure Orbit (G : Type u) [Group G] where
  T : Type u
  [action : MulAction G T]
  [inhabited : Nonempty T]
  trans : ∀ a b : T, ∃ g : G, a = g • b
attribute [instance] Orbit.action Orbit.inhabited

/-- Orbits are discrete. -/
instance (T : Orbit G) : TopologicalSpace T.T := ⊥
instance (T : Orbit G) : DiscreteTopology T.T := ⟨rfl⟩

def Orbit.atPoint (x : EFin G) : Orbit G where
  T := MulAction.orbit G x
  inhabited := ⟨⟨x,1,one_smul G x⟩⟩
  trans := by
    rintro ⟨y,g,rfl⟩ ⟨z,k,rfl⟩
    exact ⟨g*k⁻¹,Subtype.ext (by change g • x = (g*k⁻¹) • (k • x); rw [mul_smul,inv_smul_smul])⟩

/-- The space of equivariant maps `T → X`. For `T = G/H` this is the fixed point space `X^H`. -/
abbrev Weight (T : Orbit G) (X : Type*) [MulAction G X] :=
  {f : T.T → X // ∀ (g : G) t, f (g • t) = g • f t}

/-- The morphisms of the orbit category. -/
abbrev Arrow (T U : Orbit G) := Weight T U.T

/-- The map of labelled idempotents induced by a `G`-map. -/
def push {T U : Type*} [MulAction G T] [MulAction G U]
    (f : T → U) (hf : ∀ (g : G) t, f (g • t) = g • f t)
    (y : Idems 𝕜 G T ι) : Idems 𝕜 G U ι :=
  ⟨(f ∘ y.val.1,y.val.2),y.property.1,fun i j g h =>
    (congrArg f (y.property.2 i j g h)).trans (hf g _)⟩

/-- The map of reduced idempotents induced by a `G`-map. -/
def map {T U : Type*} [MulAction G T] [MulAction G U]
    (f : T → U) (hf : ∀ (g : G) t, f (g • t) = g • f t) :
    Reduced 𝕜 G T ι → Reduced 𝕜 G U ι :=
  Quotient.map (push f hf) (fun _ _ h => ⟨h.1,fun i hi => congrArg f (h.2 i hi)⟩)

theorem cont_map {T U : Type*} [MulAction G T] [MulAction G U] [TopologicalSpace T] [TopologicalSpace U]
    (f : T → U) (hf : ∀ (g : G) t, f (g • t) = g • f t) (hc : Continuous f) :
    Continuous (map (ι := ι) (𝕜 := 𝕜) f hf) := by
  apply continuous_quot_lift
  refine cont_reduce.comp ?_
  exact ((continuous_pi fun i => hc.comp ((continuous_apply i).comp continuous_subtype_val.fst)).prodMk
    continuous_subtype_val.snd).subtype_mk _

/-- Composition with a morphism of orbits. -/
def pull {T U : Orbit G} (a : Arrow T U) (v : Weight U X) : Weight T X :=
  ⟨v.val ∘ a.val,fun g t => (congrArg v.val (a.property g t)).trans (v.property g _)⟩

/-- Pairs of an equivariant map `T → X` and a reduced idempotent over `T`, for all orbits `T`. -/
abbrev Raw (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] [DecidableEq ι] := Σ T : Orbit G, Weight T X × Reduced 𝕜 G T.T ι

/-- The relations of the balanced smash product: a morphism of orbits moves from one factor to the
other, and the pairs with the base point of the coefficients are identified. -/
inductive Rel (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] [DecidableEq ι] : Raw 𝕜 G X ι → Raw 𝕜 G X ι → Prop
  | bal {T U : Orbit G} (a : Arrow T U) (v : Weight U X) (y : Reduced 𝕜 G T.T ι) :
      Rel _ _ _ _ ⟨T,pull a v,y⟩ ⟨U,v,map a.val a.property y⟩
  | pt (a b : Raw 𝕜 G X ι) (ha : matrix a.2.2 = base ι _) (hb : matrix b.2.2 = base ι _) :
      Rel _ _ _ _ a b

/-- The balanced smash product over the orbit category of the spaces of equivariant maps `T → X`
and the spaces of reduced idempotents over `T`. -/
abbrev Coend (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] [DecidableEq ι] := Quot (Rel 𝕜 G X ι)

end Bost.Strict
