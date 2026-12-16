import Bost.Strict.Bend
open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

structure Cyl (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (N : Type) where
  val : C(I × (I^N),Y 𝕜 G ι)
  bd : ∀ t x, x ∈ Cube.boundary N → val (t,x) = origin _ _ _ _

namespace Cyl
def row (p : Cyl 𝕜 G ι N) (t : I) : Loops 𝕜 G (EFin G) ι N :=
  ⟨⟨fun x => p.val (t,x),p.val.continuous.comp (continuous_const.prodMk continuous_id)⟩,p.bd t⟩

def Mono (p : Cyl 𝕜 G ι N) (t : I) := ∀ x, Single (p.val (t,x))

def monoRow {p : Cyl 𝕜 G ι N} {t : I} (h : p.Mono t) : SLoop 𝕜 G ι N :=
  ⟨⟨fun x => ⟨p.val (t,x),h x⟩,(p.row t).val.continuous.subtype_mk h⟩,
    fun x hx => Subtype.ext (p.bd t x hx)⟩

def flat (p : Loops 𝕜 G (EFin G) ι N) : Cyl 𝕜 G ι N :=
  ⟨⟨fun z => p z.2,p.val.continuous.comp continuous_snd⟩,fun _ => p.property⟩

def left (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (z : I × (I^(N ⊕ B 𝕜))) : I × (I^N) :=
  (z.1,fun i => z.2 (.inl i))
def right (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (z : I × (I^(N ⊕ B 𝕜))) : Euclid (B 𝕜) :=
  expand 1 (fun i => z.2 (.inr i))

omit [Fintype N] in
theorem cont_left : Continuous (left 𝕜 (N := N)) := by unfold left; fun_prop
omit [Fintype N] in
theorem cont_right : Continuous (right 𝕜 (N := N)) := cont_expand continuous_const (by fun_prop)

def susp (p : Cyl 𝕜 G ι N) : Cyl 𝕜 G (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  ⟨⟨fun z => structureMap (p.val (left 𝕜 z)) (right 𝕜 z),
    structure_cont (p.val.continuous.comp cont_left) cont_right⟩,
    fun t => (suspend (p.row t)).property⟩

def Slice (p q : Cyl 𝕜 G ι N) (B : I → Prop) :=
  ∀ t, GenLoop.Homotopic (p.row t) (q.row t) ∧
    (B t → ∀ h : p.Mono t, ∃ k : q.Mono t, GenLoop.Homotopic (monoRow h) (monoRow k))

omit [BottData 𝕜] [Fintype N] in
theorem slice {B : I → Prop} {p q : Cyl 𝕜 G ι N} (F : I × (I × (I^N)) → Y 𝕜 G ι) (hc : Continuous F)
    (h0 : ∀ z, F (0,z) = p.val z) (h1 : ∀ z, F (1,z) = q.val z)
    (hb : ∀ s t x, x ∈ Cube.boundary N → F (s,t,x) = origin _ _ _ _)
    (hm : ∀ s t, B t → ∀ x, Single (F (s,t,x))) : Slice p q B := by
  intro t
  have h := hc.comp ((continuous_fst (X := I) (Y := I^N)).prodMk
    ((continuous_const (y := t)).prodMk continuous_snd))
  refine ⟨post_hom (fun z => F (z.1,t,z.2)) h (fun _ => h0 _) (fun _ => h1 _)
    (fun s => hb s t),fun hp _ => ?_⟩
  have hq : q.Mono t := fun x => h1 (t,x) ▸ hm 1 t hp x
  exact ⟨hq,post_hom (fun z => ⟨F (z.1,t,z.2),hm z.1 t hp z.2⟩) (h.subtype_mk _)
    (fun _ => Subtype.ext (h0 _)) (fun _ => Subtype.ext (h1 _))
    (fun s x hx => Subtype.ext (hb s t x hx))⟩
end Cyl
end Bost.Strict
