import Bost.Spec.Meet
open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open DL ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

section
variable {U U' : Type*} [TopologicalSpace U] [TopologicalSpace U'] {u : U} {v : U'}

/-- The composition of a generalized loop with a based map. -/
def post (f : U → U') (hf : Continuous f) (e : f u = v) (p : Ω^ N U u) : Ω^ N U' v :=
  ⟨⟨fun x => f (p x),hf.comp p.val.continuous⟩,fun x hx => (congrArg f (p.property x hx)).trans e⟩

omit [Fintype N] in
theorem post_congr (f : U → U') (hf : Continuous f) (e : f u = v)
    {p q : Ω^ N U u} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (post f hf e p) (post f hf e q) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨⟨⟨fun z => f (H z),hf.comp H.continuous⟩,
    fun x => congrArg f (H.apply_zero x),fun x => congrArg f (H.apply_one x)⟩,
    fun t x hx => congrArg f (H.prop' t x hx)⟩⟩

/-- The map of homotopy groups induced by a based map. -/
def onPi (N : Type) (f : U → U') (hf : Continuous f) (e : f u = v) :
    HomotopyGroup N U u → HomotopyGroup N U' v :=
  Quotient.map (post f hf e) (fun _ _ h => post_congr _ _ _ h)

omit [Fintype N] in
theorem post_hom {p q : Ω^ N U u} (F : I × (I^N) → U)
    (hc : Continuous F) (h0 : ∀ x, F (0,x) = p x) (h1 : ∀ x, F (1,x) = q x)
    (hb : ∀ t x, x ∈ Cube.boundary N → F (t,x) = u) :
    GenLoop.Homotopic p q :=
  ⟨⟨⟨⟨F,hc⟩,h0,h1⟩,fun t x hx => (hb t x hx).trans (p.property x hx).symm⟩⟩

end

abbrev FlagLoop (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (N : Type) := Ω^ N (Flagged 𝕜 G ι) baseFlag

abbrev FlagPi (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (N : Type) := HomotopyGroup N (Flagged 𝕜 G ι) baseFlag

def dropFlag (p : FlagLoop 𝕜 G ι N) : Loops 𝕜 G (EFin G) ι N :=
  post projection cont_projection projection_base p

def addFlag (p : Loops 𝕜 G (EFin G) ι N) : FlagLoop 𝕜 G ι N := post raise cont_raise rfl p

omit [Fintype N] in
theorem drop_add (p : Loops 𝕜 G (EFin G) ι N) :
    GenLoop.Homotopic p (dropFlag (addFlag p)) := by
  refine post_hom (fun z => first ((smooth 𝕜 G ι).move z.1 (dup (p z.2))))
    (cont_first.comp ((smooth 𝕜 G ι).continuous_move.comp
      (continuous_fst.prodMk (cont_dup.comp (p.val.continuous.comp continuous_snd)))))
    (fun x => congrArg first ((smooth 𝕜 G ι).move_zero (dup (p x)))) (fun _ => rfl) ?_
  intro t x hx
  rw [show p x = origin _ _ _ _ from p.property x hx,smooth_fixed]
  rfl

def carried (p : FlagLoop 𝕜 G ι N) : FlagLoop 𝕜 G ι N :=
  post (carry 1) (cont_carry.comp (continuous_const.prodMk continuous_id)) (carry_base 1) p

omit [Fintype N] in
theorem carry_hom (p : FlagLoop 𝕜 G ι N) : GenLoop.Homotopic p (carried p) := by
  refine post_hom (fun z => carry z.1 (p z.2))
    (cont_carry.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd)))
    (fun x => carry_zero _) (fun _ => rfl) ?_
  intro t x hx
  rw [show p x = baseFlag from p.property x hx,carry_base]

end Bost.Spec
