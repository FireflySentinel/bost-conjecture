module

public import Bost.DL.Comparison

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] (f : X → Y)
  (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)

def pushRaw (he : ∀ (g : G) x, f (g • x) = g • f x) (a : Raw 𝕜 G X ι) : Raw 𝕜 G Y ι :=
  ⟨a.1,⟨f ∘ a.2.1.1,by
    rintro ⟨i,g,j⟩ h
    exact (congrArg f (show a.2.1.1 i = g • a.2.1.1 j from a.2.1.2 h)).trans (he _ _)⟩,a.2.2⟩

def push (he : ∀ (g : G) x, f (g • x) = g • f x) : Coend 𝕜 G X ι → Coend 𝕜 G Y ι :=
  Quot.map (pushRaw f he) (fun _ _ h => ⟨h.1,congrArg (f ∘ ·) h.2.1,h.2.2⟩)

include hf in
theorem continuous_push : Continuous (push (𝕜 := 𝕜) (ι := ι) f he) := by
  apply continuous_quot_lift
  apply continuous_quot_mk.comp
  refine continuous_sigma_iff.mpr fun D => ?_
  have hw : Continuous fun a : Weight X D × Coeff 𝕜 D => f ∘ a.1.1 :=
    continuous_pi fun i => hf.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst))
  let w : Weight X D × Coeff 𝕜 D → Weight Y D := fun a =>
    ⟨f ∘ a.1.1, by
      rintro ⟨i,g,j⟩ h
      exact (congrArg f (show a.1.1 i = g • a.1.1 j from a.1.2 h)).trans (he _ _)⟩
  have hh : Continuous w := by
    apply Continuous.subtype_mk
    exact hw
  exact continuous_sigmaMk.comp (hh.prodMk continuous_snd)

omit [TopologicalSpace X] [TopologicalSpace Y] in
@[simp] theorem push_eval (x : Coend 𝕜 G X ι) :
    (eval (push f he x)).1 = (f ∘ (eval x).1.1,(eval x).1.2) := by
  induction x using Quot.inductionOn
  rfl

variable {V : Type} [TopologicalSpace V]

def Cycle.map (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (c : Cycle 𝕜 G X V) : Cycle 𝕜 G Y V where
  n := c.n
  f := ⟨_, (continuous_push f hf he).comp c.f.continuous⟩
  support := by
    obtain ⟨K,hK,h⟩ := c.support
    refine ⟨K,hK,fun z hz => ?_⟩
    change (eval (push f he (c.f z))).1.2.1.1 = (eval (push f he (c.f z))).1.2.1.2
    rw [push_eval]
    exact h z hz

theorem Cycle.unpack_map (c : Cycle 𝕜 G X V) :
    (c.map f hf he).unpack = c.unpack.map f hf he := by
  have h1 : ∀ z, (eval ((c.map f hf he).f z)).1 = _ := fun z => push_eval f he (c.f z)
  simp only [Cycle.unpack,Cyc.map,h1]
  rfl

variable [BottData 𝕜] [Charts G X] [Charts G Y] {j : ℤ}

def map (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x) (j : ℤ) :
    Periodic 𝕜 G X j →+ Periodic 𝕜 G Y j :=
  fromGeom.comp ((KGeom.map 𝕜 G X f hf he j).comp toGeom)

@[simp] theorem map_mk (a : ℕ) (c : Cycle 𝕜 G X (LV 𝕜 j a)) :
    map f hf he j (mk a c) = mk a (c.map f hf he) := by
  simp only [map, AddMonoidHom.comp_apply, toGeom_mk]
  have h : KGeom.map 𝕜 G X f hf he j (incl a (KC.mk c.unpack)) =
      incl a (KC.map f hf he (KC.mk c.unpack)) :=
    AddCommGroup.DirectLimit.map_apply_of _ _ _
  rw [h, KC.map_mk, ← Cycle.unpack_map]
  exact (fromGeom_incl _ _).trans ((enter_mk _ _).trans (congrArg (mk a) (Cycle.pack_unpack _)))

theorem comparison_map (x : Periodic 𝕜 G X j) :
    comparison (map f hf he j x) = KGeom.map 𝕜 G X f hf he j (comparison x) :=
  comparison.apply_symm_apply _

end Bost.DL
