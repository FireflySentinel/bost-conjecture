module

public import Bost.DL.Orbit
public import Bost.DL.Topology

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

variable {V : Type} [TopologicalSpace V]

class Charts (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X] : Prop where
  cont : ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), Continuous
    (represent (G := G) (X := X) (ι := Fin n) (𝕜 := 𝕜))

instance : Charts G (EFin G) := ⟨fun _ _ _ => continuous_represent⟩
instance : Charts G Pt := ⟨fun _ _ _ => continuous_represent_pt⟩

structure Cycle (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] (V : Type) [TopologicalSpace V] where
  n : ℕ
  f : C(V, Coend 𝕜 G X (Fin n))
  support : ∃ K : Set V, IsCompact K ∧ ∀ z, z ∉ K →
    (eval (f z)).1.2.1.1 = (eval (f z)).1.2.1.2

namespace Cycle

def unpack (c : Cycle 𝕜 G X V) : Cyc 𝕜 G X V where
  n := c.n
  p z := (eval (c.f z)).1.2.1.1
  q z := (eval (c.f z)).1.2.1.2
  lab i z := (eval (c.f z)).1.1 i
  cont_p := (continuous_subtype_val.comp
    (continuous_subtype_val.comp (continuous_eval.comp c.f.continuous)).snd).fst
  cont_q := (continuous_subtype_val.comp
    (continuous_subtype_val.comp (continuous_eval.comp c.f.continuous)).snd).snd
  cont_lab i := (continuous_apply i).comp
    (continuous_subtype_val.comp (continuous_eval.comp c.f.continuous)).fst
  idem_p z := (eval (c.f z)).1.2.2.1
  idem_q z := (eval (c.f z)).1.2.2.2
  ctrl_p z i j g h := (eval (c.f z)).2 (a := (i,g,j)) (Or.inl h)
  ctrl_q z i j g h := (eval (c.f z)).2 (a := (i,g,j)) (Or.inr h)
  agree := c.support

variable [Charts G X]

def pack (c : Cyc 𝕜 G X V) : Cycle 𝕜 G X V where
  n := c.n
  f := ⟨fun z => represent ⟨(fun i => c.lab i z,⟨(c.p z,c.q z),c.idem_p z,c.idem_q z⟩),
    by
      rintro ⟨i,g,j⟩ (h|h)
      · exact c.ctrl_p z i j g h
      · exact c.ctrl_q z i j g h⟩, by
      apply (Charts.cont (G := G) (X := X) 𝕜 c.n).comp
      exact ((continuous_pi c.cont_lab).prodMk ((c.cont_p.prodMk c.cont_q).subtype_mk _)).subtype_mk _⟩
  support := c.agree

@[simp] theorem unpack_pack (c : Cyc 𝕜 G X V) : (pack c).unpack = c := rfl

@[simp] theorem pack_unpack (c : Cycle 𝕜 G X V) : pack c.unpack = c := by
  obtain ⟨n,f,h⟩ := c
  have he : (pack (unpack (Cycle.mk n f h))).f = f :=
    ContinuousMap.ext fun v => represent_eval (f v)
  apply (show ∀ (g : C(V, Coend 𝕜 G X (Fin n))) (hg), g = f → Cycle.mk n g hg = Cycle.mk n f h from
    by rintro g hg rfl; rfl) _ _ he

def pairEquiv : Cycle 𝕜 G X V ≃ Cyc 𝕜 G X V where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack

def add (c d : Cycle 𝕜 G X V) := pack (c.unpack.add d.unpack)
def Iso (c d : Cycle 𝕜 G X V) := c.unpack.Iso d.unpack
def at' (c : Cycle 𝕜 G X (V × I)) (s : I) := pack (c.unpack.at' s)
def degen (c : Cycle 𝕜 G X V) := ∀ z, (eval (c.f z)).1.2.1.1 = (eval (c.f z)).1.2.1.2

end Cycle
end Bost.DL
