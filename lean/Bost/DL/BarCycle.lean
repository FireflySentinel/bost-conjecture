import Bost.DL.Proper
import Bost.DL.Natural

/-! # Compactly supported families in the flag resolution -/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

variable {V : Type} [TopologicalSpace V]

def coordAt (c : Cyc 𝕜 G X V) (z : V) : Point 𝕜 G X (Fin c.n) :=
  ⟨(fun i => c.lab i z,⟨(c.p z,c.q z),c.idem_p z,c.idem_q z⟩),by
    rintro ⟨i,g,j⟩ (h|h)
    · exact c.ctrl_p z i j g h
    · exact c.ctrl_q z i j g h⟩

def coord (c : Cyc 𝕜 G X V) : C(V, Point 𝕜 G X (Fin c.n)) :=
  ⟨coordAt c,by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_pi c.cont_lab
    · exact (c.cont_p.prodMk c.cont_q).subtype_mk _⟩

def toCyc {n : ℕ} (f : C(V,Point 𝕜 G X (Fin n)))
    (h : ∃ K : Set V, IsCompact K ∧ ∀ z, z ∉ K → diag (f z)) : Cyc 𝕜 G X V where
  n := n
  p z := (f z).1.2.1.1
  q z := (f z).1.2.1.2
  lab i z := (f z).1.1 i
  cont_p := (continuous_subtype_val.comp (continuous_subtype_val.comp f.continuous).snd).fst
  cont_q := (continuous_subtype_val.comp (continuous_subtype_val.comp f.continuous).snd).snd
  cont_lab i := (continuous_apply i).comp (continuous_subtype_val.comp f.continuous).fst
  idem_p z := (f z).1.2.2.1
  idem_q z := (f z).1.2.2.2
  ctrl_p z i j g e := (f z).2 (a := (i,g,j)) (Or.inl e)
  ctrl_q z i j g e := (f z).2 (a := (i,g,j)) (Or.inr e)
  agree := h

structure BarCycle (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] (V : Type) [TopologicalSpace V] where
  n : ℕ
  f : C(V, Bar 𝕜 G X (Fin n))
  support : ∃ K : Set V, IsCompact K ∧ ∀ z, z ∉ K → diag (forget (f z))

abbrev Resolutions (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] := ∀ n, Resolution 𝕜 G X (Fin n)

namespace BarCycle

def proj (c : BarCycle 𝕜 G X V) : Cyc 𝕜 G X V :=
  toCyc (forget.comp c.f) c.support

def at' (H : BarCycle 𝕜 G X (V × I)) (s : I) : BarCycle 𝕜 G X V :=
  ⟨H.n,⟨_,H.f.continuous.comp (continuous_id.prodMk (continuous_const (y := s)))⟩,
    (H.proj.at' s).agree⟩

variable (r : Resolutions 𝕜 G X)

def lift (c : Cyc 𝕜 G X V) : BarCycle 𝕜 G X V where
  n := c.n
  f := (r c.n).lift.comp (coord c)
  support := by
    obtain ⟨K,hK,h⟩ := c.agree
    refine ⟨K,hK,fun z hz => ?_⟩
    have he := (r c.n).right.some.prop' 1 (coord c z) (h z hz)
    change diag ((r c.n).right.some (1,coord c z)) at he
    rw [ContinuousMap.HomotopyWith.apply_one] at he
    exact he

def rightHtpy (c : Cyc 𝕜 G X V) : Cyc 𝕜 G X (V × I) :=
  toCyc ⟨_, (r c.n).right.some.continuous.comp
    (continuous_snd.prodMk ((coord c).continuous.comp continuous_fst))⟩ (by
    obtain ⟨K,hK,h⟩ := c.agree
    exact ⟨K ×ˢ Set.univ,hK.prod isCompact_univ,fun z hz =>
      (r c.n).right.some.prop' z.2 (coord c z.1) (h _ fun e => hz ⟨e,trivial⟩)⟩)

def leftHtpy (c : BarCycle 𝕜 G X V) : BarCycle 𝕜 G X (V × I) :=
  ⟨c.n,⟨_, (r c.n).left.some.continuous.comp
    (continuous_snd.prodMk (c.f.continuous.comp continuous_fst))⟩,by
    obtain ⟨K,hK,h⟩ := c.support
    exact ⟨K ×ˢ Set.univ,hK.prod isCompact_univ,fun z hz =>
      (r c.n).left.some.prop' z.2 (c.f z.1) (h _ fun e => hz ⟨e,trivial⟩)⟩⟩

theorem coord_ext {n : ℕ} {f g : C(V,Point 𝕜 G X (Fin n))} {hf hg}
    (h : ∀ z, f z = g z) : toCyc f hf = toCyc g hg := by
  have := ContinuousMap.ext h; subst g; rfl

@[simp] theorem right_zero (c : Cyc 𝕜 G X V) : (rightHtpy r c).at' 0 = c :=
  coord_ext (f := coord ((rightHtpy r c).at' 0)) (g := coord c)
    (hf := ((rightHtpy r c).at' 0).agree) (hg := c.agree)
    fun z => (r c.n).right.some.apply_zero (coord c z)

@[simp] theorem right_one (c : Cyc 𝕜 G X V) :
    (rightHtpy r c).at' 1 = (lift r c).proj :=
  coord_ext (f := coord ((rightHtpy r c).at' 1)) (g := coord (lift r c).proj)
    (hf := ((rightHtpy r c).at' 1).agree) (hg := (lift r c).proj.agree)
    fun z => (r c.n).right.some.apply_one (coord c z)

theorem map_ext {n : ℕ} {f g : C(V,Bar 𝕜 G X (Fin n))} {hf hg}
    (h : ∀ z, f z = g z) : BarCycle.mk n f hf = BarCycle.mk n g hg := by
  have := ContinuousMap.ext h; subst g; rfl

@[simp] theorem left_zero (c : BarCycle 𝕜 G X V) : (leftHtpy r c).at' 0 = c :=
  map_ext (f := ((leftHtpy r c).at' 0).f) (g := c.f)
    (hf := ((leftHtpy r c).at' 0).support) (hg := c.support)
    fun z => (r c.n).left.some.apply_zero (c.f z)

@[simp] theorem left_one (c : BarCycle 𝕜 G X V) :
    (leftHtpy r c).at' 1 = lift r c.proj :=
  map_ext (f := ((leftHtpy r c).at' 1).f) (g := (lift r c.proj).f)
    (hf := ((leftHtpy r c).at' 1).support) (hg := (lift r c.proj).support)
    fun z => (r c.n).left.some.apply_one (c.f z)

end BarCycle
end Bost.DL
