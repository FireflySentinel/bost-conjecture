module

public import Bost.DL.BarAdd

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

namespace BarCycle

theorem reindex {c d : Cyc 𝕜 G X V} (h : d.Iso c) (b : BarCycle 𝕜 G X V)
    (hb : b.proj = c) : ∃ e : BarCycle 𝕜 G X V, e.proj = d := by
  subst c
  obtain ⟨e,hp,hq,hl⟩ := h
  let w : V → Heights G (Fin d.n) := fun z a => b.wt z (e a.1,a.2.1,e a.2.2)
  have hc : Continuous w :=
    continuous_pi fun a => (continuous_apply (e a.1,a.2.1,e a.2.2)).comp b.cont
  refine ⟨build d w hc ?_,rfl⟩
  intro z
  have hv := b.valid z
  refine ⟨⟨fun _ => hv.1.nonneg _,fun _ => hv.1.le_one _,fun _ => hv.1.id _,
    fun _ _ _ => hv.1.inv _ _ _,fun _ _ _ _ _ => hv.1.comp _ _ _ _ _⟩,?_,?_⟩
  · rintro ⟨i,g,j⟩ hm
    change d.p z i j g ≠ 0 ∨ d.q z i j g ≠ 0 at hm
    rw [hp,hq] at hm
    exact hv.2.1 (e i,g,e j) hm
  · rintro ⟨i,g,j⟩ hm
    change d.lab i z = g • d.lab j z
    rw [hl,hl]
    exact hv.2.2 (e i,g,e j) hm

variable [BottData 𝕜]

def bott (c : BarCycle 𝕜 G X V) : BarCycle 𝕜 G X (V × BR 𝕜) :=
  let e := (Cyc.bottEquiv (𝕜 := 𝕜) c.n).symm
  build c.proj.bott (fun z a => c.wt z.1 ((e a.1).1,a.2.1,(e a.2.2).1))
    (continuous_pi fun a =>
      (continuous_apply ((e a.1).1,a.2.1,(e a.2.2).1)).comp (c.cont.comp continuous_fst)) (by
    intro z
    have hv := c.valid z.1
    refine ⟨⟨fun _ => hv.1.nonneg _,fun _ => hv.1.le_one _,fun _ => hv.1.id _,
      fun _ _ _ => hv.1.inv _ _ _,fun _ _ _ _ _ => hv.1.comp _ _ _ _ _⟩,?_,?_⟩
    · let D := hv.1.level 1
      let : TopologicalSpace D.Space := ⊥
      have hp : Ctrl D.marks (c.proj.p z.1) := fun i j g h =>
        (D.transport _ _ _).mpr (hv.2.1 (i,g,j) (Or.inl h))
      have hq : Ctrl D.marks (c.proj.q z.1) := fun i j g h =>
        (D.transport _ _ _).mpr (hv.2.1 (i,g,j) (Or.inr h))
      rintro ⟨i,g,j⟩ (h|h)
      · exact (D.transport _ _ _).mp (Cyc.ctrl_bottMat hp z.2 (e i) (e j) g h)
      · exact (D.transport _ _ _).mp (Cyc.ctrl_bottMat hq z.2 (e i) (e j) g h)
    · rintro ⟨i,g,j⟩ h
      exact hv.2.2 ((e i).1,g,(e j).1) h)

def comap (f : W → V) (hf : IsProperMap f) (c : BarCycle 𝕜 G X V) : BarCycle 𝕜 G X W :=
  build (c.proj.comap f hf) (c.wt ∘ f) (c.cont.comp hf.continuous) (fun z => c.valid (f z))

end BarCycle
end Bost.DL
