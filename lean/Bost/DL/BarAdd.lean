module

public import Bost.DL.BarCycle

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

variable {V : Type} [TopologicalSpace V]

namespace BarCycle

def build (c : Cyc 𝕜 G X V) (w : V → Heights G (Fin c.n)) (hw : Continuous w)
    (h : ∀ z, Admits (coord c z) (w z)) : BarCycle 𝕜 G X V :=
  ⟨c.n,⟨fun z => ⟨(coord c z,w z),h z⟩,((coord c).continuous.prodMk hw).subtype_mk _⟩,c.agree⟩

def wt (b : BarCycle 𝕜 G X V) (z : V) := (b.f z).1.2

theorem cont (b : BarCycle 𝕜 G X V) : Continuous b.wt :=
  (continuous_subtype_val.comp b.f.continuous).snd

theorem valid (b : BarCycle 𝕜 G X V) (z : V) : Admits (coord b.proj z) (b.wt z) :=
  (b.f z).2

def both {n m : ℕ} (u : Heights G (Fin n)) (v : Heights G (Fin m)) (g : G) :
    Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ
  | .inl i,.inl j => u (i,g,j)
  | .inr i,.inr j => v (i,g,j)
  | _,_ => 0

def total {n m : ℕ} (u : Heights G (Fin n)) (v : Heights G (Fin m)) :
    Heights G (Fin (n+m)) :=
  fun a => both u v a.2.1 (finSumFinEquiv.symm a.1) (finSumFinEquiv.symm a.2.2)

theorem total_flag {n m : ℕ} {u : Heights G (Fin n)} {v : Heights G (Fin m)}
    (hu : Flag u) (hv : Flag v) : Flag (total u v) := by
  have hn : ∀ g i j, 0 ≤ both u v g i j := by
    rintro g (i|i) (j|j) <;> first | exact hu.nonneg _ | exact hv.nonneg _ | exact le_rfl
  refine ⟨fun _ => hn _ _ _,?_,?_,?_,?_⟩
  · rintro ⟨i,g,j⟩
    change both u v g (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) ≤ 1
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      first | exact hu.le_one _ | exact hv.le_one _ | exact zero_le_one
  · intro i
    unfold total
    dsimp only
    cases finSumFinEquiv.symm i <;> first | exact hu.id _ | exact hv.id _
  · intro i g j
    unfold total
    dsimp only
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      first | exact hu.inv _ _ _ | exact hv.inv _ _ _ | exact le_rfl
  · intro i g j h k
    unfold total
    dsimp only
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      cases finSumFinEquiv.symm k <;>
      first | exact hu.comp _ _ _ _ _ | exact hv.comp _ _ _ _ _
            | exact (min_le_left _ _).trans (hn _ _ _) | exact (min_le_right _ _).trans (hn _ _ _)

def add (c d : BarCycle 𝕜 G X V) : BarCycle 𝕜 G X V :=
  let e : Fin c.n ⊕ Fin d.n ≃ Fin (c.n + d.n) := finSumFinEquiv
  build (c.proj.add d.proj) (fun z => total (c.wt z) (d.wt z)) (by
    apply continuous_pi
    rintro ⟨i,g,j⟩
    change Continuous fun z => both (c.wt z) (d.wt z) g (e.symm i) (e.symm j)
    generalize e.symm i = a
    generalize e.symm j = b
    rcases a with a|a <;> rcases b with b|b
    · exact (continuous_apply (a,g,b)).comp c.cont
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply (a,g,b)).comp d.cont) (by
    intro z
    refine ⟨total_flag (c.valid z).1 (d.valid z).1,?_,?_⟩
    · rintro ⟨i,g,j⟩ h
      change (c.proj.add d.proj).p z i j g ≠ 0 ∨ (c.proj.add d.proj).q z i j g ≠ 0 at h
      change (Matrix.fromBlocks (c.proj.p z) 0 0 (d.proj.p z) (e.symm i) (e.symm j)) g ≠ 0 ∨
        (Matrix.fromBlocks (c.proj.q z) 0 0 (d.proj.q z) (e.symm i) (e.symm j)) g ≠ 0 at h
      change 1 ≤ both (c.wt z) (d.wt z) g (e.symm i) (e.symm j)
      generalize e.symm i = a at h ⊢
      generalize e.symm j = b at h ⊢
      rcases a with a|a <;> rcases b with b|b
      · exact (c.valid z).2.1 (a,g,b) h
      · exact (h.elim (fun e => e rfl) (fun e => e rfl)).elim
      · exact (h.elim (fun e => e rfl) (fun e => e rfl)).elim
      · exact (d.valid z).2.1 (a,g,b) h
    · rintro ⟨i,g,j⟩ h
      change 0 < both (c.wt z) (d.wt z) g (e.symm i) (e.symm j) at h
      change (c.proj.add d.proj).lab i z = g • (c.proj.add d.proj).lab j z
      change Sum.elim (fun i => c.proj.lab i z) (fun i => d.proj.lab i z) (e.symm i) =
        g • Sum.elim (fun i => c.proj.lab i z) (fun i => d.proj.lab i z) (e.symm j)
      generalize e.symm i = a at h ⊢
      generalize e.symm j = b at h ⊢
      rcases a with a|a <;> rcases b with b|b
      · exact (c.valid z).2.2 (a,g,b) h
      · exact (lt_irrefl _ h).elim
      · exact (lt_irrefl _ h).elim
      · exact (d.valid z).2.2 (a,g,b) h)

end BarCycle
end Bost.DL
