module

public import Bost.Analytic.RelativeRepresentatives
public import Bost.Period.Reindex
public import Bost.BottInst

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic GenLoop Bost.Period

namespace Bost.KTheory

variable {D : Type*} [NormedRing D]
    {ι κ α N M : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

def StablyNull (p : Cubes D ι N) : Prop :=
  ∃ n : ℕ, GenLoop.Homotopic (Cubes.right (Fin n) p) GenLoop.const

private theorem coordsConst (e : ι ≃ κ) :
    Cubes.inCoords e (GenLoop.const : Cubes D ι N) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => relabel_ref e

theorem stablyNull_of_expands {p : Cubes D ι N} {q : Cubes D κ N}
    (he : Cubes.Expands p q) (hq : GenLoop.Homotopic q GenLoop.const) :
    StablyNull p := by
  obtain ⟨e,rfl⟩ := he
  rename_i α _ _
  have hh := Cubes.inCoords_hom e.symm hq
  change GenLoop.Homotopic (Cubes.inCoords e.symm (Cubes.inCoords e (Cubes.right α p)))
    (Cubes.inCoords e.symm GenLoop.const) at hh
  rw [Cubes.inCoords_trans, Equiv.self_trans_symm, Cubes.inCoords_refl,
    coordsConst (D := D) (N := N)] at hh
  let d := Equiv.sumCongr (Equiv.refl ι) (Fintype.equivFin α)
  have h := Cubes.inCoords_hom d hh
  change GenLoop.Homotopic (Cubes.inCoords d (Cubes.right α p)) (Cubes.inCoords d GenLoop.const) at h
  rw [show d = Equiv.sumCongr (Equiv.refl ι) (Fintype.equivFin α) from rfl,
    Cubes.inCoords_right, Cubes.inCoords_refl, coordsConst] at h
  exact ⟨_, h⟩

theorem stablyNull_of_homotopic {p : Cubes D ι N} (h : GenLoop.Homotopic p GenLoop.const) :
    StablyNull p := stablyNull_of_expands (Cubes.Expands.refl p) h

theorem stablyNull_of_expands_stablyNull {p : Cubes D ι N} {q : Cubes D κ N}
    (he : Cubes.Expands p q) (hq : StablyNull q) : StablyNull p := by
  obtain ⟨n, hn⟩ := hq
  exact stablyNull_of_expands (he.trans (Cubes.Expands.right_block (κ := Fin n) q)) hn

theorem stablyNull_changeAxes (e : N ≃ M) (p : Cubes D ι N) (h : StablyNull p) :
    StablyNull (changeAxes e p) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n, ?_⟩
  have hh := preservesHomotopy e hn
  have hc : changeAxes e (GenLoop.const : Cubes D (ι ⊕ Fin n) N) = GenLoop.const :=
    GenLoop.ext _ _ fun _ => rfl
  rw [hc] at hh
  exact hh

section Period

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [NormedAlgebra 𝕜 D]
    {j : ℤ} {a b : ℕ}

theorem classAt_zero_of_stablyNull (p : Cubes D ι (axis 𝕜 j (a+1)))
    (h : StablyNull p) : classAt a p = 0 := by
  obtain ⟨n,hn⟩ := h
  rw [classAt_expand a (Cubes.Expands.right_block (κ := Fin n) p), classAt_hom a hn, classAt_const]

variable (hB : ∀ {κ N : Type} [Fintype κ] [DecidableEq κ] [Fintype N]
  (p : Cubes D κ N), StablyNull (Cubes.susp (𝕜 := 𝕜) p) → StablyNull p)

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
include hB in
private theorem stablyNull_of_laterFamily (p : Family 𝕜 D j a) (h : a ≤ b)
    (hp : StablyNull (laterFamily h p)) : StablyNull p := by
  induction b,h using Nat.le_induction with
  | base => rwa [laterFamily_self] at hp
  | succ b h ih =>
    rw [laterFamily_succ h p] at hp
    apply ih
    apply hB
    exact stablyNull_of_expands_stablyNull (Cubes.Expands.right_block
      (κ := Next 𝕜 (Width 𝕜 b)) (Cubes.susp (𝕜 := 𝕜) (laterFamily h p))) hp

include hB in
theorem stablyNull_of_classAt_zero (a : ℕ) (p : Cubes D ι (axis 𝕜 j (a+1)))
    (hp : classAt a p = 0) : StablyNull p := by
  refine size_induction j a (fun a {ι} _ _ p => classAt a p = 0 → StablyNull p) ?_ ?_ p hp
  · intro a ι _ _ p hsize hp
    rw [classAt_now a p hsize] at hp
    let q := Cubes.place (fit hsize) p
    obtain ⟨b,hab,hnull⟩ := laterFamily_null q hp
    exact stablyNull_of_expands_stablyNull ⟨fit hsize, rfl⟩
      (stablyNull_of_laterFamily hB q hab (stablyNull_of_homotopic hnull))
  · intro a ι _ _ p ih hp
    exact hB p (ih ((classAt_susp a p).trans hp))

end Period

end Bost.KTheory
