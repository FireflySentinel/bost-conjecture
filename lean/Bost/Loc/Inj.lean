module

public import Bost.Loc.Prepare

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

theorem kill_prepared {j : ℕ}
    {a : Fam 𝕜 G (EFin G) (V × (Fin j → BR 𝕜)) ι} {b : Fam 𝕜 G Pt (V × (Fin j → BR 𝕜)) κ}
    {H : Fam 𝕜 G Pt ((V × (Fin j → BR 𝕜)) × I) (ι ⊕ κ)}
    {P : Set (Mat 𝕜 G (ι ⊕ κ))} {s : Finset G}
    (h : Prepared a b H P s) (hT : MatrixTransfer 𝕜 G) :
    ∃ k hjk, bottTrans 𝕜 G (EFin G) V j k hjk a.cls = 0 := by
  obtain ⟨D,hD,hR,N,hN⟩ := hT P h.compact h.idem (quotients s)
  obtain ⟨K,ε,hε,hk⟩ := choose_control 𝕜 (s.card + N) (s.card + N + 1)
  obtain ⟨T,hg⟩ := hN K ε hε
  obtain ⟨C,B,hB,u⟩ := hk T.Λ T.two_le
  have hrp (z) : Ready D (Matrix.fromBlocks (a.p z) 0 0 (b.p z)) := by
    rw [← h.p]; exact hR _ (h.memp _)
  have hep (z) : approxMat D (a.p z) = a.p z :=
    approxMat_of_support (a.idem_p _) (supported hD (fun i => h.size i z) (a.ctrl_p _))
  have hfp (z) : approxMat D (H.p (z,0)) =
      Matrix.fromBlocks (a.p z) 0 0 (approxMat D (b.p z)) := by
    rw [h.p,approxMat_blocks (hrp z),hep]
  have hgp (z) : T.good (a.p z) ∧ T.good (approxMat D (b.p z)) := by
    apply T.good_blocks
    rw [← hfp]
    exact hg _ (h.memp _)
  have hrq (z) : Ready D (Matrix.fromBlocks (a.q z) 0 0 (b.q z)) := by
    rw [← h.q]; exact hR _ (h.memq _)
  have heq (z) : approxMat D (a.q z) = a.q z :=
    approxMat_of_support (a.idem_q _) (supported hD (fun i => h.size i z) (a.ctrl_q _))
  have hfq (z) : approxMat D (H.q (z,0)) =
      Matrix.fromBlocks (a.q z) 0 0 (approxMat D (b.q z)) := by
    rw [h.q,approxMat_blocks (hrq z),heq]
  have hgq (z) : T.good (a.q z) ∧ T.good (approxMat D (b.q z)) := by
    apply T.good_blocks
    rw [← hfq]
    exact hg _ (h.memq _)
  let b' := approximate D b (fun z => (hrp z).blocks.2) (fun z => (hrq z).blocks.2)
  let H' := approximate D H (fun z => hR _ (h.memp z)) (fun z => hR _ (h.memq z))
  have ha : Input T a := ⟨fun z => (hgp z).1,fun z t => T.ctrl t (hgp z).1 (a.ctrl_p z),
    fun z => (hgq z).1,fun z t => T.ctrl t (hgq z).1 (a.ctrl_q z)⟩
  have hb := pointInput (T := T) b' (fun z => (hgp z).2) (fun z => (hgq z).2)
  have hH := pointInput (T := T) H' (fun z => hg _ (h.memp z)) (fun z => hg _ (h.memq z))
  have hj : Join T a b' H' s.card := by
    refine ⟨hε.le, ?_, ha,hb,hH, funext fun z => congrArg (approxMat D) (congrFun h.deg z),
      fun z => congrArg (approxMat D) (h.last z),hfp,hfq⟩
    intro z i
    simpa using Set.ncard_le_ncard (h.size i z) s.finite_toSet
  exact hj.kill u hB

theorem stage_inj {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
    (hT : MatrixTransfer 𝕜 G) : StageInj 𝕜 G U := by
  intro j x hx
  obtain ⟨c,rfl⟩ := KC.exists_cyc x
  obtain ⟨a,n,b,H,P,s,he,h⟩ := prepare c.fam (by rwa [Fam.cls_fam])
  rw [← Fam.cls_fam, ← he]
  exact kill_prepared h hT

end Bost.Loc
