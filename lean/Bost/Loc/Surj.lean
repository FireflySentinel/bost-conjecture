module

public import Bost.Loc.Start

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι : Type}
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

def approximate (D : Finset G) (c : Fam 𝕜 G Pt V ι)
    (hp : ∀ z, Ready D (c.p z)) (hq : ∀ z, Ready D (c.q z)) : Fam 𝕜 G Pt V ι where
  lab := c.lab
  cont_lab := c.cont_lab
  p z := approxMat D (c.p z)
  cont_p := continuous_approxMat c.cont_p hp
  idem_p z := (hp z).idem
  ctrl_p _ _ _ _ _ := Subsingleton.elim _ _
  q z := approxMat D (c.q z)
  cont_q := continuous_approxMat c.cont_q hq
  idem_q z := (hq z).idem
  ctrl_q _ _ _ _ _ := Subsingleton.elim _ _
  agree := by
    obtain ⟨K,hK,h⟩ := c.agree
    exact ⟨K,hK,fun z hz => congrArg (approxMat D) (h z hz)⟩

def matrices (c : Fam 𝕜 G X V ι) (D : Set V) := c.p '' D ∪ c.q '' D

omit [BottData 𝕜] [DecidableEq ι] in
theorem compact_matrices (c : Fam 𝕜 G X V ι) {D : Set V} (hD : IsCompact D) :
    IsCompact (matrices c D) := (hD.image c.cont_p).union (hD.image c.cont_q)

omit [BottData 𝕜] [DecidableEq ι] in
theorem idem_matrices (c : Fam 𝕜 G X V ι) (D : Set V) :
    ∀ p ∈ matrices c D, p * p = p := by
  rintro _ (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
  exacts [c.idem_p _, c.idem_q _]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]

theorem stage_surj (hT : MatrixTransfer 𝕜 G) : StageSurj 𝕜 G U := by
  intro a y
  obtain ⟨c,rfl⟩ := KC.exists_cyc y
  obtain ⟨R,hR,ha⟩ := c.fam.exists_radius
  let d := c.fam.cap hR ha
  let D := Metric.closedBall (0 : U × (Fin a → BR 𝕜)) R
  obtain ⟨F,_,hF,N,hN⟩ := hT (matrices c.fam D) (compact_matrices c.fam (isCompact_closedBall _ _))
    (idem_matrices c.fam _) ∅
  obtain ⟨K,ε,hε,hk⟩ := choose_control 𝕜 N (N+1)
  obtain ⟨T,hg⟩ := hN K ε hε
  obtain ⟨C,B,hB,b⟩ := hk T.Λ T.two_le
  have hp (z) : d.p z ∈ matrices c.fam D := Or.inl ⟨_,ret_mem hR z,rfl⟩
  have hq (z) : d.q z ∈ matrices c.fam D := Or.inr ⟨_,ret_mem hR z,rfl⟩
  let d' := approximate F d (fun z => hF _ (hp z)) (fun z => hF _ (hq z))
  have he : d.cls = d'.cls := Fam.cls_eq_of_near rfl
    (fun z => (hF _ (hp z)).near) (fun z => (hF _ (hq z)).near)
  let h := pointInput (T := T) d' (fun z => hg _ (hp z)) (fun z => hg _ (hq z))
  let s := initial b hB h (stdLabels h le_rfl)
  refine Stage.lift b s (by simp) _ le_rfl ?_
  rw [bottTrans_self, AddMonoidHom.id_apply, ← Fam.cls_fam, ← c.fam.cls_ret hR ha, he]
  exact deformation_cls b h

end Bost.Loc
