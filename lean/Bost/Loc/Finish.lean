module

public import Bost.Loc.Stage

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

namespace Stage
variable (d : Stage 𝕜 G X V ι m n B δ e)
    (hB : 32 ≤ B) (hδ : 0 ≤ δ) (hsmall : B^3 * δ ≤ 1)

def fixed : Fam 𝕜 G X V ι :=
  Fam.ofAlmost d.p d.q d.c.lab d.cp d.cq d.c.cont_lab
    (fun z => (d.nearp z).defect hB hδ hsmall)
    (fun z => (d.nearq z).defect hB hδ hsmall)
    d.ctrlp d.ctrlq d.agree

theorem cls_fixed : (d.fixed hB hδ hsmall).cls = d.c.cls := by
  let p := fun z : V × I => d.c.p z.1 + (z.2 : ℝ) • (d.p z.1 - d.c.p z.1)
  have cp : Continuous p := (d.c.cont_p.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul
      ((d.cp.comp continuous_fst).sub (d.c.cont_p.comp continuous_fst)))
  have ip : ∀ z, 4 * ‖p z - p z * p z‖ < 1 := fun z =>
    (d.nearp z.1).segment hB hδ hsmall z.2.2.1 z.2.2.2
  have hp : ∀ z : V × I, Ctrl (fun i => d.c.lab i z.1) (p z) := fun z =>
    (d.c.ctrl_p _).add (Ctrl.smul _ ((d.ctrlp _).sub (d.c.ctrl_p _)))
  let q := fun z : V × I => d.c.q z.1 + (z.2 : ℝ) • (d.q z.1 - d.c.q z.1)
  have cq : Continuous q := (d.c.cont_q.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul
      ((d.cq.comp continuous_fst).sub (d.c.cont_q.comp continuous_fst)))
  have iq : ∀ z, 4 * ‖q z - q z * q z‖ < 1 := fun z =>
    (d.nearq z.1).segment hB hδ hsmall z.2.2.1 z.2.2.2
  have hq : ∀ z : V × I, Ctrl (fun i => d.c.lab i z.1) (q z) := fun z =>
    (d.c.ctrl_q _).add (Ctrl.smul _ ((d.ctrlq _).sub (d.c.ctrl_q _)))
  have ag : ∃ S : Set (V × I), IsCompact S ∧ ∀ z, z ∉ S → p z = q z := by
    obtain ⟨K,hK,hk⟩ := d.c.agree
    obtain ⟨J,hJ,hj⟩ := d.agree
    refine ⟨(K ∪ J) ×ˢ Set.univ, (hK.union hJ).prod isCompact_univ, fun z hz => ?_⟩
    dsimp [p,q]
    rw [hk _ (fun h => hz ⟨.inl h,trivial⟩), hj _ (fun h => hz ⟨.inr h,trivial⟩)]
  let H := Fam.ofAlmost p q (fun i z => d.c.lab i z.1) cp cq
    (fun i => (d.c.cont_lab i).comp continuous_fst) ip iq hp hq ag
  symm
  refine Fam.cls_eq_of_htpy H (Fam.ext ?_ ?_ rfl) (Fam.ext ?_ ?_ rfl)
  · funext v
    change idemFix (d.c.p v + (0 : ℝ) • (d.p v - d.c.p v)) = _
    rw [zero_smul, add_zero, idemFix_of_idem (d.c.idem_p _)]
  · funext v
    change idemFix (d.c.q v + (0 : ℝ) • (d.q v - d.c.q v)) = _
    rw [zero_smul, add_zero, idemFix_of_idem (d.c.idem_q _)]
  · funext v
    change idemFix (d.c.p v + (1 : ℝ) • (d.p v - d.c.p v)) = _
    rw [one_smul, add_sub_cancel]
    rfl
  · funext v
    change idemFix (d.c.q v + (1 : ℝ) • (d.q v - d.c.q v)) = _
    rw [one_smul, add_sub_cancel]
    rfl

variable (a : Stage 𝕜 G X V ι m (m+1) B δ e) (he : e ≤ winW m / 8)

def finish : Fam 𝕜 G (EFin G) V ι :=
  Fam.ofAlmost a.p a.q (fun i z => newLab m (shift m) (a.t z) (a.l z i)) a.cp a.cq
    (fun i => continuous_newLab _ _ a.ct (a.cl i) (fun z => a.size z i))
    (fun z => (a.nearp z).defect hB hδ hsmall)
    (fun z => (a.nearq z).defect hB hδ hsmall)
    (fun z => rel_ctrl le_rfl he (a.size z) (a.suppp z))
    (fun z => rel_ctrl le_rfl he (a.size z) (a.suppq z)) a.agree

theorem forget_finish (u : Stage 𝕜 G Pt V ι m (m+1) B δ e) :
    forgetLab 𝕜 G V (u.finish hB hδ hsmall he).cls = u.c.cls := by
  unfold forgetLab
  rw [← Fam.cls_map, ← u.cls_fixed hB hδ hsmall]
  exact congrArg Fam.cls (Fam.ext rfl rfl (funext fun i => funext fun z => Subsingleton.elim _ _))

theorem cls_finish (u : Stage 𝕜 G (EFin G) V ι m (m+1) B δ e) :
    (u.finish hB hδ hsmall he).cls = u.c.cls := by
  let x := u.finish hB hδ hsmall he
  let y := u.fixed hB hδ hsmall
  rw [← u.cls_fixed hB hδ hsmall]
  refine Fam.cls_eq_of_lab rfl rfl (fun i z => EFin.mix z.2 (x.lab i z.1) (y.lab i z.1))
    (fun i => EFin.continuous_mix continuous_snd ((x.cont_lab i).comp continuous_fst)
      ((y.cont_lab i).comp continuous_fst)) (fun _ _ => EFin.mix_zero _ _)
      (fun _ _ => EFin.mix_one _ _) ?_ ?_
  · intro z i j g hg
    simp only [EFin.smul_mix, x.ctrl_p z.1 i j g hg, y.ctrl_p z.1 i j g hg]
  · intro z i j g hg
    simp only [EFin.smul_mix, x.ctrl_q z.1 i j g hg, y.ctrl_q z.1 i j g hg]

end Stage
end Bost.Loc
