module

public import Bost.Strict.Label

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

open scoped Matrix.Norms.Operator

def Model.shade (p : Model 𝕜 G ι) (i : Slots ι) := 3/2 - 2*p.weight i/p.δ

theorem Model.cont_shade (i : Slots ι) : Continuous fun p : Model 𝕜 G ι => p.shade i :=
  continuous_const.sub ((continuous_const.mul (cont_weight i)).div (F 𝕜 G ι).δ.continuous
    fun p => p.δ_pos.ne')

def color (i : Slots ι) (x : Coend 𝕜 G (EFin G) ι) :=
  Center.hom (clip ((read x).shade i)) (label i x)

theorem color_used {i : Slots ι} {x : Coend 𝕜 G (EFin G) ι} (h : Used ((read x).adjust 1) i) :
    color i x = label i x := by
  have he : clip ((read x).shade i) = 0 := by
    apply Subtype.ext
    apply ramp_of_le
    unfold Model.shade
    have h' : 2 ≤ 2*(read x).weight i/(read x).δ :=
      (le_div_iff₀ (read x).δ_pos).mpr (by linarith [(read x).adjust_weight h])
    linarith
  rw [color,he,Center.start]

theorem color_const {i : Slots ι} {x : Coend 𝕜 G (EFin G) ι} (h : 1/2 < (read x).shade i) :
    color i x = Center.pt := by
  have he : clip ((read x).shade i) = 1 := Subtype.ext (ramp_of_ge h.le)
  rw [color,he,Center.finish]

theorem color_cont (i : Slots ι) : Continuous (color (𝕜 := 𝕜) (G := G) i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc := (Model.cont_shade (𝕜 := 𝕜) (G := G) i).comp cont_read
  by_cases h : Used (read x).val i
  · exact Center.cont.continuousAt.comp
      (((continuous_clip.comp hc).continuousAt).prodMk_nhds (label_cont h))
  · have h' : 1/2 < (read x).shade i := by
      simp [Model.shade,Model.weight_zero h]
      norm_num
    apply continuousAt_const.congr
    exact (hc.continuousAt.eventually (lt_mem_nhds h')).mono fun y hy => (color_const hy).symm

def restore (x : Coend 𝕜 G (EFin G) ι) : SingleSpace 𝕜 G ι :=
  ⟨⟨(fun i => color i x,(read x).adjust 1),(read x).adjust_idem 1,
    ctrl_change ((read x).adjust_ctrl (rep x).val.property.2 1)
      (fun _ hi => (color_used hi).symm)⟩, by
    intro i j hi hj
    change ∃ g : G, color i x = g • color j x
    rw [color_used hi,color_used hj]
    exact (rep x).property i j ((read x).adjust_used 1 hi) ((read x).adjust_used 1 hj)⟩

theorem cont_restore : Continuous (restore (𝕜 := 𝕜) (G := G) (ι := ι)) :=
  ((continuous_pi color_cont).prodMk
    (Model.cont_adjust.comp (continuous_const.prodMk cont_read))).subtype_mk _ |>.subtype_mk _

end Bost.Strict
