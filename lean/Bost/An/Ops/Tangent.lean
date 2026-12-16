import Bost.An.Ops.InteriorD

/-! # Derivatives tangent to a fixed endpoint -/
noncomputable section
open Function Filter Topology
namespace Bost.An.Ops.Node
open Gr space Kernel
variable {H : Type} [Group H] {x : Node H} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable [CompleteSpace A] {C : Conn H} {p : H → A}

theorem pd_old (x : Node H) (u : relative C p) {i : ℤ} (hi : i ≠ x.l)
    (I : Finset ℤ) (hI : ∀ j ∈ I, j ≤ x.l) :
    pd i (fun v => x.field u.val v I) x.v =
      cut (x.v x.l) • pd i (fun v => x.field u.val v I) (Gr.translate x.v (-x.v x.l)) := by
  let t := -x.v x.l
  have he : (fun r => x.field u.val (update x.v i r) I) =ᶠ[𝓝 (x.v i)]
      (fun r => cut (x.v x.l) • x.field u.val (update (Gr.translate x.v t) i (r+t)) I) := by
    filter_upwards [x.cuts.perturb i] with r hr
    have ha := (x.adapt _ hr).read_center u I hI
    have hb : Gr.translate (update x.v i r) (-update x.v i r x.l) =
        update (Gr.translate x.v t) i (r+t) := by
      funext j
      by_cases hj : j = i <;> simp [Gr.translate,hj,hi.symm,t]
    change x.field u.val (update x.v i r) I = cut (update x.v i r x.l) •
      x.field u.val (Gr.translate (update x.v i r) (-update x.v i r x.l)) I at ha
    rwa [hb,update_of_ne hi.symm] at ha
  let F := fun r => x.field u.val (update (Gr.translate x.v t) i r) I
  have hd := (x.smooth u.val I).hasDerivAt le_rfl i (Gr.translate x.v t)
  have hu : HasDerivAt (fun r => F (r+t)) (pd i (fun v => x.field u.val v I)
      (Gr.translate x.v t)) (x.v i) := by
    have h : HasDerivAt F _ (x.v i+t) := hd
    simpa [Function.comp_def] using! h.scomp (x.v i) ((hasDerivAt_id' (x.v i)).add_const t)
  exact ((hu.const_smul (cut (x.v x.l))).congr_of_eventuallyEq he).deriv

theorem d_old (x : Node H) (u : relative C p)
    (I : Finset ℤ) (hI : ∀ j ∈ I, j ≤ x.l) (hl : x.l ∉ I) :
    d (x.field u.val) x.v I =
      cut (x.v x.l) • d (x.field u.val) (Gr.translate x.v (-x.v x.l)) I := by
  rw [d_apply,d_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pd_old x u (show i ≠ x.l by rintro rfl; contradiction) _ (fun j hj =>
    hI _ (Finset.mem_erase.mp hj).2),smul_comm]

theorem D_old (hx : x.Tail) (u : relative C p)
    (I : Finset ℤ) (hI : ∀ j ∈ I, j ≤ x.l) (hl : x.l ∉ I) :
    x.read (D u.val) I = x.read ((space.ops C p).D u).val I := by
  let y := x.move (-x.v x.l)
  have hy : y.Tail := hx
  rw [x.read_center _ _ hI,show (space.ops C p).D u = (space.ops C p).cut D u from rfl,
    center_cut _ I hI hl,diff hx _ _ hI,diff hy _ _ hI,cov,cov,Gr.add_apply,Gr.add_apply,
    smul_add,x.d_old u I hI hl]
  congr 1
  change (mapHom (algebraMap ℝ A) (C.form x.b x.l x.v) * x.read u.val) I =
    cut (x.v x.l) • (mapHom (algebraMap ℝ A)
      (C.form x.b x.l (Gr.translate x.v (-x.v x.l))) * x.center u) I
  rw [(C.basic_form x.tame x.l).time,← Gr.smul_apply,← mul_smul_comm]
  exact Gr.mul_congr (fun _ _ => rfl) fun J hj => x.read_center u J (fun j h => hI j (hj h))

end Bost.An.Ops.Node
