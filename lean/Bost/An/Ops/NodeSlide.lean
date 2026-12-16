import Bost.An.Ops.NCover

/-! # Diagonal differentiation of an extended state -/
noncomputable section
open Function Filter Topology
namespace Bost.An.Ops.Node
open Gr space Kernel
variable {H : Type} [Group H] {x : Node H} {S : Finset ℤ} {k : ℤ}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

theorem Neighborhood.read_slide (h : x.Neighborhood S k) (u : space C p) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) (t : ℝ) (ht : OpenCuts (slide S x.v t)) :
    x.field u (slide S x.v t) I = (x.move t).read u I := by
  let y := x.adapt _ ht
  change y.read u I = _
  rw [read_eq y _ hi,read_eq (x.move t) _ hi]
  apply (test u).locality _ _ (k-x.l)
  have he : slide S x.v t k = x.v k+t := slide_mem _ _ (h.interval
    (Finset.mem_Icc.mpr ⟨le_rfl,h.lt.le⟩))
  have hl := slide_mem x.v t h.covers.here
  have hk := h.lt
  refine ⟨rfl,by omega,?_,?_,?_,fun _ _ _ => rfl⟩
  · change slide S x.v t (k-x.l+x.l) ≤ slide S x.v t (0+x.l)-1
    rw [sub_add_cancel,zero_add,he,hl]
    linarith [h.left]
  · change x.v (k-x.l+x.l)+t ≤ x.v (0+x.l)+t-1
    rw [sub_add_cancel,zero_add]
    linarith [h.left]
  intro i hi hj
  exact slide_mem (i:=i+x.l) x.v t (h.interval (Finset.mem_Icc.mpr
    ⟨by omega,by omega⟩))

theorem Neighborhood.sum_gpd (h : x.Neighborhood S k) (u : relative C p) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) :
    (∑ i ∈ S, gpd i (x.field u.val) x.v : Gr A) I = deriv cut (x.v x.l) • x.center u I := by
  simp only [Gr.sum_apply,gpd_apply]
  have ht := sum_pd (x.smooth u.val I) S x.v
  have he : (fun t => x.field u.val (slide S x.v t) I) =ᶠ[𝓝 0]
      (fun t => cut (x.v x.l+t) • x.center u I) := by
    filter_upwards [x.diag_open S] with t ht
    exact (h.read_slide u.val I hi t ht).trans (x.read_move u t I hi)
  have hd : HasDerivAt (fun t => cut (x.v x.l+t)) (deriv cut (x.v x.l)) 0 := by
    simpa [Function.comp_def] using! (((cut_smooth.differentiable (by simp)) (x.v x.l+0)).hasDerivAt.comp
      (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (x.v x.l)))
  exact (ht.congr_of_eventuallyEq he.symm).unique (hd.smul_const _)

end Bost.An.Ops.Node
