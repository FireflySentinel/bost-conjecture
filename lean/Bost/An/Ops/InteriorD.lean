import Bost.An.Ops.NodeSlide

/-! # The normal component of the covariant derivative -/
noncomputable section
open Function Filter Topology
namespace Bost.An.Ops.Node
open Gr space Kernel
variable {H : Type} [Group H] {x : Node H} {S : Finset ℤ} {k : ℤ}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

omit [Group H] [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem Covers.congr (h : x.Covers S) {f g : Gr A}
    (he : ∀ I, (∀ i ∈ I, i ≤ x.l) → f I = g I)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) : interior S f I = interior S g I := by
  rw [interior_apply,interior_apply,Gr.sum_apply,Gr.sum_apply]
  refine Finset.sum_congr rfl fun i hs => ?_
  have hj : ∀ j ∈ insert i I, j ≤ x.l := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h.old _ hs
    exact hi _ hj
  rw [ins_apply,ins_apply,he _ hj]

theorem Covers.horizontal (h : x.Covers S) (u : relative C p) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) : interior S (x.read u.val) I = 0 := by
  rw [h.congr (g:=cut (x.v x.l) • x.center u) (x.read_center u) I hi,Node.interior_smul,
    Gr.smul_apply,center_horizontal u h I hi,smul_zero]

theorem Neighborhood.interior_d (h : x.Neighborhood S k) (u : relative C p) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) :
    interior S (d (x.field u.val) x.v) I = deriv cut (x.v x.l) • x.center u I := by
  have hc := congrArg (fun f : Gr A => f I) (cartan (x.smooth u.val) S x.v)
  have hz : d (fun v => interior S (x.field u.val v)) x.v I = 0 := by
    rw [d_apply]
    refine Finset.sum_eq_zero fun i ha => ?_
    have he : (fun t => interior S (x.field u.val (update x.v i t)) (I.erase i)) =ᶠ[𝓝 (x.v i)]
        (fun _ => (0:A)) := by
      filter_upwards [h.perturb i] with t ht
      obtain ⟨ht,hS⟩ := ht
      exact hS.horizontal u _ (fun j hj => hi j (Finset.mem_erase.mp hj).2)
    rw [pd,he.deriv_eq,deriv_const,smul_zero]
  dsimp only [Gr.add_apply] at hc
  rw [hz,add_zero] at hc
  exact hc.trans (h.sum_gpd u I hi)

theorem Neighborhood.interior_D (h : x.Neighborhood S k) (hx : x.Tail) (u : relative C p)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    interior S (x.read (D u.val)) I = deriv cut (x.v x.l) • x.center u I := by
  rw [h.covers.congr (diff hx u.val) I hi,cov,map_add,Gr.add_apply,h.interior_d u I hi,
    interior_mul,Conn.liftForm,interior_map,C.interior_form x.tame h.jumps h.covers.here,
    map_zero,zero_mul,zero_add,Gr.mul_apply]
  refine (add_eq_left.mpr (Finset.sum_eq_zero fun J _ => ?_))
  rw [show interior S (x.field u.val x.v) (I \ J) = 0 from
    h.covers.horizontal u _ (fun i he => hi _ (Finset.mem_sdiff.mp he).1),mul_zero,smul_zero]

end Bost.An.Ops.Node
