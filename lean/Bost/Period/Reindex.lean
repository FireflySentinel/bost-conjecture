import Bost.Telescope.Later

/-! # Changes of coordinates of a based cube -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
namespace Bost.Period
open Spec OrHom Telescope GenLoop
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {j k : ℤ} {r s a b : ℕ}

section
variable {N M : Type} {D : Type*} [TopologicalSpace D] {d : D} (e : N ≃ M)

/-- The cube with the same values, in different coordinates. -/
abbrev changeAxes (p : Ω^ N D d) : Ω^ M D d := GenLoop.congr d e p

theorem inverse (p : Ω^ N D d) : changeAxes e.symm (changeAxes e p) = p :=
  (GenLoop.congr d e).symm_apply_apply p

theorem preservesHomotopy {p q : Ω^ N D d} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (changeAxes e p) (changeAxes e q) := by
  obtain ⟨w⟩ := h
  refine post_hom (fun z => w (z.1,z.2 ∘ e))
    (w.continuous.comp (continuous_fst.prodMk (continuous_pi fun i =>
      (continuous_apply (e i)).comp continuous_snd))) (fun x => w.apply_zero _)
      (fun x => w.apply_one _) ?_
  rintro t x ⟨i,hi⟩
  have hx : x ∘ e ∈ Cube.boundary N := ⟨e.symm i,by simpa using hi⟩
  exact (w.prop' t _ hx).trans (p.property _ hx)

theorem preservesTrans [DecidableEq N] [DecidableEq M] (i : N) (p q : Ω^ N D d) :
    changeAxes e (transAt i p q) = transAt (e i) (changeAxes e p) (changeAxes e q) := by
  apply GenLoop.ext
  intro x
  have hu (t : I) : Function.update x (e i) t ∘ e = Function.update (x ∘ e) i t := by
    funext m
    by_cases h : m = i <;> simp [h]
  change transAt i p q (x ∘ e) = _
  simp only [transAt,GenLoop.coe_copy,Function.comp_apply]
  split
  · exact congrArg p (hu _).symm
  · exact congrArg q (hu _).symm

end

theorem changeAxes_right {N M : Type} (e : N ≃ M) (p : OrbitLoop 𝕜 G X ι N) :
    changeAxes e (right κ p) = right κ (changeAxes e p) := rfl

theorem changeAxes_place {N M α : Type} [Fintype α] [DecidableEq α] (e : N ≃ M)
    (w : ι ⊕ α ≃ κ) (p : OrbitLoop 𝕜 G X ι N) :
    changeAxes e (place w p) = place w (changeAxes e p) := rfl

theorem changeAxes_susp {N M : Type} (e : N ≃ M) (p : OrbitLoop 𝕜 G X ι N) :
    changeAxes (Equiv.sumCongr e (Equiv.refl (B 𝕜))) (susp p) = susp (changeAxes e p) := rfl

end Bost.Period
