module

public import Bost.An.Rows.UniformOp
public import Bost.An.Ops.Transport

@[expose] public section

noncomputable section
open scoped ContDiff
namespace Bost.An
open Gr Rows.SmoothFamily
universe uState
variable {H : Type uState} [Group H] {ι : Type uState}

theorem Pattern.factors {α β γ : Type*} {f : α → β} {g : α → γ}
    (hf : Pattern f) (he : ∀ i j, f i = f j → g i = g j) : Pattern g := by
  let r := fun i : Set.range f => g i.property.choose
  let := Set.Finite.fintype hf
  exact (Set.finite_range r).subset fun _ ⟨x,hx⟩ =>
    ⟨⟨_,⟨x,rfl⟩⟩,(he _ x (Exists.choose_spec (show ∃ i, f i = f x from ⟨x,rfl⟩))).trans hx⟩

theorem Gr.CD.plot {f : (ℤ → ℝ) → ℝ} (hf : CD ∞ f)
    (S : Finset ℤ) (h : ∀ v w, (∀ i ∈ S, v i = w i) → f v = f w) : Plot f := by
  intro E _ _ _ v hv
  have he (x : E) : f (v x) = f (Function.updateFinset 0 S (fun j => v x j)) :=
    h _ _ fun i hi => by simp [Function.updateFinset,hi]
  simp_rw [he]
  exact (hf S 0).comp (contDiff_pi.mpr fun i => hv i)

namespace Conn
variable {C : Conn H} {b : ℤ → H} {S : Finset ℤ}

theorem FinitePatterns.all (h : C.FinitePatterns) {b : ι → ℤ → H}
    (hb : ∀ x i, b x i ≠ b x (i+1) → i ∈ S) :
    Pattern fun x v => C.a v (b x) := by
  have hf := Pattern.pi (F := fun x (i : S) (z : (ℤ → ℝ) × ℝ) => C.a z.1 (b x) z.2 i)
    (fun i => h b S hb i)
  refine hf.factors ?_
  intro x y he
  funext v t i
  by_cases hi : i ∈ S
  · exact congrFun (congrFun he ⟨i,hi⟩) (v,t)
  rw [C.jump _ _ _ _ (Classical.byContradiction fun e => hi (hb x i e)),
    C.jump _ _ _ _ (Classical.byContradiction fun e => hi (hb y i e))]

theorem FinitePatterns.form (h : C.FinitePatterns) {b : ι → ℤ → H}
    (hb : ∀ x i, b x i ≠ b x (i+1) → i ∈ S) (l : ℤ) (I : Finset ℤ) :
    Pattern fun x v => C.form (b x) l v I := by
  refine (h.all hb).factors ?_
  intro x y he
  have ha (v : ℤ → ℝ) := congrFun he v
  unfold Conn.form endpoint
  simp only [theta,ha]

theorem FinitePatterns.z (h : C.FinitePatterns) {b : ι → ℤ → H}
    (hb : ∀ x i, b x i ≠ b x (i+1) → i ∈ S) (l r : ℤ) :
    Pattern fun x => C.z (b x) l r := by
  refine (h.all hb).factors ?_
  intro x y he
  have ha (v : ℤ → ℝ) := congrFun he v
  funext v
  simp only [Conn.z,logZ,theta,ha]

variable (C)

theorem plot_form (hb : Tame b) (l : ℤ) (I : Finset ℤ) :
    Plot fun v => C.form b l v I := by
  refine (C.gcd_form hb l I).plot (insert l hb.toFinset) ?_
  intro v w e
  have ha (s : ℝ) (i : ℤ) := C.irrel v w b s i fun j hj =>
    e j (Finset.mem_insert_of_mem (hb.mem_toFinset.mpr hj))
  unfold form endpoint
  simp only [theta,e l (Finset.mem_insert_self _ _),ha]

theorem plot_z (hb : Tame b) (l r : ℤ) : Plot (C.z b l r) := by
  refine (C.cd_z hb l r).plot (insert l (insert r hb.toFinset)) ?_
  intro v w e
  have ha (s : ℝ) (i : ℤ) := C.irrel v w b s i fun j hj =>
    e j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hb.mem_toFinset.mpr hj)))
  simp only [z,logZ,theta,e l (by simp),e r (by simp),ha]

end Conn
end Bost.An
