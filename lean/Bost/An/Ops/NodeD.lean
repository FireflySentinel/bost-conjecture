import Bost.An.Ops.RelativeProduct

/-! # Covariant differentiation at an arbitrary endpoint -/
noncomputable section
open Function Filter Topology
namespace Bost.An.Ops.Node
open Gr space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {x : Node H}

def field (x : Node H) (u : space C p) :=
  (rep u).atCut x.b x.tame x.l x.c

theorem smooth (x : Node H) (u : space C p) : GCD 1 (x.field u) :=
  (((test u).smooth _ _).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).pull _

omit [Group H] in
theorem Tail.past (h : x.Tail) : Ops.past x.b x.l = x.b := by
  funext i
  rcases le_total i x.l with he|he
  · rw [Ops.past,min_eq_left he]
  rw [Ops.past,min_eq_right he,h i he]

theorem diff (hx : x.Tail) (u : space C p)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    x.read (D u) I = cov (C.liftForm A x.b x.l) (x.field u) x.v I := by
  have he := (start_shift C x.tame x.l).form 0
  rw [hx.past,Reidx.shift_apply,zero_add] at he
  rw [read_eq _ _ hi,D_apply,field,State.atCut,cov,cov,d_pull
    (((test u).smooth _ _).of_le (by norm_num)),Conn.liftForm,Conn.liftForm,← he,pull,pull,pull,
    ← push_mapHom,← map_mul,← map_add,push_shift_apply]
  rfl

def adapt (x : Node H) (v : ℤ → ℝ) (hv : OpenCuts v) : Node H :=
  { x with v := v, cuts := hv }

omit [Group H] in
theorem diag_open (x : Node H) (S : Finset ℤ) :
    ∀ᶠ t in 𝓝 (0:ℝ), OpenCuts (slide S x.v t) := by
  have hc (i : ℤ) : Continuous (fun t => slide S x.v t i) := by
    by_cases h : i ∈ S
    · simp only [slide_mem _ _ h]; fun_prop
    simp only [slide,updateFinset,h,dite_false]; fun_prop
  have he : slide S x.v 0 = x.v := by simpa [slide] using updateFinset_self S x.v
  obtain ⟨k,hk⟩ := x.cuts.past
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), slide S x.v t k < slide S x.v t 0 - 1 :=
    (hc k).continuousAt.eventually_lt ((hc 0).sub continuous_const).continuousAt (by rwa [he])
  let J := S ∪ S.image (· - 1)
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ J, slide S x.v t i < slide S x.v t (i+1) :=
    J.eventually_all.mpr fun i _ => (hc i).continuousAt.eventually_lt
      (hc (i+1)).continuousAt (by rw [he]; exact x.cuts.strict (by omega))
  filter_upwards [hp,hm] with t h h'
  refine ⟨strictMono_int_of_lt_succ fun i => ?_,k,h⟩
  by_cases hi : i ∈ J
  · exact h' _ hi
  have ha : i ∉ S := fun e => hi (Finset.mem_union_left _ e)
  have hb : i+1 ∉ S := fun e => hi (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨_,e,by omega⟩))
  simpa [slide,updateFinset,ha,hb] using (x.cuts.strict (by omega : i < i+1))

end Bost.An.Ops.Node
