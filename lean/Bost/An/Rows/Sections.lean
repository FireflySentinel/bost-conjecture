import Bost.An.Rows.Order

/-! # Bounded continuous functions on the disjoint union of time simplices -/
noncomputable section
open Filter Topology MeasureTheory
namespace Bost.An.Rows

abbrev Points (H : Type) := Σ x : Chart H, ↥(simplex x.m)
abbrev Sections (H : Type) (A : Type*) [NormedAddCommGroup A] := BoundedContinuousFunction (Points H) A

variable {H : Type} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {m : ℕ}

open Classical in
def ev (x : Chart H) (t : Fin x.m → ℝ) : Sections H A →L[ℝ] A :=
  if h : t ∈ simplex x.m then BoundedContinuousFunction.evalCLM ℝ (⟨x,⟨t,h⟩⟩ : Points H)
  else 0

theorem ev_apply (x : Chart H) {t : Fin x.m → ℝ} (ht : t ∈ simplex x.m) (F : Sections H A) :
    ev x t F = F ⟨x,⟨t,ht⟩⟩ := by simp [ev,ht]

theorem ev_norm (x : Chart H) (t : Fin x.m → ℝ) (F : Sections H A) :
    ‖ev x t F‖ ≤ ‖F‖ := by
  by_cases ht : t ∈ simplex x.m
  · rw [ev_apply x ht]
    exact F.norm_coe_le_norm _
  · simp [ev,ht]

theorem ev_cont (x : Chart H) (F : Sections H A) :
    ContinuousOn (fun t => ev x t F) (simplex x.m) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert F.continuous.comp (continuous_sigmaMk (σ := fun y : Chart H => ↥(simplex y.m))
    (i:=x)) using 1
  funext t
  exact ev_apply x t.property F

def sect (f : ∀ x : Chart H, (Fin x.m → ℝ) → A)
    (hc : ∀ x, ContinuousOn (f x) (simplex x.m))
    (C : ℝ) (hb : ∀ x : Chart H, ∀ t : Fin x.m → ℝ, t ∈ simplex x.m → ‖f x t‖ ≤ C) : Sections H A :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q : Points H => f q.1 q.2.val)
    (continuous_sigma_iff.mpr fun i => continuousOn_iff_continuous_domRestrict.mp (hc i))
    C (fun q => hb _ _ q.2.property)

theorem ev_sect (f : ∀ x : Chart H, (Fin x.m → ℝ) → A)
    (hc : ∀ x, ContinuousOn (f x) (simplex x.m))
    (C : ℝ) (hb : ∀ x : Chart H, ∀ t : Fin x.m → ℝ, t ∈ simplex x.m → ‖f x t‖ ≤ C)
    (x : Chart H) {t : Fin x.m → ℝ} (ht : t ∈ simplex x.m) :
    ev x t (sect f hc C hb) = f x t := ev_apply x ht _

theorem sect_norm {F : Sections H A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Chart H, ∀ t : Fin x.m → ℝ, t ∈ simplex x.m → ‖ev x t F‖ ≤ C) : ‖F‖ ≤ C := by
  refine (BoundedContinuousFunction.norm_le hC).mpr ?_
  rintro ⟨x,t,ht⟩
  exact (ev_apply x ht F) ▸ h x t ht

def toInterior (t : Fin m → ℝ) (r : ℝ) (i : Fin m) :=
  (1-r)*t i + r*((i.val+1:ℝ)/(m+1:ℝ))

theorem interior_approach {t : Fin m → ℝ} (ht : t ∈ simplex m)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Interior (toInterior t r) := by
  have hp : 0 ≤ 1-r := by linarith
  have ha (i : Fin m) : 0 < toInterior t r i :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp (ht.2 i).1) (by positivity)
  have hi : StrictMono (toInterior t r) := by
    intro i j hij
    refine add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (ht.1 hij.le) hp) ?_
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
      (by exact_mod_cast Nat.add_lt_add_right hij 1) (by positivity)) hr
  refine ⟨⟨hi.monotone,fun i => ⟨(ha i).le,?_⟩⟩,hi,ha⟩
  have he : (i.val+1:ℝ)/(m+1:ℝ) ≤ 9 := by
    apply le_trans _ (by norm_num : (1:ℝ) ≤ 9)
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right i.isLt.le 1)
  unfold toInterior
  linarith [mul_le_mul_of_nonneg_left (ht.2 i).2 hp,mul_le_mul_of_nonneg_left he hr.le]

theorem interior_dense {t : Fin m → ℝ} (ht : t ∈ simplex m) :
    t ∈ closure {u | Interior (m:=m) u} := by
  have hc : Continuous (toInterior t) := by unfold toInterior; fun_prop
  have h : Tendsto (toInterior t) (𝓝[>] 0) (𝓝 t) := by
    simpa [show toInterior t 0 = t by ext; simp [toInterior]] using
      (hc.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
  apply mem_closure_of_tendsto h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr' using interior_approach ht hr hr'

theorem ev_ext {F G : Sections H A}
    (h : ∀ x : Chart H, ∀ t : Fin x.m → ℝ, t ∈ simplex x.m → ev x t F = ev x t G) : F = G := by
  ext ⟨x,t,ht⟩
  simpa only [ev_apply x ht] using h x t ht

theorem ev_sep (F G : Sections H A)
    (h : ∀ x : Chart H, ∀ t : Fin x.m → ℝ, Interior t → ev x t F = ev x t G) : F = G := by
  refine ev_ext fun x t ht => ?_
  let U := {s : Fin x.m → ℝ | Interior s}
  have hU : U ⊆ simplex x.m := fun _ hu => hu.1
  have : NeBot (𝓝[U] t) := mem_closure_iff_nhdsWithin_neBot.mp (interior_dense ht)
  have he : (fun s => ev x s F) =ᶠ[𝓝[U] t] fun s => ev x s G :=
    Filter.mem_of_superset self_mem_nhdsWithin fun s hs => h x s hs
  exact tendsto_nhds_unique (((ev_cont x F t ht).mono hU).tendsto.congr' he)
    ((ev_cont x G t ht).mono hU).tendsto

end Bost.An.Rows
