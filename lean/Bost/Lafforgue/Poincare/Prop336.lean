module

public import Bost.Lafforgue.Poincare.Prop336Aux

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem JAmb_mem {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (x : ℂ × C.wLp s p) :
    (C.JAmb (x.1, (x.2 : C.Amb))).2 ∈ C.wLp s p :=
  C.p336_ambOf_mem_of_memLp (C.p336_memLp_Jraw hz x.1 (C.memLp_wt x.2))

noncomputable def Jlin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (ℂ × C.wLp s p) →ₗ[ℂ] (ℂ × C.wLp s p) where
  toFun x := ((C.JAmb (x.1, (x.2 : C.Amb))).1, ⟨(C.JAmb (x.1, (x.2 : C.Amb))).2, C.JAmb_mem hz x⟩)
  map_add' x y := by
    have h := C.p336_Jraw_add_amb hz x.1 y.1 (C.memLp_wt x.2) (C.memLp_wt y.2)
    exact Prod.ext h.1 (Subtype.ext h.2)
  map_smul' a x := by
    have h := C.p336_Jraw_smul_amb hz a x.1 (C.memLp_wt x.2)
    exact Prod.ext h.1 (Subtype.ext h.2)

theorem p336_norm_Jlin_le {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (M : ℝ)
    (hM : ∀ (c : ℂ) (f : V → Lam V), MemLp (fun A => wt s A • f A) p C.vol →
      ‖(C.Jraw (c, f)).1‖ ≤ M * (eLpNorm (fun A => wt s A • f A) p C.vol).toReal ∧
      (eLpNorm (fun A => wt s A • (C.Jraw (c, f)).2 A) p C.vol).toReal ≤
        M * (eLpNorm (fun A => wt s A • f A) p C.vol).toReal)
    (x : ℂ × C.wLp s p) : ‖C.Jlin hz x‖ ≤ max M 0 * ‖x‖ := by
  have hx := C.memLp_wt x.2
  obtain ⟨h1, h2⟩ := hM x.1 _ hx
  have hn := C.norm_wLp s p x.2
  have hY : ‖(C.Jlin hz x).2‖ = (eLpNorm (fun A => wt s A •
      (C.Jraw (x.1, ((x.2 : C.Amb) : V → Lam V))).2 A) p C.vol).toReal := by
    rw [C.norm_wLp]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [C.pt_coe_ambOf (C.p336_aesm_Jraw hz x.1 hx)] with A hA
    change wt s A • ((C.ambOf (C.Jraw (x.1, ((x.2 : C.Amb) : V → Lam V))).2 : C.Amb) :
      V → Lam V) A = _
    rw [hA]
  have hk : ∀ t : ℝ, t ≤ M * ‖x.2‖ → t ≤ max M 0 * ‖x‖ := fun t ht =>
    ht.trans ((mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le x) (le_max_right M 0)))
  rw [Prod.norm_def]
  refine max_le (hk _ ?_) (hk _ ?_)
  · rw [hn]
    exact h1
  · rw [hY, hn]
    exact h2

theorem exists_Jlin_bound {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    ∃ M : ℝ, ∀ x, ‖C.Jlin hz x‖ ≤ M * ‖x‖ := by
  obtain ⟨M, hM⟩ := C.Jraw_bound {(s, p)} isCompact_singleton
    (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact hz)
  exact ⟨max M 0, C.p336_norm_Jlin_le hz M fun c f hf => (hM (s, p) rfl c f hf).2⟩

open Classical in
noncomputable def Jop (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  if hz : C.region s p then
    (C.Jlin hz).mkContinuous (Classical.choose (C.exists_Jlin_bound hz))
      (Classical.choose_spec (C.exists_Jlin_bound hz))
  else 0

theorem Jop_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (x : ℂ × C.wLp s p) :
    (C.Jop s p x).1 = (C.JAmb (x.1, (x.2 : C.Amb))).1 ∧
      ((C.Jop s p x).2 : C.Amb) = (C.JAmb (x.1, (x.2 : C.Amb))).2 := by
  simp only [Jop, hz, ↓reduceDIte]
  exact ⟨rfl, rfl⟩

theorem Jop_bound (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K) (hKr : ∀ z ∈ K, C.region z.1 z.2) :
    ∃ M : ℝ, ∀ z ∈ K, ∀ (_ : Fact (1 ≤ z.2)) (x : ℂ × C.wLp z.1 z.2),
      ‖C.Jop z.1 z.2 x‖ ≤ M * ‖x‖ := by
  obtain ⟨M, hM⟩ := C.Jraw_bound K hK hKr
  refine ⟨max M 0, fun z hzK _ x => ?_⟩
  have hz := hKr z hzK
  have he : C.Jop z.1 z.2 x = C.Jlin hz x := by
    simp only [Jop, hz, ↓reduceDIte]
    rfl
  rw [he]
  exact C.p336_norm_Jlin_le hz M (fun c f hf => (hM z hzK c f hf).2) x

noncomputable def oneAmb : C.Amb := C.ambOf (C.frmT (constForm 1))

theorem oneAmb_mem {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) : C.oneAmb ∈ C.wLp s p := by
  have hconst : C.frmT (constForm 1) = fun _ => C.frmT (constForm 1) 0 :=
    funext fun A => C.p336_frmT_constForm_one A
  have hm : MemLp (fun A => wt s A • C.frmT (constForm 1) A) p C.vol := by
    rw [hconst]
    exact C.p336_memLp_wt_const hz _
  exact C.p336_ambOf_mem_of_memLp hm

end Chart

end Bost.Lafforgue
