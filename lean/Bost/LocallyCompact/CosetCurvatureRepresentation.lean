module

public import Bost.LocallyCompact.CosetSamplingBound
public import Bost.An.Conn.Representation

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

universe uLab
variable {G : Type*} [Group G]

private theorem fisherColumn_cancel {T : Type*} (Y Z : T × ℝ → ℝ)
    (hY : ∀ z, 0 ≤ Y z) (hz : ∀ z, Y z = 0 → Z z = 0) (z : T × ℝ) :
    Real.sqrt (Y z) * fisherColumn Y Z z = Z z := by
  by_cases h : Y z = 0
  · simp [h,hz z h,fisherColumn]
  · rw [fisherColumn,mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hY z) (Ne.symm h)))]

theorem sampledLayer_sheet_pairing (F : SmoothField.{uLab, _} G) (K : F.Lab → F.Lab → ℝ)
    {E : ℝ → ℝ} (v : ℤ → ℝ) (b : ℤ → G) (T : Finset F.Lab)
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (ν : ℝ × ℝ → ℝ)
    (hY : ∀ u x, 0 ≤ F.Y (avg E v b u) x)
    (hZ : ∀ i u x, F.Y (avg E v b u) x = 0 → dY F E v b i u x = 0)
    (ht : ∀ i u x, x ∉ T → dY F E v b i u x = 0)
    (s : ℝ) (i j : ℤ)
    (hX : ∀ i, MemLp (fisherColumn (fun z : T × ℝ => F.Y (avg E v b z.2) z.1.1)
      (fun z => dY F E v b i z.2 z.1.1)) 2 (Sheet.vol T))
    (hK : MemLp (weightedTimeKernel (fun p => ν (p-(s,s))) (fun x y : T => K x.1 y.1)
      (fun u (x : T) => F.Y (avg E v b u) x.1)) 2 ((Sheet.vol T).prod (Sheet.vol T))) :
    let X := fun i => fisherColumn (fun z : T × ℝ => F.Y (avg E v b z.2) z.1.1)
      (fun z => dY F E v b i z.2 z.1.1)
    let W := weightedTimeKernel (fun p => ν (p-(s,s))) (fun x y : T => K x.1 y.1)
      (fun u (x : T) => F.Y (avg E v b u) x.1)
    (∫ z, W z*(X i z.1*X j z.2) ∂(Sheet.vol T).prod (Sheet.vol T)) =
      ∫ z, ν z*layD F K E b s i j v z := by
  dsimp only
  let Y := fun z : T × ℝ => F.Y (avg E v b z.2) z.1.1
  let Z := fun i (z : T × ℝ) => dY F E v b i z.2 z.1.1
  let X := fun i => fisherColumn Y (Z i)
  let W := weightedTimeKernel (fun p => ν (p-(s,s))) (fun x y : T => K x.1 y.1)
    (fun u (x : T) => F.Y (avg E v b u) x.1)
  change (∫ z, W z*(X i z.1*X j z.2) ∂(Sheet.vol T).prod (Sheet.vol T)) = _
  have hI : Integrable (fun z => W z*(X i z.1*X j z.2)) ((Sheet.vol T).prod (Sheet.vol T)) :=
    hK.integrable_mul (memLp_tensor (hX i) (hX j))
  rw [Sheet.vol_prod] at hI ⊢
  rw [Sheet.integral Sheet.em hI,← integral_add_left_eq_self _ (s,s)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [Fintype.sum_prod_type,layD,pair_fin K _ _ T (fun x hx => ht i _ x hx) (fun x hx => ht j _ x hx)]
  simp only [← Finset.sum_attach T, Finset.attach_eq_univ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  let q : ℝ × ℝ := (s,s)+p
  have hx := fisherColumn_cancel Y (Z i) (fun z => hY z.2 z.1.1) (fun z => hZ i z.2 z.1.1) (x,q.1)
  have hy := fisherColumn_cancel Y (Z j) (fun z => hY z.2 z.1.1) (fun z => hZ j z.2 z.1.1) (y,q.2)
  change W ((x,q.1),(y,q.2))*(X i (x,q.1)*X j (y,q.2)) =
    ν p*(K x y*Z i (x,q.1)*Z j (y,q.2))
  change ν ((q.1,q.2)-(s,s))*K x y*Real.sqrt (Y (x,q.1))*Real.sqrt (Y (y,q.2))*
    (X i (x,q.1)*X j (y,q.2)) = _
  rw [show (q.1,q.2)-(s,s) = p from add_sub_cancel_left (s,s) p]
  change Real.sqrt (Y (x,q.1))*X i (x,q.1) = Z i (x,q.1) at hx
  change Real.sqrt (Y (y,q.2))*X j (y,q.2) = Z j (y,q.2) at hy
  linear_combination ν p*K x y*Real.sqrt (Y (y,q.2))*X j (y,q.2)*hx +
    ν p*K x y*Z i (x,q.1)*hy

theorem field_cut_derivative_zero (F : SmoothField.{uLab, _} G) {E : ℝ → ℝ} (v : ℤ → ℝ) (b : ℤ → G)
    (i : ℤ) (u : ℝ) (x : F.Lab)
    (h : ∀ t : ℝ, 0 ≤ F.Y (avg E v b u+t • jmp b i) x)
    (hz : F.Y (avg E v b u) x = 0) : dY F E v b i u x = 0 := by
  rw [dY_eq]
  have hm : IsLocalMin (fun t : ℝ => F.Y (avg E v b u+t • jmp b i) x) 0 :=
    Filter.Eventually.of_forall fun t => by simpa only [zero_smul,add_zero,hz] using h t
  change deriv E (u-v i) * deriv (fun t : ℝ => F.Y (avg E v b u+t • jmp b i) x) 0 = 0
  rw [hm.deriv_eq_zero,mul_zero]

theorem sampledLayer_curvature_rep (F : SmoothField.{uLab, _} G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j) (hKabs : ∀ i j, |K i j| ≤ 1)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) {a : ℝ} (hE : Dist E a) (ha : a < 1/8)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (T : Finset F.Lab)
    (hY : ∀ u x, 0 ≤ F.Y (avg E v b u) x)
    (hZ : ∀ i u x, F.Y (avg E v b u) x = 0 → dY F E v b i u x = 0)
    (ht : ∀ i u x, x ∉ T → dY F E v b i u x = 0) {m : ℝ} (hm : 0 ≤ m)
    (hmass : ∀ u, (∑ x : T, F.Y (avg E v b u) x.1) ≤ m)
    (energy : ℤ → ℝ)
    (hcol : letI : MeasurableSpace T := ⊤
      ∀ i : ℤ,
        let X : T × ℝ → ℝ := fisherColumn
          (fun z => F.Y (avg E v b z.2) z.1.1) (fun z => dY F E v b i z.2 z.1.1)
        MemLp X 2 (Sheet.vol T) ∧ (∫ z, (X z)^2 ∂Sheet.vol T) ≤ energy i) :
    let C := sampledLayerConnection F K hKg hd ds hds hsize E hs hE ha
    let ν := sampledTimeWeight d (timeCentreChain (-1/2) ds)
    Nonempty (Rep.{uLab} univ energy (m^2*(∫ p, (ν p)^2)) (fun s => C.M v b s)) := by
  dsimp only
  let : MeasurableSpace T := ⊤
  let : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
  let σ := timeCentreChain (-1/2) ds
  let : IsProbabilityMeasure σ := timeCentreChain_probability _ _ hds
  let ν := sampledTimeWeight d σ
  let C := sampledLayerConnection F K hKg hd ds hds hsize E hs hE ha
  let X := fun i => fisherColumn (fun z : T × ℝ => F.Y (avg E v b z.2) z.1.1)
    (fun z => dY F E v b i z.2 z.1.1)
  let W := fun s => weightedTimeKernel (fun p => ν (p-(s,s))) (fun x y : T => K x.1 y.1)
    (fun u (x : T) => F.Y (avg E v b u) x.1)
  have hσ := ae_timeCentreChain_mem_Icc (-1/2) ds hds
  have hν := sampledTimeWeight_integrable hd σ hσ
  have hW (s : ℝ) := weightedTimeKernel_memLp (fun p => ν (p-(s,s)))
    (fun x y : T => K x.1 y.1) (fun u (x : T) => F.Y (avg E v b u) x.1)
    ((measurable_sampledTimeWeight hd σ).comp (measurable_id.sub measurable_const))
    (hν.2.comp_sub_right (s,s)) (fun x y => hKabs x y) (fun t i => hY t i)
    (fun i => (Y_smooth F hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id i.1).continuous.measurable)
    hm hmass
  refine ⟨⟨T × ℝ,Sheet.vol T,X,W,hcol,fun s _ => ⟨(hW s).1,(hW s).2.trans_eq ?_⟩,?_⟩⟩
  · congr 1
    exact integral_sub_right_eq_self (fun p => (ν p)^2) (s,s)
  · intro s _ i j
    have he i j := sampledLayer_sheet_pairing F K v b T ν hY hZ ht s i j
      (fun i => (hcol i).1) (hW s).1
    change C.M v b s i j = (∫ z, W s z*(X i z.1*X j z.2) ∂(Sheet.vol T).prod (Sheet.vol T)) -
      (∫ z, W s z*(X j z.1*X i z.2) ∂(Sheet.vol T).prod (Sheet.vol T))
    rw [he i j,he j i]
    have hder := cosetLayer_curvature_timeSample F K hd σ hσ hs v hb s i j
    have hInt (i j : ℤ) : Integrable (fun z => ν z*layD F K E b s i j v z) := by
      let S := Icc (-1/2-ds.sum-d) (-1/2+ds.sum+d) ×ˢ Icc (-1/2-ds.sum-d) (-1/2+ds.sum+d)
      have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
      obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (layD_cont F K hb hs s i j v).continuousOn
      have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
      have hB₀ : 0 ≤ max 0 B := le_max_left _ _
      have hre : (fun z => ν z*layD F K E b s i j v z) =
          fun z => ν z*S.indicator (layD F K E b s i j v) z := by
        funext z
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz]
        · have hνz : ν z = 0 := by
            by_contra h
            exact hz (sampledTimeWeight_support hd σ hσ h)
          rw [hνz,zero_mul,zero_mul]
      rw [hre]
      refine hν.1.mul_bdd (c := max 0 B)
        (((layD_cont F K hb hs s i j v).measurable.indicator hS).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        exact (hB z hz).trans (le_max_right _ _)
      · rw [indicator_of_notMem hz,norm_zero]
        exact hB₀
    change (Conn.pd (fun w => C.a w b s j) i v - Conn.pd (fun w => C.a w b s i) j v) = _
    have hCoeff (k : ℤ) (w : ℤ → ℝ) : C.a w b s k = cosetLayerCoefficient F K ν E w b s k := by
      simp [C,ν,σ,sampledLayerConnection,cosetLayerConnection,hb]
    simp_rw [hCoeff]
    rw [hder]
    simp_rw [mul_sub]
    exact integral_sub (hInt i j) (hInt j i)

private theorem deriv_zero_off_distribution {E : ℝ → ℝ} {a u : ℝ} (hE : Dist E a)
    (hu : u < -a ∨ a < u) : deriv E u = 0 := by
  rcases hu with hu | hu
  · have he : E =ᶠ[nhds u] fun _ => (0:ℝ) := (gt_mem_nhds hu).mono fun t ht => hE.zero t ht.le
    rw [he.deriv_eq,deriv_const]
  · have he : E =ᶠ[nhds u] fun _ => (1:ℝ) := (lt_mem_nhds hu).mono fun t ht => hE.one t ht
    rw [he.deriv_eq,deriv_const]

theorem sampledLayer_curvature_rep_of_fisher (F : SmoothField.{uLab, _} G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j) (hKabs : ∀ i j, |K i j| ≤ 1)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) {a : ℝ} (hE : Dist E a) (ha₀ : 0 ≤ a) (ha : a < 1/8)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (T : Finset F.Lab)
    (hY : ∀ u x, 0 ≤ F.Y (avg E v b u) x)
    (hZ : ∀ i u x, F.Y (avg E v b u) x = 0 → dY F E v b i u x = 0)
    (ht : ∀ i u x, x ∉ T → dY F E v b i u x = 0) {m : ℝ} (hm : 0 ≤ m)
    (hmass : ∀ u, (∑ x : T, F.Y (avg E v b u) x.1) ≤ m)
    (energy : ℤ → ℝ)
    (hFisher : ∀ i u, (∑ x : T, (dY F E v b i u x.1)^2 / F.Y (avg E v b u) x.1) ≤ energy i) :
    let C := sampledLayerConnection F K hKg hd ds hds hsize E hs hE ha
    let ν := sampledTimeWeight d (timeCentreChain (-1/2) ds)
    Nonempty (Rep.{uLab} univ (fun i => 2*a*energy i) (m^2*(∫ p, (ν p)^2)) (fun s => C.M v b s)) := by
  refine sampledLayer_curvature_rep F K hKg hKabs hd ds hds hsize E hs hE ha v hb T hY hZ ht hm hmass _ ?_
  intro i
  let : MeasurableSpace T := ⊤
  let Y := fun z : T × ℝ => F.Y (avg E v b z.2) z.1.1
  let Z := fun z : T × ℝ => dY F E v b i z.2 z.1.1
  let : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
  have hYm (x : T) : Measurable (fun u => Y (x,u)) :=
    (Y_smooth F hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id x.1).continuous.measurable
  have hZm (x : T) : Measurable (fun u => Z (x,u)) :=
    (dY_smooth F hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id i x.1).continuous.measurable
  have hzero (u : ℝ) (hu : u ∉ Icc (v i-2*(a/2)) (v i+2*(a/2))) (x : T) : Z (x,u) = 0 := by
    have hfar : u-v i < -a ∨ a < u-v i := by
      rcases not_and_or.mp hu with hu | hu
      · exact Or.inl (by linarith [lt_of_not_ge hu])
      · exact Or.inr (by linarith [lt_of_not_ge hu])
    change dY F E v b i u x.1 = 0
    rw [dY_eq,deriv_zero_off_distribution hE hfar,zero_mul]
  obtain ⟨hX,hXnorm⟩ := fisherColumn_memLp Y Z (fun z => hY z.2 z.1.1)
    hYm hZm (v := v i) (d := a/2) (by linarith) hzero (hFisher i)
  exact ⟨hX,hXnorm.trans_eq (by ring)⟩

end Bost.LocallyCompact
