module

public import Bost.Amenable.Asymptotic.CompactUniform
public import Bost.Amenable.Asymptotic.Reparametrization
public import Bost.Amenable.Asymptotic.DenseExtension
public import Bost.Amenable.Asymptotic.Extension
public import Bost.KK.SuspensionAlgebra

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

local notation "T" => Set.Ici (1 : ℝ)

theorem continuous_scalarCoefficientSection {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] :
    Continuous fun p : C₀(X, ℂ) × V => scalarCoefficientSection p.1 p.2 := by
  let L : C₀(X, ℂ) →ₗ[ℂ] V →ₗ[ℂ] C₀(X, V) := LinearMap.mk₂ ℂ scalarCoefficientSection
    (fun f f' x => ZeroAtInftyContinuousMap.ext fun z => add_smul (f z) (f' z) x)
    (fun c f x => ZeroAtInftyContinuousMap.ext fun z => mul_smul c (f z) x)
    (fun f x y => ZeroAtInftyContinuousMap.ext fun z => smul_add (f z) x y)
    (fun c f x => ZeroAtInftyContinuousMap.ext fun z => smul_comm (f z) c x)
  refine (L.mkContinuous₂ 1 fun f x => ?_).continuous₂
  rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg x))).mpr
    fun z => ?_
  change ‖f z • x‖ ≤ _
  rw [norm_smul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f)]
  exact mul_le_mul_of_nonneg_right (f.toBCF.norm_coe_le_norm z) (norm_nonneg x)

variable {G J D A R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [NonUnitalCStarAlgebra J] [CStarAlgebra D]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra R] [SeparableSpace R]
  {αJ : IsometricAction ℂ G J} [αJ.StronglyContinuous]
  {αA : IsometricAction ℂ G A} [αA.StronglyContinuous] [αA.PreservesStar]
  {αR : IsometricAction ℂ G R} [αR.StronglyContinuous]
  {ι : J →⋆ₙₐ[ℂ] D} {S : Set D}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [αA.PreservesStar]
  [αR.StronglyContinuous] in
theorem exists_composite_agreement (hι : Function.Injective ι) (π : A →⋆ₙₐ[ℂ] D) (P Q : D)
    (v : QuasicentralUnit αJ ι S) (u : T → A) (β : R →⋆ₙₐ[ℂ] C₀(openCube 1, ℂ))
    (ψ : AsymptoticMorphism (suspensionAction αA 1) αJ)
    (hψ : ∀ (f : C₀(openCube 1, ℂ)) (c : A), Tendsto (fun t =>
      ι (ψ.map t (scalarCoefficientSection f c)) -
        cfc (extendZero cubeCoordinate f) (ι (v.unit t)) * (π c * Q)) atTop (𝓝 0))
    (φ : AsymptoticMorphism αR αA)
    (hφ : ∀ x : R, Tendsto (fun t => π (φ.map t x) -
      cfc (extendZero cubeCoordinate (β x)) (π (u t)) * P) atTop (𝓝 0))
    (σ : AsymptoticMorphism (suspensionAction αR 1) (suspensionAction αA 1))
    (hσ : ∀ (f : Susp 1 R), ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      ‖σ.map t f x - φ.map t (f x)‖ < ε) :
    ∃ (d : ℕ → Susp 1 R) (r₀ : T → ℝ), DenseRange d ∧ HasContinuousBound r₀ ∧ ∀ r : T → T, (∀ t, r₀ t ≤ r t) →
      ∀ χ : AsymptoticMorphism (suspensionAction αR 1) αJ,
      (∀ x : StarExpr, Tendsto (fun t =>
        χ.map t (x.eval d) - ψ.map (r t) (σ.map t (x.eval d))) atTop (𝓝 0)) →
      ∀ Φ : AsymptoticMorphism (suspensionAction αR 1) αJ,
      (∀ (f : C₀(openCube 1, ℂ)) (a : R), Tendsto (fun t =>
        ι (Φ.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (ι (v.unit (r t))) *
            (cfc (extendZero cubeCoordinate (β a)) (π (u t)) * (P * Q))) atTop (𝓝 0)) →
      AsymptoticEquivalent χ Φ := by
  have : LocallyCompactSpace (openCube 1) := isOpen_openCube_one.locallyCompactSpace
  obtain ⟨fd, hfd⟩ := exists_dense_seq C₀(openCube 1, ℂ)
  obtain ⟨ad, had⟩ := exists_dense_seq R
  let e (p : ℕ × ℕ) : Susp 1 R := scalarCoefficientSection (fd p.1) (ad p.2)
  have hdense : Dense (Submodule.span ℂ (range e) : Set (Susp 1 R)) := by
    refine dense_closure.mp (denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := openCube 1)
      (V := R) |>.mono ?_)
    rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul f a =>
      rw [c0CoefficientTensor_tmul]
      have hc : Continuous fun p : C₀(openCube 1, ℂ) × R =>
          scalarCoefficientSection p.1 p.2 := continuous_scalarCoefficientSection
      have hmem : (f, a) ∈ closure (range (Prod.map fd ad)) := (hfd.prodMap had) (f, a)
      refine map_mem_closure (f := fun p : C₀(openCube 1, ℂ) × R =>
        scalarCoefficientSection p.1 p.2) (x := (f, a)) hc hmem ?_
      rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨p, rfl⟩
    | add v w hv hw =>
      rw [map_add]
      exact map_mem_closure₂ continuous_add hv hw fun _ ha _ hb => add_mem ha hb
  have : SeparableSpace (Susp 1 R) := by
    have h : IsSeparable (univ : Set (Susp 1 R)) := by
      rw [← hdense.closure_eq]
      exact ((countable_range e).isSeparable.span (R := ℂ)).closure
    exact isSeparable_univ_iff.mp h
  obtain ⟨d₀, hd₀⟩ := exists_dense_seq (Susp 1 R)
  let d (n : ℕ) : Susp 1 R := if Even n then d₀ (n / 2) else e (Nat.unpair (n / 2))
  have hd : DenseRange d := hd₀.mono (by
    rintro _ ⟨k, rfl⟩
    refine ⟨2 * k, ?_⟩
    change (if Even (2 * k) then d₀ (2 * k / 2) else _) = _
    rw [ite_eq_left (even_two_mul k), Nat.mul_div_cancel_left k two_pos])
  have hde (p : ℕ × ℕ) : d (2 * Nat.pair p.1 p.2 + 1) = e p := by
    change (if Even (2 * Nat.pair p.1 p.2 + 1) then _ else
      e (Nat.unpair ((2 * Nat.pair p.1 p.2 + 1) / 2))) = _
    rw [ite_eq_right (Nat.not_even_two_mul_add_one _),
      show (2 * Nat.pair p.1 p.2 + 1) / 2 = Nat.pair p.1 p.2 by omega, Nat.unpair_pair]
  let fn (n : ℕ) : C₀(openCube 1, ℂ) := fd (Nat.unpair n).1
  let an (n : ℕ) : R := ad (Nat.unpair n).2
  let en (n : ℕ) : Susp 1 R := scalarCoefficientSection (fn n) (an n)
  let F (n : ℕ) (s : T) (p : Susp 1 A × A) : D :=
    ι (ψ.map s p.1) - cfc (extendZero cubeCoordinate (fn n)) (ι (v.unit s)) * (π p.2 * Q)
  let g (n : ℕ) (p : Susp 1 A × A) : ℝ := ‖p.1 - scalarCoefficientSection (fn n) p.2‖
  have hιc : Isometry ι :=
    AddMonoidHomClass.isometry_of_norm ι fun x => NonUnitalStarAlgHom.norm_map ι hι x
  have hcfc (f : C₀(openCube 1, ℂ)) (s : T) :
      ‖cfc (extendZero cubeCoordinate f) (ι (v.unit s))‖ ≤ ‖f‖ := by
    have : IsStarNormal (ι (v.unit s)) :=
      ((isSelfAdjoint_unit αJ ι v s).map ι).isStarNormal
    refine norm_cfc_le (norm_nonneg f) fun z _ => ?_
    exact extendZero_cases (P := fun a _ _ => ‖a‖ ≤ ‖f‖) cubeCoordinate f f f
      (fun x => f.toBCF.norm_coe_le_norm x) (by rw [norm_zero]; exact norm_nonneg f)
      isOpenEmbedding_cubeCoordinate.injective z
  have hFeq (n : ℕ) : Equicontinuous (F n) := by
    have h1 : Equicontinuous fun (s : T) (p : Susp 1 A × A) => ι (ψ.map s p.1) := by
      refine fun p => Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mpr fun ε hε => ?_
      have h := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp
        (ψ.equicontinuous p.1) ε hε
      filter_upwards [continuous_fst.continuousAt.eventually h] with p' hp' s
      rw [hιc.dist_eq]
      exact hp' s
    have h2 : Equicontinuous fun (s : T) (p : Susp 1 A × A) =>
        cfc (extendZero cubeCoordinate (fn n)) (ι (v.unit s)) * (π p.2 * Q) := by
      refine (LipschitzWith.uniformEquicontinuous _ (‖fn n‖₊ * ‖Q‖₊) fun s => ?_).equicontinuous
      refine LipschitzWith.of_dist_le_mul fun p p' => ?_
      rw [dist_eq_norm, ← mul_sub, ← sub_mul, ← map_sub, NNReal.coe_mul, coe_nnnorm, coe_nnnorm,
        mul_assoc]
      refine (norm_mul_le _ _).trans (mul_le_mul (hcfc _ _) ?_ (norm_nonneg _) (norm_nonneg _))
      refine (norm_mul_le _ _).trans ?_
      rw [mul_comm ‖Q‖]
      refine mul_le_mul_of_nonneg_right ((NonUnitalStarAlgHom.norm_apply_le π _).trans ?_)
        (norm_nonneg _)
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans_eq Prod.dist_eq.symm
    refine fun p => Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    filter_upwards [Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (h1 p) (ε / 2)
      (half_pos hε), Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (h2 p) (ε / 2)
      (half_pos hε)] with p' hp1 hp2 s
    refine lt_of_le_of_lt (dist_sub_sub_le _ _ _ _) ?_
    linarith [hp1 s, hp2 s]
  have hsecc (f : C₀(openCube 1, ℂ)) : Continuous fun c : A => scalarCoefficientSection f c :=
    continuous_scalarCoefficientSection.comp (continuous_const.prodMk continuous_id)
  have hgc (n : ℕ) : Continuous (g n) :=
    (continuous_fst.sub ((hsecc (fn n)).comp continuous_snd)).norm
  have hFpt (n : ℕ) (p : Susp 1 A × A) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s in atTop, ‖F n s p‖ ≤ g n p + ε := by
    have h := (hψ (fn n) p.2).norm
    rw [norm_zero] at h
    filter_upwards [ψ.eventually_norm_sub_le p.1 (scalarCoefficientSection (fn n) p.2)
      (half_pos hε), h.eventually_le_const (half_pos hε)] with s h1 h2
    have e' : F n s p = (ι (ψ.map s p.1) - ι (ψ.map s (scalarCoefficientSection (fn n) p.2))) +
        (ι (ψ.map s (scalarCoefficientSection (fn n) p.2)) -
          cfc (extendZero cubeCoordinate (fn n)) (ι (v.unit s)) * (π p.2 * Q)) := by
      change _ - _ = _
      abel
    rw [e']
    refine (norm_add_le _ _).trans ?_
    rw [← map_sub, NonUnitalStarAlgHom.norm_map ι hι]
    change _ ≤ ‖p.1 - scalarCoefficientSection (fn n) p.2‖ + ε
    linarith
  let z (n : ℕ) (t : T) : Susp 1 A × A := (σ.map t (en n), φ.map t (an n))
  have hzc (n : ℕ) : Continuous (z n) := (σ.continuous_time _).prodMk (φ.continuous_time _)
  let h (n : ℕ) (s t : T) : ℝ := ‖F n s (z n t)‖ - g n (z n t)
  have hbound : ∀ (n k : ℕ), ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, ∀ t : T, (t : ℝ) ≤ k →
      h n s t ≤ ε := by
    intro n k ε hε
    filter_upwards [eventually_norm_le_of_isCompact (F n) (hFeq n) (g n) (hgc n) (hFpt n)
      (z n '' {t : T | (t : ℝ) ≤ k}) ((isCompact_time_window k).image (hzc n)) ε hε]
      with s hs t ht
    exact sub_le_iff_le_add'.mpr (hs _ ⟨t, ht, rfl⟩)
  obtain ⟨r₀, hrb, hr₀⟩ := exists_reparametrization h hbound
  refine ⟨d, fun t => max (r₀ t) t, hd, hrb.max hasContinuousBound_val,
    fun r hr χ hχ Φ hΦ => ?_⟩
  have hrtop : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun t => Subtype.coe_le_coe.mp ((le_max_right _ _).trans (hr t)))
      tendsto_id
  have hb := hr₀ r fun t => (le_max_left _ _).trans (hr t)
  refine asymptoticEquivalent_of_dense χ Φ hdense ?_
  rintro _ ⟨p, rfl⟩
  let n := Nat.pair p.1 p.2
  have hen : en n = e p := by
    simp only [en, fn, an, n, Nat.unpair_pair, e]
  have h1 : Tendsto (fun t => χ.map t (e p) - ψ.map (r t) (σ.map t (e p))) atTop (𝓝 0) := by
    have h := hχ (.gen (2 * n + 1))
    change Tendsto (fun t => χ.map t (d (2 * n + 1)) - ψ.map (r t) (σ.map t (d (2 * n + 1))))
      atTop (𝓝 0) at h
    rwa [show d (2 * n + 1) = e p from hde p] at h
  have h2 : Tendsto (fun t => F n (r t) (z n t)) atTop (𝓝 0) := by
    have hgz : Tendsto (fun t => g n (z n t)) atTop (𝓝 0) := by
      have h := (tendsto_suspensionMorphism_section φ σ hσ (fn n) (an n)).norm
      rwa [norm_zero] at h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hb n (ε / 3) (by positivity),
      hgz.eventually_le_const (show (0 : ℝ) < ε / 3 by positivity)] with t ht1 ht2
    rw [dist_zero_right]
    have h3 := sub_le_iff_le_add.mp ht1
    exact lt_of_le_of_lt h3 (by linarith)
  have h3 : Tendsto (fun t => cfc (extendZero cubeCoordinate (fn n)) (ι (v.unit (r t))) *
      ((π (φ.map t (an n)) - cfc (extendZero cubeCoordinate (β (an n))) (π (u t)) * P) * Q))
      atTop (𝓝 0) := by
    have h := ((hφ (an n)).mul_const Q).norm.const_mul ‖fn n‖
    rw [zero_mul, norm_zero, mul_zero] at h
    exact squeeze_zero_norm (fun t => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hcfc _ _) (norm_nonneg _))) h
  have h4 := hΦ (fn n) (an n)
  have h5 : Tendsto (fun t => ι (ψ.map (r t) (σ.map t (e p)) - Φ.map t (e p))) atTop (𝓝 0) := by
    have h := (h2.add h3).sub h4
    rw [add_zero, sub_zero] at h
    refine h.congr fun t => ?_
    rw [← hen]
    change ι (ψ.map (r t) (σ.map t (en n))) -
      cfc (extendZero cubeCoordinate (fn n)) (ι (v.unit (r t))) * (π (φ.map t (an n)) * Q) +
      cfc (extendZero cubeCoordinate (fn n)) (ι (v.unit (r t))) *
        ((π (φ.map t (an n)) - cfc (extendZero cubeCoordinate (β (an n))) (π (u t)) * P) * Q) -
      (ι (Φ.map t (en n)) - cfc (extendZero cubeCoordinate (fn n)) (ι (v.unit (r t))) *
        (cfc (extendZero cubeCoordinate (β (an n))) (π (u t)) * (P * Q))) = _
    rw [map_sub, sub_mul, mul_sub, mul_assoc (cfc (extendZero cubeCoordinate (β (an n)))
      (π (u t))) P Q]
    abel
  have h6 : Tendsto (fun t => ψ.map (r t) (σ.map t (e p)) - Φ.map t (e p)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h := h5.norm
    rw [norm_zero] at h
    exact h.congr fun t => NonUnitalStarAlgHom.norm_map ι hι _
  have h7 := h1.add h6
  rw [add_zero] at h7
  exact h7.congr fun t => sub_add_sub_cancel _ _ _

end Bost.Asymptotic
