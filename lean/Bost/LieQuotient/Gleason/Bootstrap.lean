module

public import Bost.LieQuotient.Gleason.Escape
public import Bost.LieQuotient.Gleason.BootstrapGauge
public import Bost.LieQuotient.Gleason.BootstrapConv

@[expose] public section

open Set Filter Topology MeasureTheory Pointwise

namespace Bost.LieQuotient.Gleason

namespace Bootstrap

section Group

variable {G : Type*} [Group G]

theorem le_mul_escapeNorm {U : Set G} {g : G} {a A : ℝ} (hA : 0 ≤ A)
    (h : ∀ m : ℕ, (∀ k : ℕ, 1 ≤ k → k ≤ m → g ^ k ∈ U) → a ≤ A * ((m : ℝ) + 1)⁻¹) :
    a ≤ A * escapeNorm U g := by
  rcases hA.eq_or_lt with hA0 | hApos
  · subst hA0
    simpa using h 0 (fun k hk hk0 => by omega)
  · rw [← div_le_iff₀' hApos]
    apply le_csInf
    · exact ⟨_, 0, fun k hk hk0 => by omega, rfl⟩
    · rintro _ ⟨m, hm, rfl⟩
      rw [div_le_iff₀' hApos]
      exact h m hm

theorem escapeNorm_le_div {U : Set G} {g : G} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ n : ℕ, (n : ℝ) * a < b → g ^ n ∈ U) : escapeNorm U g ≤ a / b := by
  rcases ha.eq_or_lt with ha0 | hapos
  · subst ha0
    rw [zero_div]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    calc escapeNorm U g ≤ ((n : ℝ) + 1)⁻¹ := escapeNorm_le fun k _ _ => h k (by simpa using hb)
      _ ≤ 0 + δ := by rw [zero_add, inv_eq_one_div]; exact hn.le
  · have hpos : 0 < ⌈b / a⌉₊ := Nat.ceil_pos.2 (div_pos hb hapos)
    have hn : (((⌈b / a⌉₊ - 1 : ℕ) : ℝ) + 1) = (⌈b / a⌉₊ : ℝ) := by
      have : (⌈b / a⌉₊ - 1) + 1 = ⌈b / a⌉₊ := Nat.sub_add_cancel hpos
      exact_mod_cast this
    calc escapeNorm U g ≤ (((⌈b / a⌉₊ - 1 : ℕ) : ℝ) + 1)⁻¹ := by
          apply escapeNorm_le
          intro k _ hk
          apply h
          have : (k : ℝ) < b / a := Nat.lt_ceil.1 (by omega)
          rwa [lt_div_iff₀ hapos] at this
      _ = (⌈b / a⌉₊ : ℝ)⁻¹ := by rw [hn]
      _ ≤ (b / a)⁻¹ := inv_anti₀ (div_pos hb hapos) (Nat.le_ceil _)
      _ = a / b := inv_div b a

theorem list_sum_map_add_const {α : Type*} (e : α → ℝ) (ε : ℝ) (l : List α) :
    (l.map (fun g => e g + ε)).sum = (l.map e).sum + l.length * ε := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

theorem le_of_bootstrap {e : G → ℝ} (he0 : ∀ g, 0 ≤ e g) (he1 : ∀ g, e g ≤ 1) (he_one : e 1 = 0)
    {D : ℝ} (hD : 0 ≤ D)
    (hstep : ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, 0 ≤ M →
      (∀ l : List G, e l.prod ≤ M * (l.map (fun g => e g + ε)).sum) →
      ∀ l : List G, e l.prod ≤ (M / 2 + D) * (l.map (fun g => e g + ε)).sum)
    (l : List G) : e l.prod ≤ 2 * D * (l.map e).sum := by
  have hε : ∀ ε : ℝ, 0 < ε → e l.prod ≤ 2 * D * (l.map (fun g => e g + ε)).sum := by
    intro ε hε
    have hS : ∀ l : List G, 0 ≤ (l.map (fun g => e g + ε)).sum := fun l =>
      List.sum_nonneg (fun x hx => by
        obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
        linarith [he0 g])
    have hk : ∀ k : ℕ, ∀ l : List G,
        e l.prod ≤ (2 * D + ε⁻¹ / 2 ^ k) * (l.map (fun g => e g + ε)).sum := by
      intro k
      induction k with
      | zero =>
        intro l
        rcases l with _ | ⟨a, l⟩
        · simp [he_one]
        · have h1 : ε ≤ ((a :: l).map (fun g => e g + ε)).sum := by
            rw [List.map_cons, List.sum_cons]
            linarith [he0 a, hS l]
          calc e (a :: l).prod ≤ 1 := he1 _
            _ = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
            _ ≤ (2 * D + ε⁻¹ / 2 ^ 0) * ((a :: l).map (fun g => e g + ε)).sum := by
              apply mul_le_mul _ h1 hε.le (by positivity)
              rw [pow_zero, div_one]
              linarith
      | succ k ih =>
        intro l
        have := hstep ε hε (2 * D + ε⁻¹ / 2 ^ k) (by positivity) ih l
        convert this using 2
        rw [pow_succ]
        ring
    have ht : Tendsto (fun k : ℕ => (2 * D + ε⁻¹ / 2 ^ k) * (l.map (fun g => e g + ε)).sum)
        atTop (𝓝 ((2 * D + 0) * (l.map (fun g => e g + ε)).sum)) := by
      apply Tendsto.mul_const
      apply Tendsto.const_add
      exact Tendsto.div_atTop tendsto_const_nhds (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    rw [add_zero] at ht
    exact ge_of_tendsto' ht (fun k => hk k l)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hn0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hden : 0 < 2 * D * l.length + 1 := by positivity
  have h := hε (δ / (2 * D * l.length + 1)) (div_pos hδ hden)
  rw [list_sum_map_add_const] at h
  have h2 : 2 * D * (l.length * (δ / (2 * D * l.length + 1))) ≤ δ := by
    rw [show 2 * D * (l.length * (δ / (2 * D * l.length + 1)))
        = (2 * D * l.length) / (2 * D * l.length + 1) * δ by ring]
    have : (2 * D * l.length) / (2 * D * l.length + 1) ≤ 1 := by
      rw [div_le_one hden]
      linarith
    nlinarith
  nlinarith

end Group

section Top

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_nhds_list_prod_mem {U : Set G} (hU : U ∈ 𝓝 (1 : G)) (n : ℕ) :
    ∃ V ∈ 𝓝 (1 : G), ∀ l : List G, (∀ a ∈ l, a ∈ V) → l.length ≤ n → l.prod ∈ U := by
  induction n generalizing U with
  | zero =>
    refine ⟨univ, univ_mem, fun l _ hl => ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl), List.prod_nil]
    exact mem_of_mem_nhds hU
  | succ n ih =>
    obtain ⟨U', hU', hU'U⟩ := exists_nhds_one_split hU
    obtain ⟨V, hV, hVl⟩ := ih hU'
    refine ⟨V ∩ U', inter_mem hV hU', fun l hl hlen => ?_⟩
    cases l with
    | nil => simpa using mem_of_mem_nhds hU
    | cons a l =>
      rw [List.prod_cons]
      exact hU'U a (hl a (List.mem_cons_self ..)).2 l.prod
        (hVl l (fun b hb => (hl b (List.mem_cons_of_mem a hb)).1) (by simpa using hlen))

theorem exists_nhds_conj_mem {K : Set G} (hK : IsCompact K) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), ∀ k ∈ V, ∀ y ∈ K, y⁻¹ * k * y ∈ U := by
  have key := hK.eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun k y => y⁻¹ * k * y ∈ U) (fun y _ => by
      have hc : Continuous (fun z : G × G => z.2⁻¹ * z.1 * z.2) := by fun_prop
      have ht : Tendsto (fun z : G × G => z.2⁻¹ * z.1 * z.2) (𝓝 (1, y)) (𝓝 1) := by
        simpa using hc.tendsto (1, y)
      exact ht hU)
  exact ⟨_, key, fun k hk => hk⟩

end Top

end Bootstrap

open Bootstrap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G]

theorem exists_escapeNorm_list_prod_le (h : NoSmallSubgroups G) {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ U₀ : Set G, IsOpen U₀ ∧ (1 : G) ∈ U₀ ∧ U₀ ⊆ W ∧ U₀⁻¹ = U₀ ∧
      ∃ K : ℝ, ∀ l : List G, escapeNorm U₀ l.prod ≤ K * (l.map (escapeNorm U₀)).sum := by
  classical
  borelize G
  obtain ⟨μ, _⟩ : ∃ μ : Measure G, μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨W₀, hW₀, hcomp⟩ := exists_nhds_escapeNorm_comparable h
  obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hV, hV4⟩ := exists_nhds_one_split4 hW₀
  set V' := interior (V ∩ W ∩ C)
  have hV'o : IsOpen V' := isOpen_interior
  have hV'1 : (1 : G) ∈ V' := mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hV hW) hCn)
  set U₀ := V' ∩ V'⁻¹ with hU₀def
  have hU₀o : IsOpen U₀ := hV'o.inter hV'o.inv
  have hU₀1 : (1 : G) ∈ U₀ := ⟨hV'1, by simpa using hV'1⟩
  have hU₀s : U₀⁻¹ = U₀ := by rw [hU₀def, Set.inter_inv, inv_inv, Set.inter_comm]
  have hU₀sub : ∀ x ∈ U₀, x ∈ V ∧ x ∈ W ∧ x ∈ C := fun x hx => by
    have := interior_subset hx.1
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hU₀inv : ∀ x ∈ U₀, x⁻¹ ∈ U₀ := fun x hx => by
    rw [← hU₀s] at hx
    simpa using hx
  have hU₀n : U₀ ∈ 𝓝 (1 : G) := hU₀o.mem_nhds hU₀1
  refine ⟨U₀, hU₀o, hU₀1, fun x hx => (hU₀sub x hx).2.1, hU₀s, ?_⟩
  set e := escapeNorm U₀ with he_def
  set S₂ := U₀ * U₀
  set S₃ := U₀ * S₂
  set T := S₂ * S₂
  have hTW₀ : T ⊆ W₀ := by
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    have := hV4 (hU₀sub a ha).1 (hU₀sub b hb).1 (hU₀sub c hc).1 (hU₀sub d hd).1
    simpa [mul_assoc] using this
  have hU₀W₀ : U₀ ⊆ W₀ := fun a ha => by
    have := hV4 (hU₀sub a ha).1 (hU₀sub 1 hU₀1).1 (hU₀sub 1 hU₀1).1 (hU₀sub 1 hU₀1).1
    simpa using this
  obtain ⟨K₄, hK₄, hK₄e⟩ := hcomp T hTW₀ U₀ hU₀n
  have hS₂o : IsOpen S₂ := hU₀o.mul_left
  have hS₃o : IsOpen S₃ := hS₂o.mul_left
  have hU₀C : U₀ ⊆ C := fun x hx => (hU₀sub x hx).2.2
  have hS₂C : S₂ ⊆ C * C := Set.mul_subset_mul hU₀C hU₀C
  have hS₃C : S₃ ⊆ C * (C * C) := Set.mul_subset_mul hU₀C hS₂C
  have hCC : IsCompact (C * C) := hC.mul hC
  have hCCC : IsCompact (C * (C * C)) := hC.mul hCC
  have hμU₀ : μ U₀ < ⊤ := (measure_mono hU₀C).trans_lt hC.measure_lt_top
  have hμS₂ : μ S₂ < ⊤ := (measure_mono hS₂C).trans_lt hCC.measure_lt_top
  have hμS₃ : μ S₃ < ⊤ := (measure_mono hS₃C).trans_lt hCCC.measure_lt_top
  set c₀ := μ.real U₀
  have hc₀pos : 0 < c₀ :=
    ENNReal.toReal_pos (hU₀o.measure_pos μ ⟨1, hU₀1⟩).ne' hμU₀.ne
  set A := 2 * μ.real S₂ with hA
  set B := μ.real S₃
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := measureReal_nonneg
  set L : ℕ := ⌈2 * K₄ * B / c₀⌉₊ + 1 with hL
  have hLpos : (0 : ℝ) < L := by positivity
  have hLK : K₄ * B / c₀ * (L : ℝ)⁻¹ ≤ 1 / 2 := by
    have h1 : 2 * K₄ * B / c₀ ≤ L := by
      have := Nat.le_ceil (2 * K₄ * B / c₀)
      rw [hL]
      push_cast
      linarith
    rw [mul_inv_le_iff₀ hLpos]
    have : 2 * K₄ * B / c₀ = 2 * (K₄ * B / c₀) := by ring
    linarith
  obtain ⟨V₁, hV₁, hV₁l⟩ := exists_nhds_list_prod_mem hU₀n L
  set U₁ := V₁ ∩ V₁⁻¹
  have hU₁n : U₁ ∈ 𝓝 (1 : G) := inter_mem hV₁ (inv_mem_nhds_one G hV₁)
  have hU₁inv : ∀ k ∈ U₁, k⁻¹ ∈ U₁ := fun k hk => ⟨hk.2, by simpa using hk.1⟩
  obtain ⟨V₂, hV₂, hV₂c⟩ := exists_nhds_conj_mem hCCC hU₁n
  set U₂ := V₂ ∩ U₀
  have hU₂n : U₂ ∈ 𝓝 (1 : G) := inter_mem hV₂ hU₀n
  obtain ⟨K₂, hK₂, hK₂e⟩ := hcomp U₀ hU₀W₀ U₂ hU₂n
  set D := K₄ * (A * K₂) / c₀ with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 * D, le_of_bootstrap (escapeNorm_nonneg U₀) (escapeNorm_le_one U₀)
    (escapeNorm_one hU₀1) hD0 ?_⟩
  intro ε hε M hM hP l
  have he0 : ∀ g, 0 ≤ e g := escapeNorm_nonneg U₀
  set wψ : G → ℝ := fun g => M * (e g + ε) with hwψ
  have hwψ0 : ∀ g, 0 ≤ wψ g := fun g => mul_nonneg hM (add_nonneg (he0 g) hε.le)
  set wη : G → ℝ := fun g => if g ∈ U₁ then (L : ℝ)⁻¹ else 1 with hwη
  have hwη0 : ∀ g, 0 ≤ wη g := fun g => by
    simp only [hwη]
    split_ifs <;> positivity
  set ψ := listBump wψ U₀
  set η := listBump wη U₀
  have hψsupp : ∀ y, ψ y ≠ 0 → y ∈ S₂ := by
    intro y hy
    obtain ⟨l', hl', hsum⟩ := exists_of_listBump_ne_zero hU₀1 hy
    have h1 : e l'.prod < 1 := by
      calc e l'.prod ≤ M * (l'.map (fun g => e g + ε)).sum := hP l'
        _ = (l'.map wψ).sum := (List.sum_map_mul_left ..).symm
        _ < 1 := hsum
    have h2 : l'.prod ∈ U₀ := by
      by_contra hc
      have := le_escapeNorm (U := U₀) (g := l'.prod) (m := 1) le_rfl (by rwa [pow_one])
      rw [Nat.cast_one, inv_one] at this
      linarith
    exact ⟨l'.prod, h2, l'.prod⁻¹ * y, hl', mul_inv_cancel_left _ _⟩
  have hηsupp : ∀ z, η z ≠ 0 → z ∈ S₂ := by
    intro z hz
    obtain ⟨l', hl', hsum⟩ := exists_of_listBump_ne_zero hU₀1 hz
    have hnn : ∀ x ∈ l'.map wη, 0 ≤ x := fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact hwη0 b
    have hmem : ∀ a ∈ l', a ∈ U₁ := by
      intro a ha
      by_contra hna
      have := List.single_le_sum hnn _ (List.mem_map_of_mem ha)
      have hwa : wη a = 1 := by simp [hwη, hna]
      rw [hwa] at this
      linarith
    have hlen : l'.length ≤ L := by
      have h1 := List.length_nsmul_le_sum (l'.map wη) (L : ℝ)⁻¹ (fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        simp only [hwη, hmem b hb]
        rfl)
      rw [List.length_map, nsmul_eq_mul] at h1
      have h2 : (l'.length : ℝ) * (L : ℝ)⁻¹ < 1 := lt_of_le_of_lt h1 hsum
      rw [mul_inv_lt_iff₀ hLpos, one_mul] at h2
      exact_mod_cast h2.le
    have hp : l'.prod ∈ U₀ := hV₁l l' (fun a ha => (hmem a ha).1) hlen
    exact ⟨l'.prod, hp, l'.prod⁻¹ * z, hl', mul_inv_cancel_left _ _⟩
  have hψ0 : ∀ y, 0 ≤ ψ y := listBump_nonneg
  have hψ1 : ∀ y, ψ y ≤ 1 := listBump_le_one hwψ0
  have hψU : ∀ y ∈ U₀, ψ y = 1 := fun y hy => listBump_eq_one hwψ0 hy
  have hψlip : ∀ g y, |dlt g ψ y| ≤ M * (e g + ε) := fun g y =>
    abs_dlt_listBump_le hwψ0 hU₀1 le_rfl
      (by simp only [hwψ, he_def, escapeNorm_inv hU₀s]; rfl) y
  have hη0 : ∀ z, 0 ≤ η z := listBump_nonneg
  have hη1 : ∀ z, η z ≤ 1 := listBump_le_one hwη0
  have hηU : ∀ z ∈ U₀, η z = 1 := fun z hz => listBump_eq_one hwη0 hz
  have hηlip : ∀ k ∈ U₁, ∀ z, |dlt k η z| ≤ (L : ℝ)⁻¹ := fun k hk z =>
    abs_dlt_listBump_le hwη0 hU₀1 (by simp only [hwη, hk]; rfl)
      (by simp only [hwη, hU₁inv k hk]; rfl) z
  have hψb : IsBump ψ := isBump_listBump hwψ0 hU₀1 hU₀o hCC (fun y hy => hS₂C (hψsupp y hy))
  have hηb : IsBump η := isBump_listBump hwη0 hU₀1 hU₀o hCC (fun z hz => hS₂C (hηsupp z hz))
  have hηd : IsBdd η := hηb.isBdd
  set φ := conv μ ψ η
  have hφabs : ∀ x, |φ x| ≤ μ.real S₂ := fun x =>
    abs_conv_le μ hS₂o.measurableSet hμS₂
      (fun y => abs_le.2 ⟨by linarith [hψ0 y], hψ1 y⟩)
      (fun z => abs_le.2 ⟨by linarith [hη0 z], hη1 z⟩)
      (fun y hy => by
        by_contra h
        exact hy (hψsupp y h)) x
  have hA' : ∀ g x, |dlt g φ x| ≤ A := fun g x => by
    have h1 := hφabs x
    have h2 := hφabs (g⁻¹ * x)
    calc |dlt g φ x| = |φ x - φ (g⁻¹ * x)| := rfl
      _ ≤ |φ x| + |φ (g⁻¹ * x)| := abs_sub _ _
      _ ≤ A := by rw [hA]; linarith
  have h2nd : ∀ g ∈ U₀, ∀ k ∈ U₂, ∀ x,
      |dlt k (dlt g φ) x| ≤ M * (e g + ε) * (L : ℝ)⁻¹ * B := by
    intro g hg k hk x
    refine abs_dlt_dlt_conv_le μ hψb hηd g k hS₃o.measurableSet hμS₃ ?_
      (fun y _ => hψlip g y) ?_ x
    · intro y hy
      have h1 : ψ y = 0 := by
        by_contra h
        exact hy ⟨1, hU₀1, y, hψsupp y h, one_mul y⟩
      have h2 : ψ (g⁻¹ * y) = 0 := by
        by_contra h
        exact hy ⟨g, hg, g⁻¹ * y, hψsupp _ h, mul_inv_cancel_left g y⟩
      simp only [dlt, h1, h2, sub_zero]
    · intro y hy z
      exact hηlip _ (hV₂c k hk.1 y (hS₃C hy)) z
  set κ := A * K₂ + M * (L : ℝ)⁻¹ * B with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hlip : ∀ g x, |dlt g φ x| ≤ κ * (e g + ε) := by
    intro g x
    set δ := M * (e g + ε) * (L : ℝ)⁻¹ * B with hδ
    have hδ0 : 0 ≤ δ := by
      have := he0 g
      positivity
    have hmain : |dlt g φ x| - δ ≤ A * escapeNorm U₂ g := by
      apply le_mul_escapeNorm hA0
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [Nat.cast_zero, zero_add, inv_one, mul_one]
        linarith [hA' g x]
      · have hgU₂ : g ∈ U₂ := by simpa using hm 1 le_rfl hm0
        have hpow : ∀ i < m + 1, ∀ z, |dlt (g ^ i) (dlt g φ) z| ≤ δ := by
          intro i hi z
          have hi' : g ^ i ∈ U₂ := by
            rcases Nat.eq_zero_or_pos i with rfl | hi0
            · simpa using mem_of_mem_nhds hU₂n
            · exact hm i hi0 (by omega)
          exact h2nd g hgU₂.2 (g ^ i) hi' z
        have htel := abs_dlt_pow_sub_le φ g (m + 1) hpow x
        have hA2 := hA' (g ^ (m + 1)) x
        have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [← div_eq_mul_inv, le_div_iff₀ hn]
        obtain ⟨h5, h6⟩ := abs_le.1 htel
        obtain ⟨h7, h8⟩ := abs_le.1 hA2
        push_cast at h5 h6
        rcases abs_cases (dlt g φ x) with ⟨h9, _⟩ | ⟨h9, _⟩ <;> rw [h9] <;> nlinarith
    have hK := mul_le_mul_of_nonneg_left (hK₂e g) hA0
    have hexp : κ * (e g + ε) = A * (K₂ * e g) + δ + A * K₂ * ε := by
      rw [hκ, hδ]
      ring
    have hAKε : 0 ≤ A * K₂ * ε := by positivity
    linarith
  have hsum0 : 0 ≤ (l.map (fun g => e g + ε)).sum :=
    List.sum_nonneg (fun x hx => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
      linarith [he0 g])
  have hprod : ∀ z, |dlt l.prod φ z| ≤ κ * (l.map (fun g => e g + ε)).sum := by
    intro z
    rw [← List.sum_map_mul_left]
    exact abs_dlt_list_prod_le φ (fun g => κ * (e g + ε)) l (fun g _ x => hlip g x) z
  set c := κ * (l.map (fun g => e g + ε)).sum with hc
  have hc0 : 0 ≤ c := mul_nonneg hκ0 hsum0
  have hφ1 : c₀ ≤ φ 1 :=
    measureReal_le_conv_one μ hψb hηd hU₀o.measurableSet hψ0 hη0 hψU
      (fun y hy => hηU _ (hU₀inv y hy))
  have hT' : escapeNorm T l.prod ≤ c / c₀ := by
    apply escapeNorm_le_div hc0 hc₀pos
    intro n hn
    by_contra hnT
    have h0 : φ (l.prod ^ n) = 0 := conv_eq_zero_of_notMem μ hψsupp hηsupp hnT
    have h1 := abs_sub_pow_le φ l.prod hprod n
    rw [h0, zero_sub, abs_neg, abs_of_pos (by linarith)] at h1
    linarith
  have hcoef : K₄ * κ / c₀ ≤ M / 2 + D := by
    have : K₄ * κ / c₀ = D + M * (K₄ * B / c₀ * (L : ℝ)⁻¹) := by
      rw [hκ, hD]
      field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hLK hM
    linarith
  calc e l.prod ≤ K₄ * escapeNorm T l.prod := hK₄e _
    _ ≤ K₄ * (c / c₀) := mul_le_mul_of_nonneg_left hT' hK₄.le
    _ = K₄ * κ / c₀ * (l.map (fun g => e g + ε)).sum := by
      rw [hc]
      ring
    _ ≤ (M / 2 + D) * (l.map (fun g => e g + ε)).sum := mul_le_mul_of_nonneg_right hcoef hsum0

end Bost.LieQuotient.Gleason
