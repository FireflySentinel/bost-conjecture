module

public import Bost.LieQuotient.Cartan.Whitehead
public import Bost.LieQuotient.Cartan.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

open Matrix Filter Topology

namespace Bost.LieQuotient.Cartan

variable {n : ℕ}

noncomputable def jac (d e : Br n) (z : Vec n) : Br n :=
  d.bilinearComp (ContinuousLinearMap.id ℝ (Vec n)) (e.flip z) -
    (d.bilinearComp (ContinuousLinearMap.id ℝ (Vec n)) (e.flip z)).flip -
    (ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n) (d.flip z)).comp e

theorem jac_apply (d e : Br n) (z x y : Vec n) :
    jac d e z x y = d x (e y z) - d y (e x z) - d (e x y) z := by
  simp [jac]

theorem norm_jac_le (d e : Br n) (z : Vec n) : ‖jac d e z‖ ≤ 3 * ‖d‖ * ‖e‖ * ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_
  rw [jac_apply]
  have h1 : ‖d x (e y z)‖ ≤ ‖d‖ * ‖e‖ * ‖z‖ * ‖x‖ * ‖y‖ :=
    calc ‖d x (e y z)‖ ≤ ‖d‖ * ‖x‖ * ‖e y z‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ‖d‖ * ‖x‖ * (‖e‖ * ‖y‖ * ‖z‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm₂ _ _ _
      _ = _ := by ring
  have h2 : ‖d y (e x z)‖ ≤ ‖d‖ * ‖e‖ * ‖z‖ * ‖x‖ * ‖y‖ :=
    calc ‖d y (e x z)‖ ≤ ‖d‖ * ‖y‖ * ‖e x z‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ‖d‖ * ‖y‖ * (‖e‖ * ‖x‖ * ‖z‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm₂ _ _ _
      _ = _ := by ring
  have h3 : ‖d (e x y) z‖ ≤ ‖d‖ * ‖e‖ * ‖z‖ * ‖x‖ * ‖y‖ :=
    calc ‖d (e x y) z‖ ≤ ‖d‖ * ‖e x y‖ * ‖z‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ‖d‖ * (‖e‖ * ‖x‖ * ‖y‖) * ‖z‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm₂ _ _ _
      _ = _ := by ring
  have h4 := norm_sub_le (d x (e y z) - d y (e x z)) (d (e x y) z)
  have h5 := norm_sub_le (d x (e y z)) (d y (e x z))
  linarith

noncomputable def jB (d e : Br n) : Fin n → Br n := fun k => jac d e (Pi.single k 1)

theorem norm_jB_le (d e : Br n) : ‖jB d e‖ ≤ 3 * ‖d‖ * ‖e‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  have h := norm_jac_le d e (Pi.single k 1)
  rwa [Pi.norm_single, norm_one, mul_one] at h

theorem jB_self_eq_zero {d : Br n} (hd : IsLieBr d) : jB d d = 0 := by
  funext k
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  simp only [jB, jac_apply, hd.2 x y, Pi.zero_apply, _root_.zero_apply]
  abel

theorem jB_expand (c c' w : Br n) :
    jB (c' + w) (c' + w) - jB c' c' =
      jB c w + jB w c + (jB (c' - c) w + jB w (c' - c) + jB w w) := by
  funext k
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  simp only [jB, Pi.sub_apply, Pi.add_apply, _root_.sub_apply, _root_.add_apply, jac_apply,
    map_add, map_sub]
  abel

theorem add_flip_eq_zero {d : Br n} (hd : IsLieBr d) : d + d.flip = 0 := by
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  have h := hd.1 (x + y)
  simp only [map_add, _root_.add_apply, hd.1 x, hd.1 y, zero_add, add_zero] at h
  simp only [_root_.add_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply]
  linear_combination h

theorem self_eq_zero_of_add_flip {φ : Br n} (h : φ + φ.flip = 0) (x : Vec n) : φ x x = 0 := by
  have h1 := congrArg (fun f : Br n => f x x) h
  simp only [_root_.add_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply] at h1
  have h2 : (2 : ℝ) • φ x x = 0 := by rw [two_smul]; exact h1
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

noncomputable def linT (c : Br n) : Br n →ₗ[ℝ] Br n × (Fin n → Br n) where
  toFun w := (w + w.flip, jB c w + jB w c)
  map_add' w v := by
    refine Prod.ext ?_ ?_
    · refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
      simp only [Prod.fst_add, _root_.add_apply, ContinuousLinearMap.flip_apply]
      abel
    · funext k
      refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
      simp only [Prod.snd_add, Pi.add_apply, _root_.add_apply, jB, jac_apply, map_add]
      abel
  map_smul' r w := by
    refine Prod.ext ?_ ?_
    · refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
      simp only [Prod.smul_fst, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.flip_apply, RingHom.id_apply, smul_add]
    · funext k
      refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
      simp only [Prod.smul_snd, Pi.add_apply, Pi.smul_apply, _root_.add_apply,
        _root_.smul_apply, jB, jac_apply, map_smul, RingHom.id_apply, smul_add, smul_sub]

theorem cocycle_of_jB (c φ : Br n) (h : jB c φ + jB φ c = 0) (x y z : Vec n) :
    φ x (c y z) + c x (φ y z) - φ (c x y) z - c (φ x y) z - φ y (c x z) - c y (φ x z) = 0 := by
  let L : Vec n →ₗ[ℝ] Vec n :=
    { toFun := fun z => (jac c φ z + jac φ c z) x y
      map_add' := by
        intro u v
        simp only [_root_.add_apply, jac_apply, map_add]
        abel
      map_smul' := by
        intro r u
        simp only [_root_.add_apply, jac_apply, map_smul, RingHom.id_apply, smul_add,
          smul_sub] }
  have hL : L = 0 := by
    refine (Pi.basisFun ℝ (Fin n)).ext fun k => ?_
    rw [Pi.basisFun_apply, LinearMap.zero_apply]
    exact congrArg (fun t : Fin n → Br n => t k x y) h
  have := congrArg (fun f : Vec n →ₗ[ℝ] Vec n => f z) hL
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, _root_.add_apply,
    jac_apply] at this
  rw [← this]
  abel

theorem exists_of_linT_eq_zero (c : Br n) (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0)
    (φ : Br n) (h : linT c φ = 0) : ∃ X : Matrix (Fin n) (Fin n) ℝ, infAct X c = φ := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change φ + φ.flip = 0 at h1
  change jB c φ + jB φ c = 0 at h2
  exact exists_infAct_eq c hc hK φ (self_eq_zero_of_add_flip h1) (cocycle_of_jB c φ h2)

noncomputable def matCL : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem exists_slice (c : Br n) (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0) :
    ∃ k : ℕ, ∃ L : (Fin k → ℝ) →L[ℝ] Br n, ∃ M : ℝ, 0 ≤ M ∧
      (∀ φ : Br n, ∃ X : Matrix (Fin n) (Fin n) ℝ, ∃ v : Fin k → ℝ, infAct X c + L v = φ) ∧
      ∀ w, L w + (L w).flip = 0 → ‖L w‖ ≤ M * ‖jB c (L w) + jB (L w) c‖ := by
  obtain ⟨N, ⟨eB⟩⟩ : ∃ N : ℕ, Nonempty ((Fin N → ℝ) ≃L[ℝ] Br n) :=
    ⟨Module.finrank ℝ (Br n), ⟨ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := Fin (Module.finrank ℝ (Br n)) → ℝ) (F := Br n) (Module.finrank_fin_fun ℝ)⟩⟩
  let e : (Fin N → ℝ) →L[ℝ] Br n := (eB : (Fin N → ℝ) ≃L[ℝ] Br n)
  have he : ∀ φ : Br n, e (eB.symm φ) = φ := fun φ => eB.apply_symm_apply φ
  let T' : (Fin N → ℝ) →ₗ[ℝ] Br n × (Fin n → Br n) :=
    { toFun := fun v => linT c (e v)
      map_add' := fun u v => by
        show linT c (e (u + v)) = linT c (e u) + linT c (e v)
        rw [map_add, map_add]
      map_smul' := fun r v => by
        show linT c (e (r • v)) = r • linT c (e v)
        rw [map_smul, map_smul] }
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker T')
  have hinj : LinearMap.ker (T'.comp W.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact Subtype.ext ((Submodule.disjoint_def.mp hW.disjoint) w (LinearMap.mem_ker.mpr hw) w.2)
  obtain ⟨K, -, hKa⟩ := @LinearMap.exists_antilipschitzWith ℝ inferInstance W inferInstance
    inferInstance (Br n × (Fin n → Br n)) inferInstance inferInstance inferInstance inferInstance
    (T'.comp W.subtype) hinj
  obtain ⟨k, ι₀, hι₀W, hι₀surj⟩ : ∃ k : ℕ, ∃ ι₀ : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ),
      (∀ v, ι₀ v ∈ W) ∧ ∀ z ∈ W, ∃ v, ι₀ v = z := by
    let bW := Module.finBasis ℝ W
    exact ⟨_, W.subtype ∘ₗ bW.equivFun.symm.toLinearMap, fun v => (bW.equivFun.symm v).2,
      fun z hz => ⟨bW.equivFun ⟨z, hz⟩,
        congrArg Subtype.val (bW.equivFun.symm_apply_apply ⟨z, hz⟩)⟩⟩
  obtain ⟨C, hC0, hC⟩ := ContinuousLinearMap.bound (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (E := Fin N → ℝ) (F := Br n) e
  refine ⟨k, e.comp (LinearMap.toContinuousLinearMap ι₀), C * K, mul_nonneg hC0.le K.2,
    fun φ => ?_, fun w hw => ?_⟩
  · have hφ : eB.symm φ ∈ LinearMap.ker T' ⊔ W := by
      rw [hW.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hφ
    obtain ⟨X, hX⟩ := exists_of_linT_eq_zero c hc hK (e y) hy
    obtain ⟨v, hv⟩ := hι₀surj z hz
    refine ⟨X, v, ?_⟩
    show infAct X c + e (ι₀ v) = φ
    rw [hX, hv, ← map_add, hyz, he]
  · set v : Br n := e (ι₀ w)
    let w' : W := ⟨ι₀ w, hι₀W w⟩
    have h0 := hKa.le_mul_dist w' 0
    have hf0 : (T'.comp W.subtype) 0 = 0 := map_zero _
    have h' : (T'.comp W.subtype) w' = ((0 : Br n), jB c v + jB v c) := by
      refine Prod.ext ?_ rfl
      exact hw
    have e5 : dist ((T'.comp W.subtype) w') ((T'.comp W.subtype) 0) =
        ‖((0 : Br n), jB c v + jB v c)‖ := by
      rw [hf0, h']; exact dist_zero_right ((0 : Br n), jB c v + jB v c)
    have e6 : dist w' 0 = ‖w'‖ := dist_zero_right _
    have e7 : ‖((0 : Br n), jB c v + jB v c)‖ ≤ ‖jB c v + jB v c‖ :=
      norm_prod_le_iff.mpr ⟨(le_of_eq (norm_zero (E := Br n))).trans (norm_nonneg _), le_rfl⟩
    rw [e5, e6] at h0
    calc ‖v‖ ≤ C * ‖ι₀ w‖ := hC _
      _ = C * ‖w'‖ := rfl
      _ ≤ C * (K * ‖jB c v + jB v c‖) :=
          mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left e7 K.2)) hC0.le
      _ = C * K * ‖jB c v + jB v c‖ := by rw [mul_assoc]

theorem eventually_exists_add (c : Br n) {k : ℕ} (L : (Fin k → ℝ) →L[ℝ] Br n)
    (hsurj : ∀ φ : Br n, ∃ X : Matrix (Fin n) (Fin n) ℝ, ∃ v : Fin k → ℝ, infAct X c + L v = φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝 c, ∃ A : Matrix (Fin n) (Fin n) ℝ, ∃ w : Fin k → ℝ,
      dist (act (NormedSpace.exp A) (NormedSpace.exp (-A)) c) c < ε ∧
        d = act (NormedSpace.exp A) (NormedSpace.exp (-A)) c + L w := by
  let g : Matrix (Fin n) (Fin n) ℝ → Br n := fun X =>
    act (NormedSpace.exp X) (NormedSpace.exp (-X)) c
  have hgd : HasStrictFDerivAt (fun a : Fin n → Fin n → ℝ => g (Matrix.of a))
      ((infActL c).comp matCL) 0 := hasStrictFDerivAt_act_exp c
  let D := (Fin n → Fin n → ℝ) × (Fin k → ℝ)
  let F : D → Br n := fun p => g (Matrix.of p.1) + L p.2
  let p0 : D := (0, 0)
  have h1 : HasStrictFDerivAt (fun p : D => g (Matrix.of p.1))
      (((infActL c).comp matCL).comp
        (ContinuousLinearMap.fst ℝ (Fin n → Fin n → ℝ) (Fin k → ℝ))) p0 :=
    HasStrictFDerivAt.comp (𝕜 := ℝ) (E := D) (F := Fin n → Fin n → ℝ) (G := Br n) p0 hgd
      hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun p : D => L p.2)
      (L.comp (ContinuousLinearMap.snd ℝ (Fin n → Fin n → ℝ) (Fin k → ℝ))) p0 :=
    HasStrictFDerivAt.comp (𝕜 := ℝ) (E := D) (F := Fin k → ℝ) (G := Br n) p0
      (ContinuousLinearMap.hasStrictFDerivAt (𝕜 := ℝ) (E := Fin k → ℝ) (F := Br n) L)
      hasStrictFDerivAt_snd
  have hF := HasStrictFDerivAt.add (𝕜 := ℝ) (E := D) (F := Br n) h1 h2
  have hmap : Filter.map F (𝓝 p0) = 𝓝 (F p0) := by
    refine HasStrictFDerivAt.map_nhds_eq_of_surj (𝕜 := ℝ) (E := D) (F := Br n) hF ?_
    refine LinearMap.range_eq_top.mpr fun φ => ?_
    obtain ⟨X, v, hXv⟩ := hsurj φ
    exact ⟨(Matrix.of.symm X, v), hXv⟩
  have hg0 : g (Matrix.of 0) = c := by simp [g]
  have hF0 : F p0 = c := by
    have hL0 : L 0 = 0 := L.map_zero
    show g (Matrix.of 0) + L 0 = c
    rw [hL0]
    exact (add_zero (g (Matrix.of 0))).trans hg0
  let U : Set D := {p | g (Matrix.of p.1) ∈ Metric.ball c ε}
  have hU : U ∈ 𝓝 p0 :=
    (h1.continuousAt).preimage_mem_nhds
      (by
        show Metric.ball c ε ∈ 𝓝 (g (Matrix.of 0))
        rw [hg0]
        exact Metric.ball_mem_nhds c hε)
  have hV : F '' U ∈ 𝓝 c := by
    have := Filter.image_mem_map (m := F) hU
    rwa [hmap, hF0] at this
  filter_upwards [hV] with d ⟨⟨A, w⟩, hA, hdF⟩
  exact ⟨Matrix.of A, w, hA, hdF.symm⟩

theorem eq_zero_of_small {c c' v : Br n} (hc' : IsLieBr c') (hv : IsLieBr (c' + v)) {M ε : ℝ}
    (hM : 0 ≤ M) (hMε : M * (9 * ε) < 1)
    (hb : v + v.flip = 0 → ‖v‖ ≤ M * ‖jB c v + jB v c‖) (ha : ‖c' - c‖ < ε / 2)
    (hd : ‖c' + v - c‖ < ε / 2) : v = 0 := by
  have e1 : jB c v + jB v c = -(jB (c' - c) v + jB v (c' - c) + jB v v) := by
    have h := jB_expand c c' v
    rw [jB_self_eq_zero hv, jB_self_eq_zero hc'] at h
    exact @eq_neg_of_add_eq_zero_left (Fin n → Br n) _ _ _
      ((sub_zero (0 : Fin n → Br n)).symm.trans h).symm
  have e2 : v + v.flip = 0 := by
    have h1 := add_flip_eq_zero hv
    have h2 := add_flip_eq_zero hc'
    rw [ContinuousLinearMap.flip_add] at h1
    calc v + v.flip = (c' + v + (c'.flip + v.flip)) - (c' + c'.flip) := by abel
      _ = 0 := by rw [h1, h2]; exact sub_zero (0 : Br n)
  have hv' : ‖v‖ < ε := by
    have h2 : v = (c' + v - c) - (c' - c) := by abel
    rw [h2]
    calc ‖(c' + v - c) - (c' - c)‖ ≤ ‖c' + v - c‖ + ‖c' - c‖ :=
          norm_sub_le (c' + v - c) (c' - c)
      _ < ε := by linarith
  have e4 : ‖jB c v + jB v c‖ ≤ 3 * ‖c' - c‖ * ‖v‖ + 3 * ‖v‖ * ‖c' - c‖ + 3 * ‖v‖ * ‖v‖ := by
    calc ‖jB c v + jB v c‖ = ‖-(jB (c' - c) v + jB v (c' - c) + jB v v)‖ := by rw [e1]
      _ = ‖jB (c' - c) v + jB v (c' - c) + jB v v‖ :=
          norm_neg (jB (c' - c) v + jB v (c' - c) + jB v v)
      _ ≤ ‖jB (c' - c) v‖ + ‖jB v (c' - c)‖ + ‖jB v v‖ :=
          norm_add₃_le (a := jB (c' - c) v) (b := jB v (c' - c)) (c := jB v v)
      _ ≤ _ := by
          gcongr
          · exact norm_jB_le _ _
          · exact norm_jB_le _ _
          · exact norm_jB_le _ _
  have hlt : M * (6 * ‖c' - c‖ + 3 * ‖v‖) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (c' - c)]) hM) hMε
  have hb' : ‖v‖ ≤ M * (6 * ‖c' - c‖ + 3 * ‖v‖) * ‖v‖ :=
    calc ‖v‖ ≤ M * ‖jB c v + jB v c‖ := hb e2
      _ ≤ M * (3 * ‖c' - c‖ * ‖v‖ + 3 * ‖v‖ * ‖c' - c‖ + 3 * ‖v‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left e4 hM
      _ = _ := by ring
  have : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact (@norm_le_zero_iff (Br n) _ v).mp this

theorem rigid (c : Br n) (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0) :
    ∀ᶠ d in 𝓝 c, IsLieBr d → ∃ g : GL (Fin n) ℝ, rho g c = d := by
  obtain ⟨k, L, M, hM, hsurj, hb⟩ := exists_slice c hc hK
  set ε : ℝ := 1 / (9 * M + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hMε : M * (9 * ε) < 1 := by
    rw [hεdef]
    have : (0 : ℝ) < 9 * M + 1 := by positivity
    rw [show M * (9 * (1 / (9 * M + 1))) = 9 * M / (9 * M + 1) by ring, div_lt_one this]
    linarith
  filter_upwards [eventually_exists_add c L hsurj (half_pos hε),
    Metric.ball_mem_nhds c (half_pos hε)] with d ⟨A, w, hA, hdA⟩ hdc hLie
  have hc' : IsLieBr (act (NormedSpace.exp A) (NormedSpace.exp (-A)) c) := hc.rho (expGL A)
  have hw0 : L w = 0 := by
    rw [hdA] at hLie hdc
    exact eq_zero_of_small hc' hLie hM hMε (hb w)
      (lt_of_eq_of_lt (dist_eq_norm _ c).symm hA) (lt_of_eq_of_lt (dist_eq_norm _ c).symm hdc)
  refine ⟨expGL A, ?_⟩
  rw [hdA, hw0]
  exact (add_zero (act (NormedSpace.exp A) (NormedSpace.exp (-A)) c)).symm

end Bost.LieQuotient.Cartan
