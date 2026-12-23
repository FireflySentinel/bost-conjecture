module

public import Bost.LieQuotient.Defs
public import Bost.LieQuotient.Gleason.Chart
public import Bost.LieQuotient.Gleason.ExpMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

universe u

namespace Chart

variable {G : Type u} [Group G] [TopologicalSpace G] {d : ℕ} (Φ : Chart G d)

theorem apply_zero (v : EuclideanSpace ℝ (Fin d)) : Φ.Φ v 0 = 1 := by
  have h := Φ.map_add v 0 0
  rw [add_zero] at h
  exact left_eq_mul.mp h

theorem zero_vec_apply (t : ℝ) : Φ.Φ 0 t = 1 := by
  have h := Φ.map_smul 0 0 t
  rw [zero_smul, zero_mul] at h
  rw [h, apply_zero]

theorem apply_neg (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Φ.Φ v (-t) = (Φ.Φ v t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← Φ.map_add, add_neg_cancel, apply_zero]

theorem apply_nat_mul (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) (t : ℝ) :
    Φ.Φ v (n * t) = Φ.Φ v t ^ n := by
  induction n with
  | zero => simp [apply_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, Φ.map_add, ih, pow_succ]

theorem exists_nat_div_mem {S : Set ℝ} (hS : S ∈ 𝓝 (0 : ℝ)) (t : ℝ) :
    ∃ n : ℕ, t = n * (t / n) ∧ t / n ∈ S := by
  have h1 : Tendsto (fun n : ℕ => t / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
  obtain ⟨n, hn, hn1⟩ := ((h1.eventually hS).and (eventually_ge_atTop 1)).exists
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨n, by field_simp, hn⟩

theorem ext_of_apply {v w : EuclideanSpace ℝ (Fin d)} (h : ∀ t, Φ.Φ v t = Φ.Φ w t) : v = w :=
  Φ.isEmbedding.injective (ContinuousMap.ext h)

theorem eq_of_eventually {v w : EuclideanSpace ℝ (Fin d)}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), Φ.Φ v t = Φ.Φ w t) : v = w := by
  refine Φ.ext_of_apply fun t => ?_
  obtain ⟨n, ht, hn⟩ := exists_nat_div_mem h t
  rw [ht, apply_nat_mul, apply_nat_mul, hn]

theorem mem_of_eventually {v : EuclideanSpace ℝ (Fin d)} {U : Subgroup G}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), Φ.Φ v t ∈ U) (t : ℝ) : Φ.Φ v t ∈ U := by
  obtain ⟨n, ht, hn⟩ := exists_nat_div_mem h t
  rw [ht, apply_nat_mul]
  exact U.pow_mem hn n

variable [IsTopologicalGroup G]

theorem exists_conj (g : G) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ w, ∀ t, Φ.Φ w t = g * Φ.Φ v t * g⁻¹ := by
  obtain ⟨w, hw, -⟩ := Φ.existsUnique ⟨fun t => g * Φ.Φ v t * g⁻¹, by fun_prop⟩ fun s t => by
    simp only [ContinuousMap.coe_mk, Φ.map_add]
    group
  exact ⟨w, fun t => by rw [hw]; rfl⟩

noncomputable def adFun (g : G) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Φ.exists_conj g v).choose

theorem adFun_spec (g : G) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Φ.Φ (Φ.adFun g v) t = g * Φ.Φ v t * g⁻¹ :=
  (Φ.exists_conj g v).choose_spec t

theorem adFun_smul (g : G) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Φ.adFun g (c • v) = c • Φ.adFun g v :=
  Φ.ext_of_apply fun t => by simp only [adFun_spec, Φ.map_smul]

theorem adFun_one (v : EuclideanSpace ℝ (Fin d)) : Φ.adFun 1 v = v :=
  Φ.ext_of_apply fun t => by simp [adFun_spec]

theorem adFun_mul (g h : G) (v : EuclideanSpace ℝ (Fin d)) :
    Φ.adFun (g * h) v = Φ.adFun g (Φ.adFun h v) :=
  Φ.ext_of_apply fun t => by simp only [adFun_spec]; group

theorem adFun_self (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) : Φ.adFun (Φ.Φ v s) v = v :=
  Φ.ext_of_apply fun t => by
    rw [adFun_spec, ← Φ.map_add, add_comm, Φ.map_add, mul_inv_cancel_right]

theorem continuous_adFun (v : EuclideanSpace ℝ (Fin d)) : Continuous fun g : G => Φ.adFun g v := by
  rw [Φ.isEmbedding.continuous_iff]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have : (Function.uncurry fun g t => (Φ.Φ ∘ fun g => Φ.adFun g v) g t) =
      fun p : G × ℝ => p.1 * Φ.Φ v p.2 * p.1⁻¹ := by
    funext p
    simp [Function.uncurry, adFun_spec]
  rw [this]
  fun_prop

variable [T2Space G]

theorem adFun_add (g : G) (v w : EuclideanSpace ℝ (Fin d)) :
    Φ.adFun g (v + w) = Φ.adFun g v + Φ.adFun g w := by
  apply Φ.eq_of_eventually
  filter_upwards [Φ.tendsto_add v w, Φ.tendsto_add (Φ.adFun g v) (Φ.adFun g w)] with t h1 h2
  rw [adFun_spec]
  refine tendsto_nhds_unique ?_ h2
  have hc : Continuous (fun x : G => g * x * g⁻¹) := by fun_prop
  convert (hc.tendsto _).comp h1 using 1
  funext n
  simp only [Function.comp_apply, adFun_spec, conj_mul, conj_pow]

noncomputable def adLin (g : G) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := Φ.adFun g
  map_add' := Φ.adFun_add g
  map_smul' := Φ.adFun_smul g

noncomputable def Ad : G →* (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) where
  toFun g := LinearMap.toContinuousLinearMap (Φ.adLin g)
  map_one' := ContinuousLinearMap.ext fun v => Φ.adFun_one v
  map_mul' g h := ContinuousLinearMap.ext fun v => Φ.adFun_mul g h v

theorem Ad_apply (g : G) (v : EuclideanSpace ℝ (Fin d)) : Φ.Ad g v = Φ.adFun g v :=
  rfl

theorem continuous_Ad : Continuous Φ.Ad :=
  continuous_clm_apply.mpr Φ.continuous_adFun

theorem exists_adOp (v : EuclideanSpace ℝ (Fin d)) :
    ∃ a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ t : ℝ, Φ.Ad (Φ.Φ v t) = NormedSpace.exp (t • a) :=
  exists_eq_exp_smul (fun t => Φ.Ad (Φ.Φ v t)) (Φ.continuous_Ad.comp (Φ.Φ v).continuous)
    (by simp [apply_zero]) fun s t => by simp only [Φ.map_add, map_mul]

noncomputable def adOp (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Φ.exists_adOp v).choose

theorem Ad_eq_exp (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Φ.Ad (Φ.Φ v t) = NormedSpace.exp (t • Φ.adOp v) :=
  (Φ.exists_adOp v).choose_spec t

theorem adOp_add (v w : EuclideanSpace ℝ (Fin d)) : Φ.adOp (v + w) = Φ.adOp v + Φ.adOp w := by
  apply eq_of_exp_smul_eventuallyEq
  filter_upwards [Φ.tendsto_add v w] with t h
  rw [← Ad_eq_exp]
  refine tendsto_nhds_unique ((Φ.continuous_Ad.tendsto _).comp h) ?_
  convert tendsto_exp_mul_exp_pow (t • Φ.adOp v) (t • Φ.adOp w) using 1
  · funext n
    simp only [Function.comp_apply, map_pow, map_mul, Ad_eq_exp, smul_smul, div_eq_inv_mul]
  · rw [smul_add]

theorem adOp_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) : Φ.adOp (c • v) = c • Φ.adOp v := by
  apply eq_of_exp_smul_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  rw [← Ad_eq_exp, Φ.map_smul, Ad_eq_exp, smul_smul, mul_comm]

theorem exp_zero_smul (a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    NormedSpace.exp ((0 : ℝ) • a) = 1 := by
  rw [show (0 : ℝ) • a = 0 from zero_smul ℝ a, NormedSpace.exp_zero]

theorem hasDerivAt_exp_apply_comp (a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {u' : EuclideanSpace ℝ (Fin d)} (hu : HasDerivAt u u' 0) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • a) (u s)) (a (u 0) + u') 0 := by
  have h : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • a) (u s))
      ((NormedSpace.exp ((0 : ℝ) • a) * a) (u 0) + NormedSpace.exp ((0 : ℝ) • a) u') 0 :=
    (hasDerivAt_exp_smul_const a (0 : ℝ)).clm_apply hu
  rwa [exp_zero_smul, mul_apply_eq_comp, one_apply_eq_self, one_apply_eq_self] at h

theorem hasDerivAt_exp_apply (a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • a) v) (a v) 0 := by
  have h := hasDerivAt_exp_apply_comp a (hasDerivAt_const (0 : ℝ) v)
  rwa [add_zero] at h

theorem eq_mul_of_exp_eq {a b P Q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : ∀ t : ℝ, NormedSpace.exp (t • b) = P * NormedSpace.exp (t • a) * Q) : b = P * a * Q := by
  refine ContinuousLinearMap.ext fun w => ?_
  have h1 := hasDerivAt_exp_apply b w
  have h2 : HasDerivAt (fun t : ℝ => P (NormedSpace.exp (t • a) (Q w))) (P (a (Q w))) 0 :=
    P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_apply a (Q w))
  have e : (fun t : ℝ => NormedSpace.exp (t • b) w) =
      fun t => P (NormedSpace.exp (t • a) (Q w)) := by
    funext t
    rw [h, mul_apply_eq_comp, mul_apply_eq_comp]
  rw [e] at h1
  rw [h1.unique h2, mul_apply_eq_comp, mul_apply_eq_comp]

theorem adOp_apply_self (v : EuclideanSpace ℝ (Fin d)) : Φ.adOp v v = 0 := by
  have h := hasDerivAt_exp_apply (Φ.adOp v) v
  have h2 : (fun s : ℝ => NormedSpace.exp (s • Φ.adOp v) v) = fun _ => v := by
    funext s
    rw [← Ad_eq_exp, Ad_apply, adFun_self]
  rw [h2] at h
  exact h.unique (hasDerivAt_const 0 v)

theorem adOp_adFun (g : G) (v : EuclideanSpace ℝ (Fin d)) :
    Φ.adOp (Φ.adFun g v) = Φ.Ad g * Φ.adOp v * Φ.Ad g⁻¹ :=
  eq_mul_of_exp_eq fun t => by
    rw [← Ad_eq_exp, ← Ad_eq_exp, adFun_spec, map_mul, map_mul]

theorem adFun_adOp (g : G) (v w : EuclideanSpace ℝ (Fin d)) :
    Φ.adFun g (Φ.adOp v w) = Φ.adOp (Φ.adFun g v) (Φ.adFun g w) := by
  rw [adOp_adFun, mul_apply_eq_comp, mul_apply_eq_comp, Ad_apply, Ad_apply, ← adFun_mul,
    inv_mul_cancel, adFun_one]

noncomputable def adOpFlip (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Φ.adOp v w
      map_add' := fun v v' => by rw [adOp_add, add_apply]
      map_smul' := fun c v => by rw [adOp_smul, smul_apply, RingHom.id_apply] }

theorem adOpFlip_apply (w v : EuclideanSpace ℝ (Fin d)) : Φ.adOpFlip w v = Φ.adOp v w :=
  rfl

theorem adOp_jacobi (X Y Z : EuclideanSpace ℝ (Fin d)) :
    Φ.adOp X (Φ.adOp Y Z) = Φ.adOp (Φ.adOp X Y) Z + Φ.adOp Y (Φ.adOp X Z) := by
  have key : (fun s : ℝ => Φ.adOpFlip Z (NormedSpace.exp (s • Φ.adOp X) Y)) =
      fun s => NormedSpace.exp (s • Φ.adOp X) (Φ.adOp Y (NormedSpace.exp (s • -Φ.adOp X) Z)) := by
    funext s
    have e : NormedSpace.exp (s • -Φ.adOp X) = Φ.Ad (Φ.Φ X s)⁻¹ := by
      rw [smul_neg, ← neg_smul, ← Ad_eq_exp, apply_neg]
    rw [e, ← Ad_eq_exp, Φ.Ad_apply _ Y, adOpFlip_apply, adOp_adFun, mul_apply_eq_comp,
      mul_apply_eq_comp]
  have h1 : HasDerivAt (fun s : ℝ => Φ.adOpFlip Z (NormedSpace.exp (s • Φ.adOp X) Y))
      (Φ.adOpFlip Z (Φ.adOp X Y)) 0 :=
    (Φ.adOpFlip Z).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_apply (Φ.adOp X) Y)
  have hw : HasDerivAt (fun s : ℝ => Φ.adOp Y (NormedSpace.exp (s • -Φ.adOp X) Z))
      (Φ.adOp Y ((-Φ.adOp X) Z)) 0 :=
    (Φ.adOp Y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_apply (-Φ.adOp X) Z)
  have h2 := hasDerivAt_exp_apply_comp (Φ.adOp X) hw
  rw [key] at h1
  have h := h2.unique h1
  rw [exp_zero_smul, one_apply_eq_self, neg_apply, map_neg, adOpFlip_apply] at h
  rw [← h]
  abel

@[instance_reducible] noncomputable def lieRing : LieRing (EuclideanSpace ℝ (Fin d)) :=
  { (inferInstance : AddCommGroup (EuclideanSpace ℝ (Fin d))) with
    bracket := fun X Y => Φ.adOp X Y
    add_lie := fun X Y Z => by
      change Φ.adOp (X + Y) Z = Φ.adOp X Z + Φ.adOp Y Z
      rw [adOp_add, add_apply]
    lie_add := fun X Y Z => _root_.map_add (Φ.adOp X) Y Z
    lie_self := Φ.adOp_apply_self
    leibniz_lie := Φ.adOp_jacobi }

@[instance_reducible] noncomputable def lieAlgebra :
    letI : LieRing (EuclideanSpace ℝ (Fin d)) := Φ.lieRing
    LieAlgebra ℝ (EuclideanSpace ℝ (Fin d)) :=
  letI : LieRing (EuclideanSpace ℝ (Fin d)) := Φ.lieRing
  { (inferInstance : Module ℝ (EuclideanSpace ℝ (Fin d))) with
    lie_smul := fun c X Y => _root_.map_smul (Φ.adOp X) c Y }

noncomputable def subOf (U : Subgroup G) (hU : IsClosed (U : Set G)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {X | ∀ t, Φ.Φ X t ∈ U}
  add_mem' := by
    intro X Y hX hY
    refine Φ.mem_of_eventually ?_
    filter_upwards [Φ.tendsto_add X Y] with t h
    exact hU.mem_of_tendsto h (Eventually.of_forall fun n => U.pow_mem (U.mul_mem (hX _) (hY _)) n)
  zero_mem' := fun t => by rw [zero_vec_apply]; exact U.one_mem
  smul_mem' := fun c X hX t => by rw [Φ.map_smul]; exact hX _

theorem adOp_mem (U : Subgroup G) (hU : IsClosed (U : Set G)) {X Y : EuclideanSpace ℝ (Fin d)}
    (hX : X ∈ Φ.subOf U hU) (hY : Y ∈ Φ.subOf U hU) : Φ.adOp X Y ∈ Φ.subOf U hU := by
  have hc : IsClosed ((Φ.subOf U hU : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Φ.subOf U hU).closed_of_finiteDimensional
  have hmem : ∀ s : ℝ, NormedSpace.exp (s • Φ.adOp X) Y ∈ Φ.subOf U hU := by
    intro s t
    rw [← Ad_eq_exp, Ad_apply, adFun_spec]
    exact U.mul_mem (U.mul_mem (hX s) (hY t)) (U.inv_mem (hX s))
  refine hc.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_exp_apply (Φ.adOp X) Y))
    (Eventually.of_forall fun s => ?_)
  rw [slope_def_module]
  exact (Φ.subOf U hU).smul_mem _ ((Φ.subOf U hU).sub_mem (hmem s) (hmem 0))

noncomputable def lieSub (U : Subgroup G) (hU : IsClosed (U : Set G)) :
    letI : LieRing (EuclideanSpace ℝ (Fin d)) := Φ.lieRing
    letI : LieAlgebra ℝ (EuclideanSpace ℝ (Fin d)) := Φ.lieAlgebra
    LieSubalgebra ℝ (EuclideanSpace ℝ (Fin d)) :=
  letI : LieRing (EuclideanSpace ℝ (Fin d)) := Φ.lieRing
  letI : LieAlgebra ℝ (EuclideanSpace ℝ (Fin d)) := Φ.lieAlgebra
  { carrier := {X | ∀ t, Φ.Φ X t ∈ U}
    add_mem' := (Φ.subOf U hU).add_mem'
    zero_mem' := (Φ.subOf U hU).zero_mem'
    smul_mem' := (Φ.subOf U hU).smul_mem'
    lie_mem' := fun hX hY => Φ.adOp_mem U hU hX hY }

theorem adOp_pow_apply (X Y : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    letI : LieRing (EuclideanSpace ℝ (Fin d)) := Φ.lieRing
    letI : LieAlgebra ℝ (EuclideanSpace ℝ (Fin d)) := Φ.lieAlgebra
    ((LieAlgebra.ad ℝ (EuclideanSpace ℝ (Fin d)) X) ^ n) Y = (Φ.adOp X ^ n) Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, ih, mul_apply_eq_comp]
    exact @LieAlgebra.ad_apply ℝ (EuclideanSpace ℝ (Fin d)) _ Φ.lieRing Φ.lieAlgebra _ _

theorem hasSum_adFun (X Y : EuclideanSpace ℝ (Fin d)) :
    letI : LieRing (EuclideanSpace ℝ (Fin d)) := Φ.lieRing
    letI : LieAlgebra ℝ (EuclideanSpace ℝ (Fin d)) := Φ.lieAlgebra
    HasSum (fun n : ℕ =>
      ((n.factorial : ℝ)⁻¹) • (((LieAlgebra.ad ℝ (EuclideanSpace ℝ (Fin d)) X) ^ n) Y))
      (Φ.adFun (Φ.Φ X 1) Y) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Φ.adOp X)).mapL
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) Y)
  simp only [ContinuousLinearMap.apply_apply, smul_apply] at h
  rw [← Ad_apply, Ad_eq_exp, one_smul]
  simp only [Φ.adOp_pow_apply]
  exact h

end Chart

theorem Chart.nonempty_lieData {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {d : ℕ} (Φ : Chart G d) : Nonempty (LieData G) :=
  ⟨{
    𝔩 := EuclideanSpace ℝ (Fin d)
    instLieRing := Φ.lieRing
    instLieAlgebra := Φ.lieAlgebra
    instFiniteDimensional := (inferInstance : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))
    instIsTopologicalAddGroup :=
      (inferInstance : IsTopologicalAddGroup (EuclideanSpace ℝ (Fin d)))
    instContinuousSMul := (inferInstance : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)))
    exp := fun v => Φ.Φ v 1
    continuous_exp := (continuous_eval_const (1 : ℝ)).comp Φ.isEmbedding.continuous
    exp_add_smul := fun X s t => by
      change Φ.Φ ((s + t) • X) 1 = Φ.Φ (s • X) 1 * Φ.Φ (t • X) 1
      simp only [Φ.map_smul, mul_one, Φ.map_add]
    exp_mem_nhds := fun V hV => by
      have h := Φ.mem_nhds ⊤ (by simp) V hV
      simpa using h
    Ad := { toFun := fun g => LinearEquiv.ofLinearMap (Φ.adLin g) (Φ.adLin g⁻¹)
              (LinearMap.ext fun v => by
                change Φ.adFun g (Φ.adFun g⁻¹ v) = v
                rw [← Chart.adFun_mul, mul_inv_cancel, Chart.adFun_one])
              (LinearMap.ext fun v => by
                change Φ.adFun g⁻¹ (Φ.adFun g v) = v
                rw [← Chart.adFun_mul, inv_mul_cancel, Chart.adFun_one])
            map_one' := LinearEquiv.ext fun v => Φ.adFun_one v
            map_mul' := fun g h => LinearEquiv.ext fun v => Φ.adFun_mul g h v }
    Ad_lie := fun g X Y => Φ.adFun_adOp g X Y
    continuous_Ad := Φ.continuous_adFun
    exp_Ad := fun g X => Φ.adFun_spec g X 1
    hasSum_Ad_exp := Φ.hasSum_adFun
    closedSubgroup := fun U hU => ⟨Φ.lieSub U hU, by
      ext X
      change (∀ t, Φ.Φ X t ∈ U) ↔ ∀ t : ℝ, Φ.Φ (t • X) 1 ∈ U
      simp only [Φ.map_smul, mul_one], fun V hV => Φ.mem_nhds U hU V hV⟩ }⟩

end Bost.LieQuotient.Gleason
