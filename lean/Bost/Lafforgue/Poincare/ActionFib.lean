module

public import Bost.Lafforgue.Poincare.Fiber

@[expose] public section

open scoped InnerProductSpace

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem pt_sum_cons {ι M : Type*} [Fintype ι] [AddCommMonoid M] {k : ℕ}
    (F : (Fin (k + 1) → ι) → M) :
    ∑ s, F s = ∑ i, ∑ t : Fin k → ι, F (Fin.cons i t : Fin (k + 1) → ι) := by
  rw [← Fintype.sum_prod_type' (f := fun i (t : Fin k → ι) => F (Fin.cons i t : Fin (k + 1) → ι))]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => ι)
    (fun p => F (Fin.cons p.1 p.2 : Fin (k + 1) → ι)) F fun p => rfl).symm

omit [FiniteDimensional ℝ V] in
theorem pt_sum_onb_lin {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis ι' ℝ V) (φ ψ : V →ₗ[ℝ] ℂ) :
    ∑ i, φ (b i) * ψ (b i) = ∑ j, φ (c j) * ψ (c j) := by
  have hexp : ∀ (χ : V →ₗ[ℝ] ℂ) (v : V), χ v = ∑ j, ((⟪c j, v⟫_ℝ : ℝ) : ℂ) * χ (c j) := by
    intro χ v
    conv_lhs => rw [← c.sum_repr' v]
    simp only [map_sum, map_smul, Complex.real_smul]
  have hδ : ∀ j l, ∑ i, ((⟪c j, b i⟫_ℝ : ℝ) : ℂ) * ((⟪c l, b i⟫_ℝ : ℝ) : ℂ) =
      if j = l then 1 else 0 := by
    intro j l
    have h := b.sum_inner_mul_inner (c j) (c l)
    rw [orthonormal_iff_ite.1 c.orthonormal j l] at h
    have h' : ∑ i, ⟪c j, b i⟫_ℝ * ⟪c l, b i⟫_ℝ = if j = l then 1 else 0 := by
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (c l) (b i)]
    have h'' := congrArg (fun r : ℝ => (r : ℂ)) h'
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h''
    rw [h'']
    split_ifs <;> simp
  calc ∑ i, φ (b i) * ψ (b i)
      = ∑ i, ∑ j, ∑ l, (((⟪c j, b i⟫_ℝ : ℝ) : ℂ) * ((⟪c l, b i⟫_ℝ : ℝ) : ℂ)) *
          (φ (c j) * ψ (c l)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hexp φ (b i), hexp ψ (b i), Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ j, ∑ l, (∑ i, ((⟪c j, b i⟫_ℝ : ℝ) : ℂ) * ((⟪c l, b i⟫_ℝ : ℝ) : ℂ)) *
          (φ (c j) * ψ (c l)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ j, φ (c j) * ψ (c j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hδ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

noncomputable def pt_evalLin {k : ℕ} (f : MultilinearMap ℝ (fun _ : Fin (k + 1) => V) ℂ)
    (m : Fin k → V) : V →ₗ[ℝ] ℂ where
  toFun v := f (Fin.cons v m : Fin (k + 1) → V)
  map_add' x y := f.cons_add m x y
  map_smul' r x := f.cons_smul m r x

omit [FiniteDimensional ℝ V] in
theorem pt_sum_onb {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis ι' ℝ V) :
    ∀ (k : ℕ) (f g : MultilinearMap ℝ (fun _ : Fin k => V) ℂ),
      ∑ s : Fin k → ι, f (⇑b ∘ s) * g (⇑b ∘ s) = ∑ s : Fin k → ι', f (⇑c ∘ s) * g (⇑c ∘ s)
  | 0, f, g => by
    rw [Fintype.sum_unique, Fintype.sum_unique]
    have h : (⇑b ∘ (default : Fin 0 → ι)) = ⇑c ∘ (default : Fin 0 → ι') := Subsingleton.elim _ _
    rw [h]
  | k + 1, f, g => by
    rw [pt_sum_cons, pt_sum_cons]
    simp only [Fin.comp_cons]
    calc ∑ i, ∑ t : Fin k → ι, f (Fin.cons (b i) (⇑b ∘ t)) * g (Fin.cons (b i) (⇑b ∘ t))
        = ∑ i, ∑ t : Fin k → ι', f (Fin.cons (b i) (⇑c ∘ t)) * g (Fin.cons (b i) (⇑c ∘ t)) :=
          Finset.sum_congr rfl fun i _ => pt_sum_onb b c k (f.curryLeft (b i)) (g.curryLeft (b i))
      _ = ∑ t : Fin k → ι', ∑ i, pt_evalLin f (⇑c ∘ t) (b i) * pt_evalLin g (⇑c ∘ t) (b i) :=
          Finset.sum_comm
      _ = ∑ t : Fin k → ι', ∑ j, pt_evalLin f (⇑c ∘ t) (c j) * pt_evalLin g (⇑c ∘ t) (c j) :=
          Finset.sum_congr rfl fun t _ => pt_sum_onb_lin b c _ _
      _ = _ := Finset.sum_comm

theorem pt_sum_comp {k : ℕ} (L : V →L[ℝ] V) (hL : ∀ v, ‖L v‖ = ‖v‖)
    (f g : MultilinearMap ℝ (fun _ : Fin k => V) ℂ) :
    ∑ s : Fin k → Fin (Module.finrank ℝ V),
        f (fun i => L (stdOrthonormalBasis ℝ V (s i))) *
          g (fun i => L (stdOrthonormalBasis ℝ V (s i))) =
      ∑ s : Fin k → Fin (Module.finrank ℝ V),
        f (fun i => stdOrthonormalBasis ℝ V (s i)) * g (fun i => stdOrthonormalBasis ℝ V (s i)) := by
  let li : V →ₗᵢ[ℝ] V := { toLinearMap := (L : V →ₗ[ℝ] V), norm_map' := hL }
  exact pt_sum_onb ((stdOrthonormalBasis ℝ V).map (li.toLinearIsometryEquiv rfl))
    (stdOrthonormalBasis ℝ V) k f g

theorem pt_sum_comp_mul {k : ℕ} (L : V →L[ℝ] V) (hL : ∀ v, ‖L v‖ = ‖v‖)
    (f g : MultilinearMap ℝ (fun _ : Fin k => V) ℂ) (a b : ℂ) :
    ∑ s : Fin k → Fin (Module.finrank ℝ V),
        a * f (fun i => L (stdOrthonormalBasis ℝ V (s i))) *
          (b * g (fun i => L (stdOrthonormalBasis ℝ V (s i)))) =
      ∑ s : Fin k → Fin (Module.finrank ℝ V),
        a * f (fun i => stdOrthonormalBasis ℝ V (s i)) *
          (b * g (fun i => stdOrthonormalBasis ℝ V (s i))) := by
  have h1 : ∀ F G : (Fin k → Fin (Module.finrank ℝ V)) → ℂ,
      ∑ s, a * F s * (b * G s) = (a * b) * ∑ s, F s * G s := by
    intro F G
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h1 (fun s => f (fun i => L (stdOrthonormalBasis ℝ V (s i))))
    (fun s => g (fun i => L (stdOrthonormalBasis ℝ V (s i)))),
    h1 (fun s => f (fun i => stdOrthonormalBasis ℝ V (s i)))
    (fun s => g (fun i => stdOrthonormalBasis ℝ V (s i))), pt_sum_comp L hL f g]

theorem pt_coord_toFib {k : ℕ} (ω : Alt V k) (s : Fin k → Fin (Module.finrank ℝ V)) :
    WithLp.ofLp ((toFib V k ω : Fib V k) : EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V))) s =
      ((Real.sqrt (k.factorial : ℝ) : ℂ))⁻¹ * ω (fun i => stdOrthonormalBasis ℝ V (s i)) := by
  rfl

noncomputable def pt_trF {k : ℕ} (L : V →L[ℝ] V) (x : Fib V k) : Fib V k :=
  toFib V k (((toFib V k).symm x).compContinuousLinearMap L)

theorem pt_trF_add {k : ℕ} (L : V →L[ℝ] V) (x y : Fib V k) :
    pt_trF L (x + y) = pt_trF L x + pt_trF L y := by
  have h : (toFib V k).symm (x + y) = (toFib V k).symm x + (toFib V k).symm y := map_add _ x y
  have h2 : ((toFib V k).symm x + (toFib V k).symm y).compContinuousLinearMap L =
      ((toFib V k).symm x).compContinuousLinearMap L +
        ((toFib V k).symm y).compContinuousLinearMap L := by
    ext v
    simp
  simp only [pt_trF]
  rw [h, h2]
  exact map_add _ _ _

theorem pt_trF_smul {k : ℕ} (L : V →L[ℝ] V) (c : ℂ) (x : Fib V k) :
    pt_trF L (c • x) = c • pt_trF L x := by
  have h : (toFib V k).symm (c • x) = c • (toFib V k).symm x := map_smul _ c x
  have h2 : (c • (toFib V k).symm x).compContinuousLinearMap L =
      c • ((toFib V k).symm x).compContinuousLinearMap L := by
    ext v
    simp
  simp only [pt_trF]
  rw [h, h2]
  exact map_smul _ _ _

theorem pt_trF_comp {k : ℕ} (L₁ L₂ : V →L[ℝ] V) (x : Fib V k) :
    pt_trF L₁ (pt_trF L₂ x) = pt_trF (L₂.comp L₁) x := by
  simp only [pt_trF, LinearEquiv.symm_apply_apply]
  congr 1

theorem pt_sum_trF {k : ℕ} (L : V →L[ℝ] V) (hL : ∀ v, ‖L v‖ = ‖v‖) (x y : Fib V k) :
    ∑ s, WithLp.ofLp ((pt_trF L x : Fib V k) :
        EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V))) s *
      WithLp.ofLp ((pt_trF L y : Fib V k) :
        EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V))) s =
    ∑ s, WithLp.ofLp ((x : Fib V k) : EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V))) s *
      WithLp.ofLp ((y : Fib V k) : EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V))) s := by
  obtain ⟨ω, rfl⟩ := (toFib V k).surjective x
  obtain ⟨η, rfl⟩ := (toFib V k).surjective y
  simp only [pt_trF, LinearEquiv.symm_apply_apply, pt_coord_toFib,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact pt_sum_comp_mul L hL ω.toContinuousMultilinearMap.toMultilinearMap
    η.toContinuousMultilinearMap.toMultilinearMap _ _

theorem pt_norm_trF {k : ℕ} (L : V →L[ℝ] V) (hL : ∀ v, ‖L v‖ = ‖v‖) (x : Fib V k) :
    ‖pt_trF L x‖ = ‖x‖ := by
  obtain ⟨ω, rfl⟩ := (toFib V k).surjective x
  have hsq : ‖((pt_trF L (toFib V k ω) : Fib V k) :
      EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V)))‖ ^ 2 =
      ‖((toFib V k ω : Fib V k) : EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V)))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Complex.ofReal_injective
    push_cast
    simp only [← Complex.mul_conj', pt_trF, LinearEquiv.symm_apply_apply, pt_coord_toFib,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, map_mul]
    exact pt_sum_comp_mul L hL ω.toContinuousMultilinearMap.toMultilinearMap
      (Complex.conjAe.toLinearMap.compMultilinearMap ω.toContinuousMultilinearMap.toMultilinearMap)
      _ _
  have h := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact h

noncomputable def pt_trL (L : V →L[ℝ] V) (a : Lam V) : Lam V :=
  WithLp.toLp 2 fun k => pt_trF L (WithLp.ofLp a k)

theorem pt_trL_add (L : V →L[ℝ] V) (a b : Lam V) : pt_trL L (a + b) = pt_trL L a + pt_trL L b := by
  simp only [pt_trL, WithLp.ofLp_add, Pi.add_apply, pt_trF_add]
  rfl

theorem pt_trL_smul (L : V →L[ℝ] V) (c : ℂ) (a : Lam V) : pt_trL L (c • a) = c • pt_trL L a := by
  simp only [pt_trL, WithLp.ofLp_smul, Pi.smul_apply, pt_trF_smul]
  rfl

theorem pt_trL_zero (L : V →L[ℝ] V) : pt_trL L 0 = 0 := by
  have h := pt_trL_smul L 0 0
  rwa [zero_smul, zero_smul] at h

theorem pt_trL_comp (L₁ L₂ : V →L[ℝ] V) (a : Lam V) :
    pt_trL L₁ (pt_trL L₂ a) = pt_trL (L₂.comp L₁) a := by
  simp only [pt_trL, WithLp.ofLp_toLp, pt_trF_comp]

theorem pt_norm_trL (L : V →L[ℝ] V) (hL : ∀ v, ‖L v‖ = ‖v‖) (a : Lam V) :
    ‖pt_trL L a‖ = ‖a‖ := by
  have hsq : ‖pt_trL L a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [pt_trL, WithLp.ofLp_toLp, pt_norm_trF L hL]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

theorem pt_bil_trL (L : V →L[ℝ] V) (hL : ∀ v, ‖L v‖ = ‖v‖) (a b : Lam V) :
    Lam.bil V (pt_trL L a) (pt_trL L b) = Lam.bil V a b := by
  simp only [Lam.bil, pt_trL, WithLp.ofLp_toLp]
  exact Finset.sum_congr rfl fun k _ => pt_sum_trF L hL _ _

theorem pt_continuous_toFib_symm (k : ℕ) :
    Continuous fun x : Fib V k => ((toFib V k).symm x : Alt V k) :=
  LinearMap.continuous_of_finiteDimensional (toFib V k).symm.toLinearMap

theorem pt_continuous_trF (k : ℕ) :
    Continuous fun q : (V →L[ℝ] V) × Fib V k => pt_trF q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  have h : (fun q : (V →L[ℝ] V) × Fib V k => ((pt_trF q.1 q.2 : Fib V k) :
      EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V)))) = fun q =>
      altCoords V k (((toFib V k).symm q.2).compContinuousLinearMap q.1) := by
    funext q
    rfl
  change Continuous (fun q : (V →L[ℝ] V) × Fib V k => ((pt_trF q.1 q.2 : Fib V k) :
      EuclideanSpace ℂ (Fin k → Fin (Module.finrank ℝ V))))
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  refine continuous_const.mul ?_
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h1 : Continuous fun q : (V →L[ℝ] V) × Fib V k => (toFib V k).symm q.2 :=
    (pt_continuous_toFib_symm k).comp continuous_snd
  fun_prop

theorem pt_continuous_trL : Continuous fun q : (V →L[ℝ] V) × Lam V => pt_trL q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
    (pt_continuous_trF (k : ℕ)).comp (continuous_fst.prodMk
      ((PiLp.continuous_apply 2 _ k).comp continuous_snd)))

end Bost.Lafforgue
