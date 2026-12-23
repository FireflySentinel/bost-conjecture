module

public import Bost.Lafforgue.Poincare.Transpose
public import Bost.Lafforgue.Poincare.EquivariantKernelTranspose
public import Bost.Almost.DeRhamDualCore
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem isTestF_smooth {f : V → Lam V}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) : C.IsTestF f :=
  ⟨C.unfrm f, C.dense_isTest_unfrm hf hc, (C.frmT_unfrm f).symm⟩

theorem pairHat_eq_of_test {y z : ℂ × C.Amb}
    (hy : LocallyIntegrable (y.2 : V → Lam V) C.vol)
    (hz : LocallyIntegrable (z.2 : V → Lam V) C.vol)
    (h : ∀ x : ℂ × (V → Lam V), C.IsTestF x.2 →
      C.pairHat y (C.ambOf' x) = C.pairHat z (C.ambOf' x)) : y = z := by
  apply Prod.ext
  · have h₀ := h (1,0) (C.isTestF_smooth contDiff_const HasCompactSupport.zero)
    unfold pairHat ambOf' pairing at h₀
    simp only [C.ambOf_zero, mul_one] at h₀
    have e (a : C.Amb) : (∫ v, Lam.bil V (a v) ((0 : C.Amb) v) ∂C.vol) = 0 := by
      rw [← integral_zero V ℂ]
      apply integral_congr_ae
      filter_upwards [AEEqFun.coeFn_zero (μ := C.vol) (β := Lam V)] with v hv
      change Lam.bil V (a v) ((0 : C.Amb) v) = 0
      rw [hv]
      exact map_zero (Lam.bilLinear (a v))
    rw [e y.2,e z.2,add_zero,add_zero] at h₀
    exact h₀
  · apply AEEqFun.ext
    apply ae_eq_of_integral_contDiff_smul_eq hy hz
    intro φ hφ hφc
    have hiy := hy.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hiz := hz.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    apply Lam.bil_ext
    intro b
    let ψ : V → Lam V := fun v => φ v • b
    have hψ : C.IsTestF ψ := C.isTestF_smooth (hφ.smul contDiff_const) hφc.smul_right
    have he := h (0,ψ) hψ
    unfold pairHat ambOf' pairing at he
    simp only [mul_zero,zero_add] at he
    let : NormedSpace ℝ (Lam V) := NormedSpace.restrictScalars ℝ ℂ (Lam V)
    let L : Lam V →L[ℝ] ℂ := (Lam.bilLinear b).restrictScalars ℝ
    have hEq (a : C.Amb) : (∫ v, Lam.bil V (a v) ((C.ambOf ψ : C.Amb) v) ∂C.vol) =
        ∫ v, L (φ v • a v) ∂C.vol := by
      apply integral_congr_ae
      filter_upwards [C.pt_coe_ambOf (C.testF_aesm hψ)] with v hv
      rw [hv]
      change Lam.bil V (a v) (φ v • b) = Lam.bil V b (φ v • a v)
      rw [Lam.bil_comm, Lam.bil_rsmul_left, Lam.bil_rsmul_right, Lam.bil_comm]
    have e₁ := L.integral_comp_comm hiy
    have e₂ := L.integral_comp_comm hiz
    have hh := e₁.symm.trans ((hEq y.2).symm.trans (he.trans ((hEq z.2).trans e₂)))
    exact (Lam.bil_comm V _ b).trans (hh.trans (Lam.bil_comm V b _))

variable {t u α : ℝ} {p q r v : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ v)]
  [p.HolderConjugate q] [r.HolderConjugate v]

theorem JAtAmb_independent_of_mem (ht : C.regionA t α p) (hu : C.regionA u α r)
    (hq : q ≠ ∞) (hv : v ≠ ∞) (y : ℂ × C.Amb)
    (hy : y.2 ∈ C.wLp (-t) q) (hy' : y.2 ∈ C.wLp (-u) v) :
    C.JAtAmb t α p q y = C.JAtAmb u α r v y := by
  let y₁ : ℂ × C.wLp (-t) q := (y.1,⟨y.2,hy⟩)
  let y₂ : ℂ × C.wLp (-u) v := (y.1,⟨y.2,hy'⟩)
  let a := C.JAtop t α p q y₁
  let b := C.JAtop u α r v y₂
  have h₁ : C.JAtAmb t α p q y = C.hatEmbed (-t) q a := C.JAtAmb_apply y₁
  have h₂ : C.JAtAmb u α r v y = C.hatEmbed (-u) v b := C.JAtAmb_apply y₂
  have ha : LocallyIntegrable ((a.2 : C.Amb) : V → Lam V) C.vol :=
    C.locallyIntegrable_of_memLp_wt Fact.out hq a.2.property
  have hb : LocallyIntegrable ((b.2 : C.Amb) : V → Lam V) C.vol :=
    C.locallyIntegrable_of_memLp_wt Fact.out hv b.2.property
  refine h₁.trans ((C.pairHat_eq_of_test (y := C.hatEmbed (-t) q a)
    (z := C.hatEmbed (-u) v b) ha hb ?_).trans h₂.symm)
  intro x hx
  let x₁ := C.hatTest t p x hx
  let x₂ := C.hatTest u r x hx
  have hA : C.hatEmbed t p (C.JAop t α p x₁) = C.JAAmb α (C.ambOf' x) := by
    exact Prod.ext (C.JAop_apply ht x₁).1 (C.JAop_apply ht x₁).2
  have hB : C.hatEmbed u r (C.JAop u α r x₂) = C.JAAmb α (C.ambOf' x) := by
    exact Prod.ext (C.JAop_apply hu x₂).1 (C.JAop_apply hu x₂).2
  calc
    _ = C.hatPair a x₁ := rfl
    _ = C.hatPair y₁ (C.JAop t α p x₁) := C.JAtop_pair ht y₁ x₁
    _ = C.pairHat y (C.JAAmb α (C.ambOf' x)) := by
      rw [C.hatPair_eq_pairHat,hA]
      rfl
    _ = C.hatPair y₂ (C.JAop u α r x₂) := by
      rw [C.hatPair_eq_pairHat,hB]
      rfl
    _ = C.hatPair b x₂ := (C.JAtop_pair hu y₂ x₂).symm
    _ = _ := rfl

theorem JAtAmb_test_independent (ht : C.regionA t α p) (hu : C.regionA u α r)
    (hq : q ≠ ∞) (hv : v ≠ ∞) (y : ℂ × (V → Lam V)) (hy : C.IsTestF y.2) :
    C.JAtAmb t α p q (C.ambOf' y) = C.JAtAmb u α r v (C.ambOf' y) :=
  C.JAtAmb_independent_of_mem ht hu hq hv (C.ambOf' y)
    (C.hatTest (-t) q y hy).2.property (C.hatTest (-u) v y hy).2.property

section Theta

variable {a b h : ℝ}

def hatThetaTransport (α : ℝ) (h : b = a-α) (p : ℝ≥0∞)
    (x : ℂ × C.wLp a p) : ℂ × C.wLp b p :=
  (x.1,C.th_thetaL α p h x.2)

theorem pairHat_thetaAmb (α : ℝ) (y x : ℂ × C.Amb) :
    C.pairHat y (x.1,C.thetaAmb α x.2) = C.pairHat (y.1,C.thetaAmb α y.2) x := by
  unfold pairHat pairing
  congr 1
  apply integral_congr_ae
  filter_upwards [C.th_coe_thetaAmb α y.2,C.th_coe_thetaAmb α x.2] with z hy hx
  rw [hx,hy]
  simp only [thetaRaw,Lam.bil_smul_left,Lam.bil_smul_right]

omit [p.HolderConjugate q] in
theorem hatPair_thetaTransport (α : ℝ) (h : b = a-α)
    (y : ℂ × C.wLp (-b) q) (x : ℂ × C.wLp a p) :
    C.hatPair y (C.hatThetaTransport α h p x) =
    C.hatPair (C.hatThetaTransport α (show -a = -b-α by linarith) q y) x := by
  have h := C.pairHat_thetaAmb α (C.hatEmbed (-b) q y) (C.hatEmbed a p x)
  exact h

theorem JAop_zero_eq_Jop (hs : C.region a p) (x : ℂ × C.wLp a p) :
    C.JAop a 0 p x = C.Jop a p x := by
  have hr : C.regionA a 0 p := ⟨hs.2.2.1.le,le_rfl,by simpa only [add_zero] using hs⟩
  have e₁ := C.JAop_apply hr x
  have e₂ := C.Jop_apply hs x
  have h₁ : C.hatEmbed a p (C.JAop a 0 p x) = C.JAAmb 0 (C.hatEmbed a p x) := Prod.ext e₁.1 e₁.2
  have h₂ : C.hatEmbed a p (C.Jop a p x) = C.JAmb (C.hatEmbed a p x) := Prod.ext e₂.1 e₂.2
  have h₀ := congrFun (C.JAAmb_zero) (C.hatEmbed a p x)
  have h := h₁.trans (h₀.trans h₂.symm)
  apply C.hatEmbed_injective a p
  exact h

theorem JAtop_thetaTransport (ht : C.regionA t α p) (y : ℂ × C.wLp (-t) q) :
    C.JAtop t α p q y = C.hatThetaTransport (-α) (show -t = -(t+α)-(-α) by ring) q
      (C.JAtop (t+α) 0 p q (C.hatThetaTransport α (show -(t+α) = -t-α by ring) q y)) := by
  let Y := C.hatThetaTransport α (show -(t+α) = -t-α by ring) q y
  have hr : C.regionA (t+α) 0 p := ⟨add_nonneg ht.1 ht.2.1,le_rfl,by simpa only [add_zero] using ht.2.2⟩
  apply C.hatPair_unique ht.2.2.1 ht.2.2.2.1
  intro x
  let X := C.hatThetaTransport (-α) (show t+α = t-(-α) by ring) p x
  have hR : C.JAop t α p x = C.hatThetaTransport α (show t = (t+α)-α by ring) p (C.Jop (t+α) p X) :=
    C.th_JAop_eq ht x
  calc
    _ = C.hatPair y (C.JAop t α p x) := C.JAtop_pair ht y x
    _ = C.hatPair y (C.hatThetaTransport α (show t = (t+α)-α by ring) p (C.Jop (t+α) p X)) :=
      congrArg (C.hatPair y) hR
    _ = C.hatPair Y (C.Jop (t+α) p X) := C.hatPair_thetaTransport α (by ring) y _
    _ = C.hatPair Y (C.JAop (t+α) 0 p X) :=
      congrArg (C.hatPair Y) (C.JAop_zero_eq_Jop ht.2.2 X).symm
    _ = C.hatPair (C.JAtop (t+α) 0 p q Y) X := (C.JAtop_pair hr Y X).symm
    _ = _ := C.hatPair_thetaTransport (-α) (by ring) _ x

theorem JAtAmb_thetaTransport (ht : C.regionA t α p) (y : ℂ × C.Amb)
    (hy : y.2 ∈ C.wLp (-t) q) :
    C.JAtAmb t α p q y =
      ((C.JAtAmb (t+α) 0 p q (y.1,C.thetaAmb α y.2)).1,
        C.thetaAmb (-α) (C.JAtAmb (t+α) 0 p q (y.1,C.thetaAmb α y.2)).2) := by
  let Y : ℂ × C.wLp (-t) q := (y.1,⟨y.2,hy⟩)
  let Z := C.hatThetaTransport α (show -(t+α) = -t-α by ring) q Y
  have h₁ : C.JAtAmb t α p q y = C.hatEmbed (-t) q (C.JAtop t α p q Y) := C.JAtAmb_apply Y
  have h₂ : C.JAtAmb (t+α) 0 p q (y.1,C.thetaAmb α y.2) =
      C.hatEmbed (-(t+α)) q (C.JAtop (t+α) 0 p q Z) := C.JAtAmb_apply Z
  have h₃ := congrArg (C.hatEmbed (-t) q) (C.JAtop_thetaTransport ht Y)
  exact h₁.trans (h₃.trans (congrArg (fun z : ℂ × C.Amb => (z.1,C.thetaAmb (-α) z.2)) h₂.symm))

end Theta

end Bost.Lafforgue.Chart
