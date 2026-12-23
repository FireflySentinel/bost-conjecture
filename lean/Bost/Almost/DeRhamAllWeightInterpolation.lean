module
public import Bost.Lafforgue.Poincare.EquivariantLocalBound
public import Bost.Almost.DeRhamCorrectionContinuity
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

def allWeightRegion (x : ℝ × ℝ) : Prop := x.2 ∈ Ioo (0:ℝ) 1

theorem isOpen_allWeightRegion : IsOpen {x : ℝ × ℝ | allWeightRegion x} :=
  isOpen_Ioo.preimage continuous_snd

structure AllWeightOperator where
  raw : (ℂ × C.Amb) → (ℂ × C.Amb)
  op : ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)
  embed : ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (x : ℂ × C.wLp s p),
    C.hatEmbed s p (op s p hp x) = raw (C.hatEmbed s p x)

noncomputable def AllWeightOperator.normAt (T : C.AllWeightOperator) (x : ℝ × ℝ) : ℝ := by
  classical
  exact if hx : allWeightRegion x then
    letI : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1 hx.2).le⟩
    ‖T.op x.1 (interpExponent x.2) (interpExponent_lt_top _)‖ else 0

theorem AllWeightOperator.normAt_eq (T : C.AllWeightOperator) {x : ℝ × ℝ} (hx : allWeightRegion x) :
    letI : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1 hx.2).le⟩
    T.normAt C x = ‖T.op x.1 (interpExponent x.2) (interpExponent_lt_top _)‖ := by
  rw [AllWeightOperator.normAt,dite_eq_left hx]

theorem AllWeightOperator.normAt_interpolate (T : C.AllWeightOperator) {x y z : ℝ × ℝ}
    (hx : allWeightRegion x) (hy : allWeightRegion y) (hz : allWeightRegion z)
    {θ H M N : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hs : (1-θ)*x.1+θ*y.1=z.1)
    (hr : (1-θ)*x.2+θ*y.2=z.2) (hH₀ : |x.1| ≤ H) (hH₁ : |y.1| ≤ H) (hHz : |z.1| ≤ H)
    (hM : T.normAt C x ≤ M) (hN : T.normAt C y ≤ N) (hM0 : 0 < M) (hN0 : 0 < N) :
    T.normAt C z ≤ (8*Real.exp (4*H))*M^(1-θ)*N^θ := by
  let p := interpExponent z.2
  let q := interpExponent (1-z.2)
  let p₀ := interpExponent x.2
  let q₀ := interpExponent (1-x.2)
  let p₁ := interpExponent y.2
  let q₁ := interpExponent (1-y.2)
  let : p.HolderConjugate q := interpExponent_conjugate hz.1 hz.2
  let : p₀.HolderConjugate q₀ := interpExponent_conjugate hx.1 hx.2
  let : p₁.HolderConjugate q₁ := interpExponent_conjugate hy.1 hy.2
  let : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let : Fact (1 ≤ p₀) := ⟨ENNReal.HolderConjugate.one_le p₀ q₀⟩
  let : Fact (1 ≤ q₀) := ⟨ENNReal.HolderConjugate.one_le q₀ p₀⟩
  let : Fact (1 ≤ p₁) := ⟨ENNReal.HolderConjugate.one_le p₁ q₁⟩
  let : Fact (1 ≤ q₁) := ⟨ENNReal.HolderConjugate.one_le q₁ p₁⟩
  have hpθ : (1-θ)*(p.toReal/p₀.toReal)+θ*(p.toReal/p₁.toReal)=1 := by
    dsimp [p,p₀,p₁]
    rw [interpExponent_toReal hz.1,interpExponent_toReal hx.1,interpExponent_toReal hy.1,div_inv_eq_mul,div_inv_eq_mul]
    calc
      _ = z.2⁻¹*((1-θ)*x.2+θ*y.2) := by ring
      _ = 1 := by rw [hr,inv_mul_cancel₀ hz.1.ne']
  have hqθ : (1-θ)*(q.toReal/q₀.toReal)+θ*(q.toReal/q₁.toReal)=1 := by
    dsimp [q,q₀,q₁]
    rw [interpExponent_toReal (sub_pos.2 hz.2),interpExponent_toReal (sub_pos.2 hx.2),interpExponent_toReal (sub_pos.2 hy.2),div_inv_eq_mul,div_inv_eq_mul]
    calc
      _ = (1-z.2)⁻¹*(1-((1-θ)*x.2+θ*y.2)) := by ring
      _ = 1 := by rw [hr,inv_mul_cancel₀ (sub_pos.2 hz.2).ne']
  have hM' : ‖T.op x.1 p₀ (interpExponent_lt_top _)‖ ≤ M := (T.normAt_eq C hx) ▸ hM
  have hN' : ‖T.op y.1 p₁ (interpExponent_lt_top _)‖ ≤ N := (T.normAt_eq C hy) ▸ hN
  rw [T.normAt_eq C hz]
  have h := C.weighted_operator_interpolation (p := p) (q := q) (p₀ := p₀) (q₀ := q₀) (p₁ := p₁) (q₁ := q₁)
    (interpExponent_lt_top _) (interpExponent_lt_top _) (interpExponent_lt_top _) (interpExponent_lt_top _) (interpExponent_lt_top _) (interpExponent_lt_top _)
    (interpExponent_one_lt (sub_pos.2 hz.2) (by linarith [hz.1])) hθ hθ' hs hpθ hqθ
    (T.op z.1 p (interpExponent_lt_top _)) (T.op x.1 p₀ (interpExponent_lt_top _)) (T.op y.1 p₁ (interpExponent_lt_top _))
    T.raw (T.embed _ _ _) (T.embed _ _ _) (T.embed _ _ _) hM' hN'
  have hp : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono (interpExponent_lt_top _) Fact.out
  have hq : 1 ≤ q.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono (interpExponent_lt_top _) Fact.out
  have hP : stepNormalization z.1 p.toReal ≤ 2*Real.exp H := (stepNormalization_le _ _ hp).trans (by gcongr)
  have hQ : stepNormalization (-z.1) q.toReal ≤ 2*Real.exp H := (stepNormalization_le _ _ hq).trans (by rw [abs_neg]; gcongr)
  have hQ0 : 0 ≤ stepNormalization (-z.1) q.toReal := (stepNormalization_pos _ _).le
  refine h.trans ?_
  calc
    _ ≤ (2*Real.exp H)*(2*Real.exp H)*(2*M*Real.exp (2*H))^(1-θ)*(2*N*Real.exp (2*H))^θ := by
      gcongr
    _ = _ := by
      rw [show 2*M*Real.exp (2*H) = (2*Real.exp (2*H))*M by ring,
        show 2*N*Real.exp (2*H) = (2*Real.exp (2*H))*N by ring,
        Real.mul_rpow (by positivity) hM0.le,Real.mul_rpow (by positivity) hN0.le]
      have he : (2*Real.exp (2*H))^(1-θ)*(2*Real.exp (2*H))^θ = 2*Real.exp (2*H) := by rw [← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one]
      rw [show (4*H) = H+H+2*H by ring,Real.exp_add,Real.exp_add]
      nlinarith only [congrArg (fun a => (2*Real.exp H)*(2*Real.exp H)*a*M^(1-θ)*N^θ) he]

theorem AllWeightOperator.normAt_box_bound (T : C.AllWeightOperator) {o : ℝ × ℝ} {δ M H : ℝ}
    (hδ : 0 < δ) (hH : 0 ≤ H) (hbox : ∀ x ∈ interpBox o δ, allWeightRegion x ∧ |x.1| ≤ H)
    (hM : 0 < M) (hCorners : ∀ i j, T.normAt C (interpCorner o δ i j) ≤ M) :
    ∀ x ∈ interpBox o δ, T.normAt C x ≤ (8*Real.exp (4*H))^2*M := by
  apply interpolated_box_bound hδ (by nlinarith [Real.one_le_exp_iff.2 (show 0 ≤ 4*H by positivity)]) hM
  · intro x hx y hy z hz θ hθ hθ' hs hr A B hA hB hAx hBy
    exact T.normAt_interpolate C (hbox x hx).1 (hbox y hy).1 (hbox z hz).1 hθ hθ' hs hr (hbox x hx).2 (hbox y hy).2 (hbox z hz).2 hAx hBy hA hB
  · exact hCorners

theorem exists_allWeightParameter_box (o : ℝ × ℝ) (ho : allWeightRegion o) :
    ∃ δ H : ℝ, 0 < δ ∧ 0 ≤ H ∧ ∀ x ∈ interpBox o δ, allWeightRegion x ∧ |x.1| ≤ H := by
  obtain ⟨δ,hδ,hU⟩ := exists_interpBox_subset isOpen_allWeightRegion ho
  refine ⟨δ,|o.1|+δ,hδ,by positivity,fun x hx => ⟨hU hx,?_⟩⟩
  calc
    _ = |(x.1-o.1)+o.1| := by rw [sub_add_cancel]
    _ ≤ |x.1-o.1|+|o.1| := abs_add_le _ _
    _ ≤ _ := by linarith [hx.1]

theorem AllWeightOperator.normAt_eventually_small {P : Type*} [TopologicalSpace P] (F : P → C.AllWeightOperator)
    {w : P} {o : ℝ × ℝ} {δ H ε A : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (hbox : ∀ x ∈ interpBox o δ, allWeightRegion x ∧ |x.1| ≤ H)
    (hA : 0 < A) (hε : (8*Real.exp (4*H))*A < ε)
    (hcenter : ∀ᶠ z in 𝓝 w, (F z).normAt C o ≤ A)
    (hcorners : ∀ i j, ContinuousAt (fun z => (F z).normAt C (interpCorner o δ i j)) w) :
    ∃ δ' > 0, ∀ᶠ z in 𝓝 w, ∀ x ∈ interpBox o δ', (F z).normAt C x ≤ ε := by
  let K := 8*Real.exp (4*H)
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : ∃ M > 0, ∀ i j, (F w).normAt C (interpCorner o δ i j) < M := by
    refine ⟨1 + |(F w).normAt C (interpCorner o δ false false)| + |(F w).normAt C (interpCorner o δ false true)| +
      |(F w).normAt C (interpCorner o δ true false)| + |(F w).normAt C (interpCorner o δ true true)|,by positivity,?_⟩
    intro i j
    cases i <;> cases j <;> linarith only [le_abs_self ((F w).normAt C (interpCorner o δ false false)),
      le_abs_self ((F w).normAt C (interpCorner o δ false true)),le_abs_self ((F w).normAt C (interpCorner o δ true false)),
      le_abs_self ((F w).normAt C (interpCorner o δ true true)),abs_nonneg ((F w).normAt C (interpCorner o δ false false)),
      abs_nonneg ((F w).normAt C (interpCorner o δ false true)),abs_nonneg ((F w).normAt C (interpCorner o δ true false)),
      abs_nonneg ((F w).normAt C (interpCorner o δ true true))]
  obtain ⟨M,hM,hMc⟩ := hM
  have hM' (i j : Bool) : ∀ᶠ z in 𝓝 w, (F z).normAt C (interpCorner o δ i j) ≤ M :=
    (hcorners i j).eventually (Iic_mem_nhds (hMc i j))
  obtain ⟨θ,hθ,hθ1,hθb⟩ := exists_interp_small_theta hK (by positivity : 0 < K^2*M) hA hε
  refine ⟨θ*δ,by positivity,?_⟩
  filter_upwards [hcenter,hM' false false,hM' false true,hM' true false,hM' true true] with z hz h₀ h₁ h₂ h₃ x hx
  have hx' : x ∈ interpBox o δ := by
    have hb : θ*δ ≤ δ := mul_le_of_le_one_left hδ.le hθ1
    exact ⟨hx.1.trans hb,hx.2.trans hb⟩
  obtain ⟨y,hy,hs,hr⟩ := interpBox_radial o hθ hx
  have hM' : (F z).normAt C y ≤ K^2*M := (F z).normAt_box_bound C hδ hH hbox hM (fun i j => by cases i <;> cases j <;> assumption) y hy
  have ho : o ∈ interpBox o δ := by simp [interpBox,hδ.le]
  exact ((F z).normAt_interpolate C (hbox o ho).1 (hbox y hy).1 (hbox x hx').1 hθ.le hθ1 hs hr
    (hbox o ho).2 (hbox y hy).2 (hbox x hx').2 hz hM' hA (by positivity)).trans hθb.le


end Bost.Lafforgue.Chart
