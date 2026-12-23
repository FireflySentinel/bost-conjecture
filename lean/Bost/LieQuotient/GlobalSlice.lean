module

public import Bost.LieQuotient.ProperSlice.Main
public import Bost.LieQuotient.Orthogonal
public import Bost.Lafforgue.Geometry.Instance
public import Bost.Lafforgue.Geometry.Dist
public import Bost.MeyerNest.SymmetricCompactFixedPoint
public import Bost.LocallyCompact.HaarCompactPower
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public noncomputable section

open Set Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix

namespace Bost.Lafforgue.SymGroup

open Bost.Lafforgue.Geometry Bost.LieQuotient

universe v w

variable {n : ℕ} (S : SymGroup (Fin n))

theorem mem_orthogonalGL_of_smul_zero (g : S.G) (hg : g • (0 : S.V) = 0) :
    (g : GL (Fin n) ℝ) ∈ orthogonalGL n := by
  set m : Matrix (Fin n) (Fin n) ℝ := ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) with hm
  have h : act m 0 = 0 := by
    have h := congrArg S.valL hg
    rwa [valL_smul,map_zero] at h
  have hP : IsPosM (m * mᵀ) := isPosM_mul_transpose (g : GL (Fin n) ℝ).isUnit
  have hlog : logm (m * mᵀ) = 0 := by
    rw [act,smul_zero,NormedSpace.exp_zero,Matrix.mul_one] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have h1 : m * mᵀ = 1 := by
    rw [← exp_logm hP,hlog,NormedSpace.exp_zero]
  exact mul_eq_one_comm.mp h1

theorem isCompact_stabilizer_zero : IsCompact (MulAction.stabilizer S.G (0 : S.V) : Set S.G) := by
  have hc : IsCompact ((Subtype.val : S.G → GL (Fin n) ℝ) ⁻¹' (orthogonalGL n : Set (GL (Fin n) ℝ))) :=
    S.isClosed_G.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_orthogonalGL n)
  refine hc.of_isClosed_subset ?_ fun g hg => S.mem_orthogonalGL_of_smul_zero g hg
  exact isClosed_eq (continuous_smulV.comp (continuous_id.prodMk continuous_const)) continuous_const

theorem valL_smul_of_stabilizer_zero (k : S.G) (hk : k • (0 : S.V) = 0) (x : S.V) :
    S.valL (k • x) = ((k : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * S.valL x *
      ((k : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h : ((k : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      ((k : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    S.mem_orthogonalGL_of_smul_zero k hk
  rw [valL_smul]
  exact act_orth h (mul_eq_one_comm.mp h) (valL_symm x)

def stabilizerZeroLinear (k : S.G) (hk : k • (0 : S.V) = 0) : S.V →L[ℝ] S.V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => k • x
      map_add' := fun x y => ext_valL (by
        rw [S.valL_smul_of_stabilizer_zero k hk,S.valL.map_add x y,S.valL.map_add (k • x) (k • y),
          S.valL_smul_of_stabilizer_zero k hk,S.valL_smul_of_stabilizer_zero k hk,Matrix.mul_add,
          Matrix.add_mul])
      map_smul' := fun c x => ext_valL (by
        rw [RingHom.id_apply,S.valL_smul_of_stabilizer_zero k hk,S.valL.map_smul c x,
          S.valL.map_smul c (k • x),S.valL_smul_of_stabilizer_zero k hk,Matrix.mul_smul,
          Matrix.smul_mul]) }

theorem stabilizerZeroLinear_apply (k : S.G) (hk : k • (0 : S.V) = 0) (x : S.V) :
    S.stabilizerZeroLinear k hk x = k • x := rfl

instance : ContinuousSMul S.G S.V := ⟨continuous_smulV⟩

theorem exists_equivariant_average {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [LocallyCompactSpace T] [MulAction K T]
    [ContinuousSMul K T] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ρ : K →* (E →L[ℝ] E)) (hρ : Continuous fun p : K × E => ρ p.1 p.2) (F : C(T,E)) :
    ∃ G : C(T,E), (∀ (k : K) (y : T), G (k • y) = ρ k (G y)) ∧
      ∀ y : T, (∀ k : K, F (k • y) = ρ k (F y)) → G y = F y := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨haarMeasure_self (K₀ := (⊤ : PositiveCompacts K))⟩
  have : IsMulRightInvariant μ := Bost.LocallyCompact.compactHaarProbability_isMulRightInvariant μ
  set I : T → K → E := fun y k => ρ k⁻¹ (F (k • y)) with hIdef
  have hI : Continuous (Function.uncurry I) :=
    hρ.comp (continuous_snd.inv.prodMk (F.continuous.comp (continuous_snd.smul continuous_fst)))
  have hint (y : T) : Integrable (I y) μ :=
    (hI.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Continuous (fun y => ∫ k, I y k ∂μ) := by
    have h := continuous_parametric_integral_of_continuous (μ := μ) (f := I) hI
      (isCompact_univ (X := K))
    simpa only [Measure.restrict_univ] using h
  refine ⟨⟨fun y => ∫ k, I y k ∂μ, hc⟩, fun j y => ?_, fun y hy => ?_⟩
  · have h (k : K) : I (j • y) k = ρ j (I y (k*j)) := by
      change ρ k⁻¹ (F (k • j • y)) = ρ j (ρ (k*j)⁻¹ (F ((k*j) • y)))
      rw [← mul_smul,← ContinuousLinearMap.comp_apply,show (ρ j).comp (ρ (k*j)⁻¹) = ρ j * ρ (k*j)⁻¹ from rfl,
        ← map_mul,mul_inv_rev,mul_inv_cancel_left]
    change (∫ k, I (j • y) k ∂μ) = ρ j (∫ k, I y k ∂μ)
    rw [integral_congr_ae (ae_of_all _ h),ContinuousLinearMap.integral_comp_comm _ ((hint y).comp_mul_right j),
      integral_mul_right_eq_self (I y) j]
  · have h (k : K) : I y k = F y := by
      change ρ k⁻¹ (F (k • y)) = F y
      rw [hy,← ContinuousLinearMap.comp_apply,show (ρ k⁻¹).comp (ρ k) = ρ k⁻¹ * ρ k from rfl,
        ← map_mul,inv_mul_cancel,map_one]
      rfl
    change (∫ k, I y k ∂μ) = F y
    rw [integral_congr_ae (ae_of_all _ h),integral_const,probReal_univ,one_smul]

def stabilizerZeroRep : MulAction.stabilizer S.G (0 : S.V) →* (S.V →L[ℝ] S.V) where
  toFun k := S.stabilizerZeroLinear k.1 k.2
  map_one' := ContinuousLinearMap.ext fun x => one_smul S.G x
  map_mul' j k := ContinuousLinearMap.ext fun x => mul_smul j.1 k.1 x

theorem stabilizerZeroRep_apply (k : MulAction.stabilizer S.G (0 : S.V)) (x : S.V) :
    S.stabilizerZeroRep k x = (k : S.G) • x := rfl

variable {W : Type w} [TopologicalSpace W] [NormalSpace W] [T2Space W] [SecondCountableTopology W]
  [LocallyCompactSpace W] [MulAction S.G W] [ContinuousSMul S.G W]

theorem exists_equivariant_slice {T : Set W} (hTc : IsClosed T) {U : Set W} (hU : IsClosed U)
    (iU : ∀ (g : S.G) (y : W), y ∈ U → g • y ∈ U)
    (iT : ∀ (g : S.G) (y : W), g • (0 : S.V) = 0 → y ∈ T → g • y ∈ T)
    (f : W → S.V) (cf : ContinuousOn f U) (ef : ∀ (g : S.G) (y : W), y ∈ U → f (g • y) = g • f y) :
    ∃ F : C(T,S.V), (∀ (g : S.G) (hg : g • (0 : S.V) = 0) (y : T),
        F ⟨g • (y : W), iT g y hg y.2⟩ = g • F y) ∧
      ∀ y : T, (y : W) ∈ U → F y = f y := by
  have : NormalSpace T := hTc.isClosedEmbedding_subtypeVal.normalSpace
  have : LocallyCompactSpace T := hTc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let A : Set T := Subtype.val ⁻¹' U
  have hA : IsClosed A := hU.preimage continuous_subtype_val
  have ca : Continuous (fun y : A => f (y : T)) := cf.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) (fun y => y.2)
  obtain ⟨F₀,hF₀⟩ := ContinuousMap.exists_restrict_eq hA (⟨_,ca⟩ : C(A,S.V))
  have hF (y : T) (hy : (y : W) ∈ U) : F₀ y = f y :=
    DFunLike.congr_fun hF₀ ⟨y,hy⟩
  let K : Subgroup S.G := MulAction.stabilizer S.G (0 : S.V)
  have : CompactSpace K := isCompact_iff_compactSpace.mp S.isCompact_stabilizer_zero
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  have : SecondCountableTopology (GL (Fin n) ℝ) :=
    Units.isInducing_embedProduct.secondCountableTopology
  have : SecondCountableTopology S.G := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : MulAction K T :=
    { smul := fun k y => ⟨(k : S.G) • (y : W), iT _ _ k.2 y.2⟩
      one_smul := fun y => Subtype.ext (one_smul S.G (y : W))
      mul_smul := fun j k y => Subtype.ext (mul_smul j.1 k.1 (y : W)) }
  have : ContinuousSMul K T := ⟨Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
    (fun p : K × T => iT _ _ p.1.2 p.2.2)⟩
  have hρ : Continuous (fun p : K × S.V => S.stabilizerZeroRep p.1 p.2) :=
    (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  obtain ⟨F,e,hFF⟩ := exists_equivariant_average S.stabilizerZeroRep hρ F₀
  refine ⟨F, fun g hg y => e ⟨g,hg⟩ y, fun y hy => ?_⟩
  refine (hFF y fun k => ?_).trans (hF y hy)
  have hky : ((k • y : T) : W) ∈ U := iU _ _ hy
  rw [hF _ hky,hF y hy]
  exact ef _ _ hy

omit [NormalSpace W] [T2Space W] [SecondCountableTopology W] [LocallyCompactSpace W] in
theorem exists_equivariant_of_slice {U₂ : Set W} (i₂ : ∀ (g : S.G) (y : W), y ∈ U₂ → g • y ∈ U₂)
    (f₂ : W → S.V) (c₂ : ContinuousOn f₂ U₂)
    (e₂ : ∀ (g : S.G) (y : W), y ∈ U₂ → f₂ (g • y) = g • f₂ y)
    {T : Set W} (hT : ∀ y : W, y ∈ T ↔ y ∈ U₂ ∧ f₂ y = 0)
    (F : C(T,S.V)) (eF : ∀ (g : S.G) (y y' : T), g • (0 : S.V) = 0 → (y' : W) = g • (y : W) →
      F y' = g • F y) :
    ∃ f : W → S.V, ContinuousOn f U₂ ∧ (∀ (g : S.G) (y : W), y ∈ U₂ → f (g • y) = g • f y) ∧
      ∀ y ∈ U₂, ∃ z : T, (z : W) = (S.sec (f₂ y))⁻¹ • y ∧ f y = S.sec (f₂ y) • F z := by
  classical
  have hs (y : W) (hy : y ∈ U₂) : (S.sec (f₂ y))⁻¹ • y ∈ T := by
    refine (hT _).mpr ⟨i₂ _ _ hy, ?_⟩
    rw [e₂ _ _ hy,inv_smul_eq_iff,sec_smul_zero]
  let f' (y : W) : S.V := if hy : y ∈ U₂ then S.sec (f₂ y) • F ⟨_,hs y hy⟩ else 0
  have hf' (y : W) (hy : y ∈ U₂) : f' y = S.sec (f₂ y) • F ⟨_,hs y hy⟩ := dite_eq_left hy
  have c' : ContinuousOn f' U₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsec : Continuous (fun y : U₂ => S.sec (f₂ y)) := continuous_sec.comp c₂.domRestrict
    have ha : Continuous (fun y : U₂ => (⟨(S.sec (f₂ y))⁻¹ • (y : W), hs y y.2⟩ : T)) :=
      Continuous.subtype_mk (hsec.inv.smul continuous_subtype_val) (fun y : U₂ => hs y y.2)
    have h : Continuous (fun y : U₂ => S.sec (f₂ y) •
        F ⟨(S.sec (f₂ y))⁻¹ • (y : W), hs y y.2⟩) := hsec.smul (F.continuous.comp ha)
    exact h.congr fun y => (hf' y y.2).symm
  refine ⟨f', c', fun g y hy => ?_, fun y hy => ⟨⟨_,hs y hy⟩,rfl,hf' y hy⟩⟩
  have hgy := i₂ g y hy
  obtain ⟨s,hsdef⟩ : ∃ s, s = S.sec (f₂ y) := ⟨_,rfl⟩
  obtain ⟨t,htdef⟩ : ∃ t, t = S.sec (f₂ (g • y)) := ⟨_,rfl⟩
  have hk : (t⁻¹ * g * s) • (0 : S.V) = 0 := by
    rw [mul_smul,mul_smul,hsdef,sec_smul_zero,← e₂ g y hy,inv_smul_eq_iff,htdef,sec_smul_zero]
  have hsy : s⁻¹ • y ∈ T := hsdef ▸ hs y hy
  have hty : t⁻¹ • (g • y) ∈ T := htdef ▸ hs _ hgy
  have h₁ : f' y = s • F ⟨_,hsy⟩ := by
    subst hsdef
    exact hf' y hy
  have h₂ : f' (g • y) = t • F ⟨_,hty⟩ := by
    subst htdef
    exact hf' _ hgy
  have ha : F ⟨_,hty⟩ = (t⁻¹ * g * s) • F ⟨_,hsy⟩ := by
    refine eF _ _ _ hk ?_
    change t⁻¹ • (g • y) = (t⁻¹ * g * s) • (s⁻¹ • y)
    rw [mul_smul,mul_smul,smul_inv_smul]
  rw [h₁,h₂,ha,← mul_smul,← mul_smul,show t * (t⁻¹ * g * s) = g * s by group]

theorem exists_equivariant_union {U₁ U₂ : Set W} (hU₁ : IsClosed U₁) (hU₂ : IsClosed U₂)
    (i₁ : ∀ (g : S.G) (y : W), y ∈ U₁ → g • y ∈ U₁)
    (i₂ : ∀ (g : S.G) (y : W), y ∈ U₂ → g • y ∈ U₂)
    (f₁ f₂ : W → S.V) (c₁ : ContinuousOn f₁ U₁) (c₂ : ContinuousOn f₂ U₂)
    (e₁ : ∀ (g : S.G) (y : W), y ∈ U₁ → f₁ (g • y) = g • f₁ y)
    (e₂ : ∀ (g : S.G) (y : W), y ∈ U₂ → f₂ (g • y) = g • f₂ y) :
    ∃ f : W → S.V, ContinuousOn f (U₁ ∪ U₂) ∧
      ∀ (g : S.G) (y : W), y ∈ U₁ ∪ U₂ → f (g • y) = g • f y := by
  classical
  obtain ⟨T,hT⟩ : ∃ T : Set W, T = U₂ ∩ f₂ ⁻¹' {0} := ⟨_,rfl⟩
  have hTc : IsClosed T := hT ▸ c₂.preimage_isClosed_of_isClosed hU₂ isClosed_singleton
  have hTm (y : W) : y ∈ T ↔ y ∈ U₂ ∧ f₂ y = 0 := by
    rw [hT]
    rfl
  have iT (g : S.G) (y : W) (hg : g • (0 : S.V) = 0) (hy : y ∈ T) : g • y ∈ T := by
    obtain ⟨h₂,h₀⟩ := (hTm y).mp hy
    exact (hTm _).mpr ⟨i₂ _ _ h₂, by rw [e₂ _ _ h₂,h₀,hg]⟩
  obtain ⟨F,eF,hF⟩ := S.exists_equivariant_slice hTc hU₁ i₁ iT f₁ c₁ e₁
  obtain ⟨f',c',e',hf'⟩ := S.exists_equivariant_of_slice i₂ f₂ c₂ e₂ hTm F fun g y y' hg h => by
    have : y' = ⟨g • (y : W), iT g y hg y.2⟩ := Subtype.ext h
    rw [this]
    exact eF g hg y
  have h₁₂ (y : W) (h₁ : y ∈ U₁) (h₂ : y ∈ U₂) : f' y = f₁ y := by
    obtain ⟨z,hz,h⟩ := hf' y h₂
    have hzU : (z : W) ∈ U₁ := hz ▸ i₁ _ _ h₁
    rw [h,hF z hzU,hz,e₁ _ _ h₁,smul_inv_smul]
  obtain ⟨f,hf⟩ : ∃ f : W → S.V, f = fun y => if y ∈ U₁ then f₁ y else f' y := ⟨_,rfl⟩
  have hf₁ : EqOn f f₁ U₁ := fun y hy => by
    rw [hf]
    exact ite_eq_left hy
  have hf₂ : EqOn f f' U₂ := fun y hy => by
    by_cases h : y ∈ U₁
    · exact (hf₁ h).trans (h₁₂ y h hy).symm
    · rw [hf]
      exact ite_eq_right h
  refine ⟨f, (c₁.congr hf₁).union_of_isClosed (c'.congr hf₂) hU₁ hU₂, fun g y hy => ?_⟩
  rcases hy with hy | hy
  · rw [hf₁ (i₁ g y hy),hf₁ hy,e₁ g y hy]
  · rw [hf₂ (i₂ g y hy),hf₂ hy,e' g y hy]

theorem exists_equivariant_finite {J : Type*} (D : J → Set W) (hD : ∀ j, IsClosed (D j))
    (hi : ∀ (j) (g : S.G) (y : W), y ∈ D j → g • y ∈ D j)
    (hf : ∀ j, ∃ f : W → S.V, ContinuousOn f (D j) ∧ ∀ (g : S.G) (y : W), y ∈ D j → f (g • y) = g • f y)
    (t : Finset J) :
    ∃ f : W → S.V, ContinuousOn f (⋃ j ∈ t, D j) ∧
      ∀ (g : S.G) (y : W), y ∈ ⋃ j ∈ t, D j → f (g • y) = g • f y := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuousOn_const, fun g y hy => by simp at hy⟩
  | insert j t _ ih =>
    obtain ⟨f₁,c₁,e₁⟩ := ih
    obtain ⟨f₂,c₂,e₂⟩ := hf j
    have hU : IsClosed (⋃ i ∈ t, D i) := isClosed_biUnion_finset fun i _ => hD i
    have hiU (g : S.G) (y : W) (hy : y ∈ ⋃ i ∈ t, D i) : g • y ∈ ⋃ i ∈ t, D i := by
      obtain ⟨i,hit,hyi⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨i,hit,hi i g y hyi⟩
    have h := S.exists_equivariant_union hU (hD j) hiU (hi j) f₁ f₂ c₁ c₂ e₁ e₂
    rwa [Finset.set_biUnion_insert,union_comm]

theorem exists_equivariant_of_local
    [T2Space (Quotient (MulAction.orbitRel S.G W))]
    [CompactSpace (Quotient (MulAction.orbitRel S.G W))]
    (h : ∀ w : W, ∃ O : Set W, IsOpen O ∧ w ∈ O ∧ (∀ (g : S.G) (y : W), y ∈ O → g • y ∈ O) ∧
      ∃ f : W → S.V, ContinuousOn f O ∧ ∀ (g : S.G) (y : W), y ∈ O → f (g • y) = g • f y) :
    ∃ f : W → S.V, Continuous f ∧ ∀ (g : S.G) (y : W), f (g • y) = g • f y := by
  classical
  choose O hO hmem hinv f hc he using h
  let p : W → Quotient (MulAction.orbitRel S.G W) := Quotient.mk _
  have hp : IsOpenMap p := isOpenMap_quotient_mk'_mul
  have hsat (w y : W) (hy : p y ∈ p '' O w) : y ∈ O w := by
    obtain ⟨z,hz,hzy⟩ := hy
    have hr : MulAction.orbitRel S.G W z y := Quotient.exact hzy
    obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Setoid.symm' _ hr)
    exact hg ▸ hinv w g z hz
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun w => p '' O w) (fun w => hp _ (hO w))
    (fun q _ => by
      obtain ⟨w,rfl⟩ := Quotient.mk_surjective q
      exact mem_iUnion.mpr ⟨w,w,hmem w,rfl⟩)
  obtain ⟨V,hV,hVc,hVs⟩ := exists_iUnion_eq_closed_subset (u := fun w : t => p '' O w)
    (fun w => hp _ (hO w)) (fun _ => toFinite _) (by
      refine eq_univ_of_forall fun q => ?_
      obtain ⟨w,hwt,hq⟩ := mem_iUnion₂.mp (ht (mem_univ q))
      exact mem_iUnion.mpr ⟨⟨w,hwt⟩,hq⟩)
  have hD (j : t) : p ⁻¹' V j ⊆ O j := fun y hy => hsat j y (hVs j hy)
  have hDi (j : t) (g : S.G) (y : W) (hy : y ∈ p ⁻¹' V j) : g • y ∈ p ⁻¹' V j := by
    have : p (g • y) = p y := Quotient.sound ⟨g,rfl⟩
    change p (g • y) ∈ V j
    rwa [this]
  obtain ⟨F,cF,eF⟩ := S.exists_equivariant_finite (fun j : t => p ⁻¹' V j)
    (fun j => (hVc j).preimage continuous_quotient_mk') hDi
    (fun j => ⟨f j,(hc j).mono (hD j),fun g y hy => he j g y (hD j hy)⟩) Finset.univ
  have hu : (⋃ j ∈ (Finset.univ : Finset t), p ⁻¹' V j) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hV.symm ▸ mem_univ (p y))
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,hj⟩
  rw [hu] at cF eF
  exact ⟨F,continuousOn_univ.mp cF,fun g y => eF g y (mem_univ _)⟩

theorem exists_equivariant_of_proper {U : Type v} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [LocallyCompactSpace U] [T2Space U] [SecondCountableTopology U]
    (q : U →* S.G) (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    {Z : Type w} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
    [MulAction U Z] [ContinuousSMul U Z] [ProperSMul U Z]
    (C : Set Z) (hC : IsCompact C) (hcover : ∀ z : Z, ∃ u : U, ∃ c ∈ C, u • c = z) :
    ∃ f : C(Z,S.V), ∀ (u : U) (z : Z), f (u • z) = q u • f z := by
  classical
  let N : Subgroup U := q.ker
  have hNc : IsClosed (N : Set U) := isClosed_singleton.preimage hq
  have : ProperSMul N Z := properSMul_of_isClosedEmbedding N.subtype
    hNc.isClosedEmbedding_subtypeVal (fun _ _ => rfl)
  let Y := Quotient (MulAction.orbitRel N Z)
  let p : Z → Y := Quotient.mk _
  have hp : IsOpenQuotientMap p :=
    ⟨Quotient.mk_surjective,continuous_quotient_mk',isOpenMap_quotient_mk'_mul⟩
  have : T2Space Y := t2Space_quotient_mulAction_of_properSMul
  have : LocallyCompactSpace Y := hp.locallyCompactSpace
  have : SecondCountableTopology Y := hp.secondCountableTopology
  have hpN (u : U) (hu : u ∈ N) (z : Z) : p (u • z) = p z := Quotient.sound ⟨⟨u,hu⟩,rfl⟩
  have hpcong (u v : U) (huv : q u = q v) (z z' : Z) (hz : p z = p z') : p (u • z) = p (v • z') := by
    have hr : MulAction.orbitRel N Z z z' := Quotient.exact hz
    obtain ⟨⟨m,hm⟩,hmz⟩ := MulAction.orbitRel_apply.mp hr
    have hn : u * m * v⁻¹ ∈ N := by
      change q (u * m * v⁻¹) = 1
      rw [map_mul,map_mul,map_inv,show q m = 1 from hm,mul_one,huv,mul_inv_cancel]
    have he : u • z = (u * m * v⁻¹) • v • z' := by
      rw [← hmz]
      change u • m • z' = _
      rw [← mul_smul,← mul_smul,inv_mul_cancel_right]
    rw [he,hpN _ hn]
  let lift := Function.surjInv hs
  have hlift (g : S.G) : q (lift g) = g := Function.surjInv_eq hs g
  let sm (g : S.G) : Y → Y := Quotient.lift (fun z => p (lift g • z))
    (fun a b hab => hpcong _ _ rfl a b (Quotient.sound hab))
  have hsm (u : U) (z : Z) : sm (q u) (p z) = p (u • z) := hpcong _ _ (hlift _) z z rfl
  let : MulAction S.G Y :=
    { smul := sm
      one_smul := fun y => by
        obtain ⟨z,rfl⟩ := hp.surjective y
        change sm 1 (p z) = p z
        rw [← map_one q,hsm,one_smul]
      mul_smul := fun g h y => by
        obtain ⟨z,rfl⟩ := hp.surjective y
        obtain ⟨a,rfl⟩ := hs g
        obtain ⟨b,rfl⟩ := hs h
        change sm (q a * q b) (p z) = sm (q a) (sm (q b) (p z))
        rw [← map_mul,hsm,hsm,hsm,mul_smul] }
  have : ContinuousSMul S.G Y := by
    refine ⟨?_⟩
    have hqq : IsOpenQuotientMap q := ⟨hs,hq,ho⟩
    apply (hqq.prodMap hp).continuous_comp_iff.mp
    have h : (fun x : S.G × Y => x.1 • x.2) ∘ Prod.map q p = fun x : U × Z => p (x.1 • x.2) :=
      funext fun x => hsm x.1 x.2
    rw [h]
    exact hp.continuous.comp continuous_smul
  let r : Y → Quotient (MulAction.orbitRel S.G Y) := Quotient.mk _
  have hr : Continuous r := continuous_quotient_mk'
  have : CompactSpace (Quotient (MulAction.orbitRel S.G Y)) := by
    refine ⟨?_⟩
    have h : (r ∘ p) '' C = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective x
      obtain ⟨z,rfl⟩ := hp.surjective y
      obtain ⟨u,c,hc,rfl⟩ := hcover z
      refine ⟨c,hc,Quotient.sound ?_⟩
      refine MulAction.orbitRel_apply.mpr ⟨(q u)⁻¹,?_⟩
      change (q u)⁻¹ • p (u • c) = p c
      rw [← hsm]
      change (q u)⁻¹ • q u • p c = p c
      rw [inv_smul_smul]
    rw [← h]
    exact hC.image (hr.comp hp.continuous)
  have : T2Space (Quotient (MulAction.orbitRel S.G Y)) := by
    let φ₀ : Y → Quotient (MulAction.orbitRel U Z) := Quotient.lift (Quotient.mk _)
      (fun a b hab => by
        obtain ⟨m,hm⟩ := MulAction.orbitRel_apply.mp hab
        exact Quotient.sound ⟨(m : U),hm⟩)
    have hφ₀ (z : Z) : φ₀ (p z) = Quotient.mk (MulAction.orbitRel U Z) z := rfl
    have cφ₀ : Continuous φ₀ := continuous_quotient_mk'.quotient_lift _
    let φ : Quotient (MulAction.orbitRel S.G Y) → Quotient (MulAction.orbitRel U Z) :=
      Quotient.lift φ₀ (fun a b hab => by
        obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp hab
        obtain ⟨u,rfl⟩ := hs g
        obtain ⟨z,rfl⟩ := hp.surjective b
        have ha : a = p (u • z) := hg.symm.trans (hsm u z)
        rw [ha,hφ₀,hφ₀]
        exact Quotient.sound ⟨u,rfl⟩)
    have cφ : Continuous φ := cφ₀.quotient_lift _
    have hφ : Function.Injective φ := by
      intro a b hab
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective a
      obtain ⟨y',rfl⟩ := Quotient.mk_surjective b
      obtain ⟨z,rfl⟩ := hp.surjective y
      obtain ⟨z',rfl⟩ := hp.surjective y'
      have h : MulAction.orbitRel U Z z z' := Quotient.exact hab
      obtain ⟨u,hu⟩ := MulAction.orbitRel_apply.mp h
      refine Quotient.sound (MulAction.orbitRel_apply.mpr ⟨q u,?_⟩)
      change sm (q u) (p z') = p z
      rw [hsm,← hu]
    have : T2Space (Quotient (MulAction.orbitRel U Z)) := t2Space_quotient_mulAction_of_properSMul
    exact T2Space.of_injective_continuous hφ cφ
  have hlocal (y : Y) : ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ (∀ (g : S.G) (y : Y), y ∈ O → g • y ∈ O) ∧
      ∃ f : Y → S.V, ContinuousOn f O ∧ ∀ (g : S.G) (y : Y), y ∈ O → f (g • y) = g • f y := by
    obtain ⟨z,rfl⟩ := hp.surjective y
    obtain ⟨s⟩ := nonempty_properSlice (G := U) z
    have hK : IsCompact ((s.subgroup.map q : Subgroup S.G) : Set S.G) := s.compact.image hq
    obtain ⟨x,hx⟩ := S.compactSubgroup_exists_fixedPoint (s.subgroup.map q) hK
    let c : U ⧸ s.subgroup → S.V := Quotient.lift (fun u => q u • x) (fun a b hab => by
      have h := QuotientGroup.leftRel_apply.mp hab
      have hfix : q (a⁻¹ * b) • x = x := hx ⟨_,⟨_,h,rfl⟩⟩
      rw [map_mul,map_inv,mul_smul,inv_smul_eq_iff] at hfix
      exact hfix.symm)
    have cc : Continuous c :=
      (continuous_smulV.comp (hq.prodMk continuous_const)).quotient_lift _
    have hc (u : U) (a : U ⧸ s.subgroup) : c (u • a) = q u • c a := by
      obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective a
      change q (u * b) • x = q u • q b • x
      rw [map_mul,mul_smul]
    let fZ (w : Z) : S.V := if hw : w ∈ s.neighborhood then c (s.map ⟨w,hw⟩) else 0
    have hfZ (w : Z) (hw : w ∈ s.neighborhood) : fZ w = c (s.map ⟨w,hw⟩) := dite_eq_left hw
    have heq (u : U) (w : Z) (hw : w ∈ s.neighborhood) : fZ (u • w) = q u • fZ w := by
      rw [hfZ _ (s.invariant u w hw),hfZ w hw,s.equivariant,hc]
    have hinvN (u : U) (hu : u ∈ N) (w : Z) : fZ (u • w) = fZ w := by
      by_cases hw : w ∈ s.neighborhood
      · rw [heq u w hw,show q u = 1 from hu,one_smul]
      · have huw : u • w ∉ s.neighborhood := fun h => hw (by
          have := s.invariant u⁻¹ _ h
          rwa [inv_smul_smul] at this)
        rw [show fZ (u • w) = 0 from dite_eq_right huw,show fZ w = 0 from dite_eq_right hw]
    let fY : Y → S.V := Quotient.lift fZ (fun a b hab => by
      obtain ⟨⟨m,hm⟩,hmb⟩ := MulAction.orbitRel_apply.mp hab
      exact hmb ▸ hinvN m hm b)
    refine ⟨p '' s.neighborhood,hp.isOpenMap _ s.open_neighborhood,⟨z,s.mem_neighborhood,rfl⟩,?_,
      fY,?_,?_⟩
    · rintro g _ ⟨w,hw,rfl⟩
      obtain ⟨u,rfl⟩ := hs g
      exact ⟨u • w,s.invariant u w hw,(hsm u w).symm⟩
    · have hres : IsOpenQuotientMap (s.neighborhood.restrictPreimage
          (fun w => w) |> fun _ => (MapsTo.restrict p s.neighborhood (p '' s.neighborhood)
            (mapsTo_image p s.neighborhood))) := by
        refine ⟨?_,?_,?_⟩
        · rintro ⟨_,w,hw,rfl⟩
          exact ⟨⟨w,hw⟩,rfl⟩
        · exact hp.continuous.restrict _
        · intro V hV
          have hV' : IsOpen (Subtype.val '' V) :=
            s.open_neighborhood.isOpenMap_subtype_val V hV
          have h := hp.isOpenMap _ hV'
          have he : (MapsTo.restrict p s.neighborhood (p '' s.neighborhood)
              (mapsTo_image p s.neighborhood)) '' V = Subtype.val ⁻¹' (p '' (Subtype.val '' V)) := by
            ext a
            constructor
            · rintro ⟨b,hb,rfl⟩
              exact ⟨b,⟨b,hb,rfl⟩,rfl⟩
            · rintro ⟨_,⟨b,hb,rfl⟩,ha⟩
              exact ⟨b,hb,Subtype.ext ha⟩
          rw [he]
          exact h.preimage continuous_subtype_val
      rw [continuousOn_iff_continuous_domRestrict]
      apply hres.continuous_comp_iff.mp
      have h : Continuous (fun w : s.neighborhood => c (s.map w)) := cc.comp s.continuous_map
      exact h.congr fun w => (hfZ w w.2).symm
    · rintro g _ ⟨w,hw,rfl⟩
      obtain ⟨u,rfl⟩ := hs g
      change fY (sm (q u) (p w)) = q u • fY (p w)
      rw [hsm]
      exact heq u w hw
  obtain ⟨f,cf,ef⟩ := S.exists_equivariant_of_local (W := Y) hlocal
  refine ⟨⟨f ∘ p,cf.comp hp.continuous⟩,fun u z => ?_⟩
  change f (p (u • z)) = q u • f (p z)
  rw [← hsm]
  exact ef (q u) (p z)

end Bost.Lafforgue.SymGroup
