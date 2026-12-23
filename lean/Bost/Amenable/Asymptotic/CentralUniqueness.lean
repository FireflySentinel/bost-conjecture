module

public import Bost.Amenable.Asymptotic.Extension
public import Bost.Amenable.Asymptotic.Equivalence
public import Bost.Amenable.Asymptotic.LinearHomotopy
public import Bost.Amenable.Asymptotic.CfcVanishing
public import Bost.Amenable.Asymptotic.CompHom
public import Bost.LocallyCompact.HaarWeightedPath

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement OAI.Pureness

variable {G J M A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra J]
  [CStarAlgebra M] [NonUnitalCStarAlgebra A]
  {αJ : IsometricAction ℂ G J} {αA : IsometricAction ℂ G A} {ι : J →⋆ₙₐ[ℂ] M}

local notation "T" => Set.Ici (1 : ℝ)

local instance centralUniquenessCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

def IsCentralMorphism (ι : J →⋆ₙₐ[ℂ] M) (u : T → J) (s : A → M)
    (φ : AsymptoticMorphism (suspensionAction αA 1) αJ) : Prop :=
  ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
    ι (φ.map t (scalarCoefficientSection f a)) -
      cfc (extendZero cubeCoordinate f) (ι (u t)) * s a) atTop (𝓝 0)

theorem IsCentralMorphism.nonempty_homotopy (hι : Function.Injective ι) {u u' : T → J}
    {s s' : A → M} {φ ψ : AsymptoticMorphism (suspensionAction αA 1) αJ}
    (hφ : IsCentralMorphism ι u s φ) (hψ : IsCentralMorphism ι u' s' ψ)
    (h : ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
      cfc (extendZero cubeCoordinate f) (ι (u t)) * s a -
        cfc (extendZero cubeCoordinate f) (ι (u' t)) * s' a) atTop (𝓝 0)) :
    Nonempty (Homotopy φ ψ) := by
  refine (asymptoticEquivalent_of_scalarSections φ ψ fun f a => ?_).nonempty_homotopy
  have hs := ((hφ f a).add (h f a)).sub (hψ f a)
  rw [add_zero, sub_zero] at hs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_zero_iff_norm_tendsto_zero.mp hs).congr fun t => ?_)
  rw [← NonUnitalStarAlgHom.norm_map ι hι (_ - _), map_sub]
  congr 1
  abel

omit [NonUnitalCStarAlgebra A] in
theorem tendsto_cfc_mul_section_sub (hι : Function.Injective ι) {S : Set M}
    (u : QuasicentralUnit αJ ι S) {s s' : A → M} (a : A) (h : s a - s' a ∈ range ι)
    (f : C₀(openCube 1, ℂ)) :
    Tendsto (fun t => cfc (extendZero cubeCoordinate f) (ι (u.unit t)) * s a -
      cfc (extendZero cubeCoordinate f) (ι (u.unit t)) * s' a) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := h
  have hn (x : J) : ‖ι x‖ = ‖x‖ := NonUnitalStarAlgHom.norm_map ι hι x
  have hc : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hn).continuous
  simp only [← mul_sub, ← hk]
  refine tendsto_cfc_mul_of_approximate (fun t => ι (u.unit t)) (hc.comp u.continuous_unit)
    (fun t => ?_) (fun t => (hn _).trans_le (u.norm_le_one t)) (ι k) ?_ _
    (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f) ?_
  · obtain ⟨b, hb⟩ := u.positive t
    rw [hb]
    exact (IsSelfAdjoint.star_mul_self b).map ι
  · have h := (hc.tendsto 0).comp (u.approximate k)
    rw [map_zero] at h
    exact h.congr fun t => by rw [Function.comp_apply, map_sub, map_mul]
  · exact extend_eq_zero cubeCoordinate f one_notMem_range_cubeCoordinate

def pathHom (ι : J →⋆ₙₐ[ℂ] M) : C(I, J) →⋆ₙₐ[ℂ] C(I, M) :=
  have hc : Continuous ι := AddMonoidHomClass.continuous_of_bound ι 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le ι a).trans_eq (one_mul _).symm
  { toFun := fun x => ⟨fun l => ι (x l), hc.comp x.continuous⟩
    map_smul' := fun c x => ContinuousMap.ext fun l => map_smul ι c (x l)
    map_zero' := ContinuousMap.ext fun _ => map_zero ι
    map_add' := fun x y => ContinuousMap.ext fun l => map_add ι (x l) (y l)
    map_mul' := fun x y => ContinuousMap.ext fun l => map_mul ι (x l) (y l)
    map_star' := fun x => ContinuousMap.ext fun l => map_star ι (x l) }

theorem pathHom_apply (x : C(I, J)) (l : I) : pathHom ι x l = ι (x l) := rfl

theorem injective_pathHom (hι : Function.Injective ι) : Function.Injective (pathHom ι) :=
  fun _ _ h => ContinuousMap.ext fun l => hι (DFunLike.congr_fun h l)

theorem mem_range_pathHom (hι : Function.Injective ι) (y : C(I, M)) (h : ∀ l, y l ∈ range ι) :
    y ∈ range (pathHom ι) := by
  choose x hx using h
  have hi : Isometry ι :=
    AddMonoidHomClass.isometry_of_norm ι (NonUnitalStarAlgHom.norm_map ι hι)
  have hc : Continuous x := hi.isEmbedding.continuous_iff.mpr
    (y.continuous.congr fun l => (hx l).symm)
  exact ⟨⟨x, hc⟩, ContinuousMap.ext hx⟩

theorem eventually_forall_unit_mul_sub_lt {S : Set M} (u : QuasicentralUnit αJ ι S)
    {K : Set J} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ k ∈ K, ‖u.unit t * k - k‖ < ε := by
  obtain ⟨F, hF, hc⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 4) (by positivity)
  have h : ∀ᶠ t in atTop, ∀ x ∈ F, ‖u.unit t * x - x‖ < ε / 4 := by
    refine (eventually_all_finite hF).mpr fun x _ => ?_
    have := (u.approximate x).norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [h] with t ht k hk
  obtain ⟨x, hxF, hx⟩ := mem_iUnion₂.mp (hc hk)
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h₁ : ‖u.unit t * (k - x)‖ ≤ ‖k - x‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (u.norm_le_one t))
  have h₂ : u.unit t * k - k = u.unit t * (k - x) + (u.unit t * x - x) - (k - x) := by
    rw [mul_sub]
    abel
  rw [h₂]
  have h₃ := norm_sub_le (u.unit t * (k - x) + (u.unit t * x - x)) (k - x)
  have h₄ := norm_add_le (u.unit t * (k - x)) (u.unit t * x - x)
  have h₅ := ht x hxF
  linarith

theorem exists_segment_eq_star_mul_self (x y : J) (hx : ∃ b : J, x = star b * b)
    (hy : ∃ c : J, y = star c * c) : ∃ b : C(I, J), Asymptotic.segment x y = star b * b := by
  let _ : PartialOrder C(I, J) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing C(I, J) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨b, hb⟩ := hx
  obtain ⟨c, hc⟩ := hy
  let p : C(I, J) := ⟨fun l => Real.sqrt (1 - (l : ℝ)) • b, by fun_prop⟩
  let q : C(I, J) := ⟨fun l => Real.sqrt (l : ℝ) • c, by fun_prop⟩
  refine CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ?_
  have h : Asymptotic.segment x y = star p * p + star q * q := by
    refine ContinuousMap.ext fun l => ?_
    have h₁ : Real.sqrt (1 - (l : ℝ)) * Real.sqrt (1 - (l : ℝ)) = 1 - (l : ℝ) :=
      Real.mul_self_sqrt (sub_nonneg.mpr l.property.2)
    have h₂ : Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ) = (l : ℝ) :=
      Real.mul_self_sqrt l.property.1
    change x + (l : ℝ) • (y - x) =
      star (Real.sqrt (1 - (l : ℝ)) • b) * (Real.sqrt (1 - (l : ℝ)) • b) +
        star (Real.sqrt (l : ℝ) • c) * (Real.sqrt (l : ℝ) • c)
    rw [star_smul, star_smul, star_trivial (Real.sqrt (1 - (l : ℝ))),
      star_trivial (Real.sqrt (l : ℝ)), smul_mul_smul_comm,
      smul_mul_smul_comm, h₁, h₂, ← hb, ← hc, sub_smul, one_smul, smul_sub]
    abel
  rw [h]
  exact add_nonneg (star_mul_self_nonneg p) (star_mul_self_nonneg q)

theorem tendsto_segment_mul_sub {S : Set M} (u v : QuasicentralUnit αJ ι S) (x : C(I, J)) :
    Tendsto (fun t => Asymptotic.segment (u.unit t) (v.unit t) * x - x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hK := isCompact_range x.continuous
  filter_upwards [eventually_forall_unit_mul_sub_lt u hK (half_pos hε),
    eventually_forall_unit_mul_sub_lt v hK (half_pos hε)] with t h₁ h₂
  rw [dist_zero_right]
  refine ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun l => ?_).trans_lt (half_lt_self hε)
  have e : (Asymptotic.segment (u.unit t) (v.unit t) * x - x) l =
      Asymptotic.segment (u.unit t * x l - x l) (v.unit t * x l - x l) l := by
    change (u.unit t + (l : ℝ) • (v.unit t - u.unit t)) * x l - x l =
      (u.unit t * x l - x l) +
        (l : ℝ) • ((v.unit t * x l - x l) - (u.unit t * x l - x l))
    rw [add_mul, smul_mul_assoc, sub_mul, sub_sub_sub_cancel_right]
    abel
  rw [e]
  refine (ContinuousMap.norm_coe_le_norm _ l).trans ?_
  exact (norm_segment_le _ _).trans
    (max_le (h₁ _ (mem_range_self l)).le (h₂ _ (mem_range_self l)).le)

theorem segment_commutator (x y : J) (m : M) (l : I) :
    (pathHom ι (Asymptotic.segment x y) * ContinuousMap.const I m -
        ContinuousMap.const I m * pathHom ι (Asymptotic.segment x y)) l =
      Asymptotic.segment (ι x * m - m * ι x) (ι y * m - m * ι y) l := by
  have hr (z : J) : ι ((l : ℝ) • z) = (l : ℝ) • ι z := by
    rw [← Complex.coe_smul (l : ℝ) z, map_smul, Complex.coe_smul]
  change ι (x + (l : ℝ) • (y - x)) * m - m * ι (x + (l : ℝ) • (y - x)) =
    (ι x * m - m * ι x) + (l : ℝ) • ((ι y * m - m * ι y) - (ι x * m - m * ι x))
  rw [map_add, hr, map_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
  simp only [smul_sub]
  abel

theorem tendsto_segment_commutator {S : Set M} (u v : QuasicentralUnit αJ ι S) {m : M}
    (hm : m ∈ S) :
    Tendsto (fun t =>
      pathHom ι (Asymptotic.segment (u.unit t) (v.unit t)) * ContinuousMap.const I m -
        ContinuousMap.const I m * pathHom ι (Asymptotic.segment (u.unit t) (v.unit t)))
      atTop (𝓝 0) := by
  have h := (u.central m hm).norm.max (v.central m hm).norm
  rw [norm_zero, max_self] at h
  refine squeeze_zero_norm (fun t => ?_) h
  refine (ContinuousMap.norm_le _ (le_max_of_le_left (norm_nonneg _))).mpr fun l => ?_
  rw [segment_commutator]
  refine (ContinuousMap.norm_coe_le_norm _ l).trans ?_
  exact norm_segment_le _ _

omit [TopologicalSpace G] in
theorem sectionAction_segment_sub (g : G) (x y : J) (l : I) :
    (sectionAction (J := I) αJ g (Asymptotic.segment x y) - Asymptotic.segment x y) l =
      Asymptotic.segment (αJ g x - x) (αJ g y - y) l := by
  have hr (z : J) : αJ g ((l : ℝ) • z) = (l : ℝ) • αJ g z := by
    rw [← Complex.coe_smul (l : ℝ) z, αJ.smul_toMonoidHom, Complex.coe_smul]
  change αJ g (x + (l : ℝ) • (y - x)) - (x + (l : ℝ) • (y - x)) =
    (αJ g x - x) + (l : ℝ) • ((αJ g y - y) - (αJ g x - x))
  rw [map_add, hr, map_sub]
  simp only [smul_sub]
  abel

theorem tendstoUniformlyOn_segment_invariant {S : Set M} (u v : QuasicentralUnit αJ ι S)
    (K : Set G) (hK : IsCompact K) :
    TendstoUniformlyOn (fun (t : T) (g : G) =>
      sectionAction (J := I) αJ g (Asymptotic.segment (u.unit t) (v.unit t)) -
        Asymptotic.segment (u.unit t) (v.unit t)) (fun _ => 0) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (u.invariant K hK) (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (v.invariant K hK) (ε / 2) (half_pos hε)] with t h₁ h₂ g hg
  have h₁' := h₁ g hg
  have h₂' := h₂ g hg
  rw [dist_zero_left] at h₁' h₂' ⊢
  refine ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun l => ?_).trans_lt (half_lt_self hε)
  rw [sectionAction_segment_sub]
  refine (ContinuousMap.norm_coe_le_norm _ l).trans ?_
  exact (norm_segment_le _ _).trans (max_le h₁'.le h₂'.le)

theorem continuous_segment_of_continuous {X : Type*} [TopologicalSpace X] {x y : X → J}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t => Asymptotic.segment (x t) (y t) := by
  refine continuous_iff_continuousAt.mpr fun t₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hx.tendsto t₀)).max
    (tendsto_iff_norm_sub_tendsto_zero.mp (hy.tendsto t₀))
  rw [max_self] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
  rw [segment_sub]
  exact norm_segment_le _ _

def QuasicentralUnit.segment {S : Set M} (u v : QuasicentralUnit αJ ι S) :
    QuasicentralUnit (sectionAction (J := I) αJ) (pathHom ι)
      (ContinuousMap.const I '' S) where
  unit t := Asymptotic.segment (u.unit t) (v.unit t)
  continuous_unit := continuous_segment_of_continuous u.continuous_unit v.continuous_unit
  positive t := exists_segment_eq_star_mul_self _ _ (u.positive t) (v.positive t)
  norm_le_one t := (norm_segment_le _ _).trans (max_le (u.norm_le_one t) (v.norm_le_one t))
  approximate x := tendsto_segment_mul_sub u v x
  central y hy := by
    obtain ⟨m, hm, rfl⟩ := hy
    exact tendsto_segment_commutator u v hm
  invariant K hK := tendstoUniformlyOn_segment_invariant u v K hK

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

theorem exists_centralHomotopy (αJ : IsometricAction ℂ G J) [αJ.StronglyContinuous]
    (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)
    (hι : Function.Injective ι) (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) (s : A → C(I, M))
    (hsc : ∀ a, Continuous fun g : G => sectionAction (J := I) αM g (s a))
    (hmul : ∀ a b l, s (a * b) l - s a l * s b l ∈ range ι)
    (hadd : ∀ a b l, s (a + b) l - (s a l + s b l) ∈ range ι)
    (hsmul : ∀ (c : ℂ) a l, s (c • a) l - c • s a l ∈ range ι)
    (hstar : ∀ a l, s (star a) l - star (s a l) ∈ range ι)
    (αA : IsometricAction ℂ G A) (hsg : ∀ g a l, αM g (s a l) - s (αA g a) l ∈ range ι)
    (w : QuasicentralUnit (sectionAction (J := I) αJ) (pathHom ι) (range s)) :
    ∃ φ₀ φ₁ : AsymptoticMorphism (suspensionAction αA 1) αJ,
      IsCentralMorphism ι (fun t => w.unit t 0) (fun a => s a 0) φ₀ ∧
      IsCentralMorphism ι (fun t => w.unit t 1) (fun a => s a 1) φ₁ ∧
      Nonempty (Homotopy φ₀ φ₁) := by
  have hideal' (m : C(I, M)) (k : C(I, J)) : ∃ k', pathHom ι k' = m * pathHom ι k :=
    mem_range_pathHom hι _ fun l => hideal (m l) (k l)
  have hιg' (g : G) (k : C(I, J)) :
      pathHom ι (sectionAction (J := I) αJ g k) =
        sectionAction (J := I) αM g (pathHom ι k) :=
    ContinuousMap.ext fun l => hιg g (k l)
  obtain ⟨Φ, hΦ⟩ := exists_centralAsymptoticMorphism (sectionAction (J := I) αJ)
    (sectionAction (J := I) αM) (pathHom ι) (injective_pathHom hι) hideal' hιg' s hsc
    (fun a b => mem_range_pathHom hι _ (hmul a b))
    (fun a b => mem_range_pathHom hι _ (hadd a b))
    (fun c a => mem_range_pathHom hι _ (hsmul c a))
    (fun a => mem_range_pathHom hι _ (hstar a)) αA
    (fun g a => mem_range_pathHom hι _ (hsg g a)) w
  let e (l : I) : C(I, J) →⋆ₙₐ[ℂ] J :=
    { toFun := fun x => x l
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  let ev (l : I) : C(I, M) →⋆ₐ[ℂ] M :=
    { toFun := fun x => x l
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  let φ (l : I) : AsymptoticMorphism (suspensionAction αA 1) αJ :=
    Φ.compHom (e l) fun _ _ => rfl
  have hφ (l : I) : IsCentralMorphism ι (fun t => w.unit t l) (fun a => s a l) (φ l) := by
    intro f a
    have h := ((continuous_eval_const (F := C(I, M)) l).tendsto 0).comp (hΦ f a)
    change Tendsto _ atTop (𝓝 (0 : M)) at h
    refine h.congr fun t => ?_
    have hsa : IsSelfAdjoint (pathHom ι (w.unit t)) := by
      obtain ⟨b, hb⟩ := w.positive t
      rw [hb]
      exact (IsSelfAdjoint.star_mul_self b).map (pathHom ι)
    have hcfc : (cfc (extendZero cubeCoordinate f) (pathHom ι (w.unit t))) l =
        cfc (extendZero cubeCoordinate f) (ι (w.unit t l)) :=
      StarAlgHom.map_cfc (S := ℂ) (ev l) (extendZero cubeCoordinate f) (pathHom ι (w.unit t))
        (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f).continuousOn
        (continuous_eval_const (F := C(I, M)) l) hsa.isStarNormal
        (hsa.map (ev l)).isStarNormal
    change ι (Φ.map t (scalarCoefficientSection f a) l) -
      (cfc (extendZero cubeCoordinate f) (pathHom ι (w.unit t))) l * s a l = _
    rw [hcfc]
    rfl
  exact ⟨φ 0, φ 1, hφ 0, hφ 1, ⟨{ path := Φ, start := fun _ _ => rfl, finish := fun _ _ => rfl }⟩⟩

theorem IsCentralMorphism.eqvGen_of_units (αM : IsometricAction ℂ G M) [αM.PreservesStar]
    [αJ.StronglyContinuous] (hι : Function.Injective ι)
    (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) {s : A → M}
    (hsc : ∀ a, Continuous fun g : G => αM g (s a))
    (hmul : ∀ a b, s (a * b) - s a * s b ∈ range ι)
    (hadd : ∀ a b, s (a + b) - (s a + s b) ∈ range ι)
    (hsmul : ∀ (c : ℂ) a, s (c • a) - c • s a ∈ range ι)
    (hstar : ∀ a, s (star a) - star (s a) ∈ range ι)
    (hsg : ∀ g a, αM g (s a) - s (αA g a) ∈ range ι)
    (u v : QuasicentralUnit αJ ι (range s))
    {φ ψ : AsymptoticMorphism (suspensionAction αA 1) αJ}
    (hφ : IsCentralMorphism ι u.unit s φ) (hψ : IsCentralMorphism ι v.unit s ψ) :
    Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ ψ := by
  let w : QuasicentralUnit (sectionAction (J := I) αJ) (pathHom ι)
      (range fun a => ContinuousMap.const I (s a)) :=
    (u.segment v).restrict (by
      rintro _ ⟨a, rfl⟩
      exact ⟨s a, mem_range_self a, rfl⟩)
  have hc (a : A) : Continuous fun g : G =>
      sectionAction (J := I) αM g (ContinuousMap.const I (s a)) :=
    ContinuousMap.continuous_const'.comp (hsc a)
  obtain ⟨φ₀, φ₁, h₀, h₁, h⟩ := exists_centralHomotopy αJ αM ι hι hideal hιg
    (fun a => ContinuousMap.const I (s a)) hc (fun a b _ => hmul a b) (fun a b _ => hadd a b)
    (fun c a _ => hsmul c a) (fun a _ => hstar a) αA (fun g a _ => hsg g a) w
  have e₀ : (fun t => w.unit t 0) = u.unit := funext fun t => by
    change u.unit t + ((0 : I) : ℝ) • (v.unit t - u.unit t) = u.unit t
    rw [Set.Icc.coe_zero, zero_smul, add_zero]
  have e₁ : (fun t => w.unit t 1) = v.unit := funext fun t => by
    change u.unit t + ((1 : I) : ℝ) • (v.unit t - u.unit t) = v.unit t
    rw [Set.Icc.coe_one, one_smul, add_sub_cancel]
  rw [e₀] at h₀
  rw [e₁] at h₁
  refine .trans _ φ₀ _ (.rel _ _ (hφ.nonempty_homotopy hι h₀ fun f a => ?_))
    (.trans _ φ₁ _ (.rel _ _ h) (.rel _ _ (h₁.nonempty_homotopy hι hψ fun f a => ?_)))
  · exact tendsto_const_nhds.congr fun _ => (sub_self _).symm
  · exact tendsto_const_nhds.congr fun _ => (sub_self _).symm

end Bost.Asymptotic
