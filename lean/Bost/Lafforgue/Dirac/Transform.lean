module

public import Bost.Lafforgue.Dirac.Unbounded
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

open scoped InnerProductSpace
open LinearPMap

namespace Bost.Lafforgue.Dirac

section Tot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E}

noncomputable def tot (T : E →ₗ.[ℂ] E) (x : E) : E := by
  classical
  exact if h : x ∈ T.domain then T ⟨x, h⟩ else 0

theorem tot_of_mem {x : E} (h : x ∈ T.domain) : tot T x = T ⟨x, h⟩ := by
  simp [tot, h]

theorem tot_coe (x : T.domain) : tot T x = T x := tot_of_mem x.2

theorem tot_add {x y : E} (hx : x ∈ T.domain) (hy : y ∈ T.domain) :
    tot T (x + y) = tot T x + tot T y := by
  rw [tot_of_mem hx, tot_of_mem hy, tot_of_mem (T.domain.add_mem hx hy), ← LinearPMap.map_add]
  rfl

theorem tot_smul (c : ℂ) {x : E} (hx : x ∈ T.domain) : tot T (c • x) = c • tot T x := by
  rw [tot_of_mem hx, tot_of_mem (T.domain.smul_mem c hx), ← LinearPMap.map_smul]
  rfl

theorem tot_neg {x : E} (hx : x ∈ T.domain) : tot T (-x) = -tot T x := by
  rw [tot_of_mem hx, tot_of_mem (T.domain.neg_mem hx), ← LinearPMap.map_neg]
  rfl

theorem tot_sub {x y : E} (hx : x ∈ T.domain) (hy : y ∈ T.domain) :
    tot T (x - y) = tot T x - tot T y := by
  rw [sub_eq_add_neg, tot_add hx (T.domain.neg_mem hy), tot_neg hy, sub_eq_add_neg]

theorem tot_zero : tot T 0 = 0 := by
  rw [tot_of_mem T.domain.zero_mem]
  exact LinearPMap.map_zero T

end Tot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

include hT in
theorem sa_apply (x : T†.domain) : ∃ h : (x : E) ∈ T.domain, T ⟨x, h⟩ = T† x := by
  have hle : T† ≤ T := le_of_eq hT
  exact ⟨hle.1 x.2, (hle.2 (x := x) (y := ⟨x, hle.1 x.2⟩) rfl).symm⟩

include hT in
theorem sa_inner {x y : E} (hx : x ∈ T.domain) (hy : y ∈ T.domain) :
    ⟪tot T x, y⟫_ℂ = ⟪x, tot T y⟫_ℂ := by
  have hle : T ≤ T† := le_of_eq hT.symm
  have h := adjoint_inner hT.dense_domain ⟨x, hle.1 hx⟩ ⟨y, hy⟩
  rw [tot_of_mem hx, tot_of_mem hy, ← h]
  congr 1
  exact hle.2 (x := ⟨x, hx⟩) (y := ⟨x, hle.1 hx⟩) rfl

include hT in
theorem exists_resolvent (f : E) :
    ∃ u : E, u ∈ T.domain ∧ tot T u ∈ T.domain ∧ u + tot T (tot T u) = f := by
  obtain ⟨u, b, h1, h2⟩ := graph_decomp hT.isClosed hT.dense_domain f 0
  obtain ⟨hb, hbT⟩ := sa_apply hT b
  have hbu : (b : E) = -tot T u := by
    rw [tot_coe, ← sub_eq_zero, sub_neg_eq_add, add_comm, ← h2]
  have hTu : tot T u ∈ T.domain := by
    have := T.domain.neg_mem hb
    rwa [hbu, neg_neg] at this
  refine ⟨u, u.2, hTu, ?_⟩
  have e : tot T (b : E) = T† b := by rw [tot_of_mem hb, hbT]
  rw [h1, ← e, hbu, tot_neg hTu, sub_neg_eq_add]

include hT in
theorem resolvent_unique {u v : E} (hu : u ∈ T.domain) (hv : v ∈ T.domain)
    (hu' : tot T u ∈ T.domain) (hv' : tot T v ∈ T.domain)
    (h : u + tot T (tot T u) = v + tot T (tot T v)) : u = v := by
  have hw : u - v ∈ T.domain := T.domain.sub_mem hu hv
  have hw' : tot T (u - v) ∈ T.domain := by
    rw [tot_sub hu hv]; exact T.domain.sub_mem hu' hv'
  have e : (u - v) + tot T (tot T (u - v)) = 0 := by
    rw [tot_sub hu hv, tot_sub hu' hv', ← sub_eq_zero.2 h]
    abel
  have key : ⟪(u - v) + tot T (tot T (u - v)), u - v⟫_ℂ =
      ⟪u - v, u - v⟫_ℂ + ⟪tot T (u - v), tot T (u - v)⟫_ℂ := by
    rw [inner_add_left, sa_inner hT hw' hw]
  rw [e, inner_zero_left] at key
  exact sub_eq_zero.1 (eq_zero_of_inner_self_add key.symm).1

noncomputable def resFun (f : E) : E := (exists_resolvent hT f).choose

theorem resFun_spec (f : E) : resFun hT f ∈ T.domain ∧ tot T (resFun hT f) ∈ T.domain ∧
    resFun hT f + tot T (tot T (resFun hT f)) = f :=
  (exists_resolvent hT f).choose_spec

theorem resFun_eq {u : E} (hu : u ∈ T.domain) (hu' : tot T u ∈ T.domain) :
    resFun hT (u + tot T (tot T u)) = u := by
  obtain ⟨h1, h2, h3⟩ := resFun_spec hT (u + tot T (tot T u))
  exact resolvent_unique hT h1 hu h2 hu' h3

theorem resFun_norm (f : E) :
    ‖resFun hT f‖ ^ 2 + ‖tot T (resFun hT f)‖ ^ 2 ≤ ‖f‖ * ‖resFun hT f‖ := by
  obtain ⟨h1, h2, h3⟩ := resFun_spec hT f
  have e0 : ⟪f, resFun hT f⟫_ℂ =
      ⟪resFun hT f + tot T (tot T (resFun hT f)), resFun hT f⟫_ℂ := by rw [h3]
  have key : ⟪f, resFun hT f⟫_ℂ = ⟪resFun hT f, resFun hT f⟫_ℂ +
      ⟪tot T (resFun hT f), tot T (resFun hT f)⟫_ℂ := by
    rw [e0, inner_add_left, sa_inner hT h2 h1]
  have hre := congrArg (RCLike.re (K := ℂ)) key
  rw [_root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
  have h4 : RCLike.re ⟪f, resFun hT f⟫_ℂ ≤ ‖f‖ * ‖resFun hT f‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  linarith

theorem resFun_norm_le (f : E) : ‖resFun hT f‖ ≤ ‖f‖ := by
  have h := resFun_norm hT f
  have h0 := sq_nonneg ‖tot T (resFun hT f)‖
  by_cases hz : ‖resFun hT f‖ = 0
  · rw [hz]; exact norm_nonneg _
  · have hp : 0 < ‖resFun hT f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith

theorem resFun_T_norm_le (f : E) : ‖tot T (resFun hT f)‖ ≤ ‖f‖ := by
  have h := resFun_norm hT f
  have h1 := resFun_norm_le hT f
  have h2 : ‖f‖ * ‖resFun hT f‖ ≤ ‖f‖ ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  nlinarith [sq_nonneg ‖resFun hT f‖, norm_nonneg (tot T (resFun hT f)), norm_nonneg f]

theorem resFun_add (f g : E) : resFun hT (f + g) = resFun hT f + resFun hT g := by
  obtain ⟨hf1, hf2, hf3⟩ := resFun_spec hT f
  obtain ⟨hg1, hg2, hg3⟩ := resFun_spec hT g
  have hu : resFun hT f + resFun hT g ∈ T.domain := T.domain.add_mem hf1 hg1
  have hu' : tot T (resFun hT f + resFun hT g) ∈ T.domain := by
    rw [tot_add hf1 hg1]; exact T.domain.add_mem hf2 hg2
  have e : (resFun hT f + resFun hT g) + tot T (tot T (resFun hT f + resFun hT g)) = f + g := by
    rw [tot_add hf1 hg1, tot_add hf2 hg2, add_add_add_comm, hf3, hg3]
  calc resFun hT (f + g) = resFun hT ((resFun hT f + resFun hT g) +
        tot T (tot T (resFun hT f + resFun hT g))) := by rw [e]
    _ = _ := resFun_eq hT hu hu'

theorem resFun_smul (c : ℂ) (f : E) : resFun hT (c • f) = c • resFun hT f := by
  obtain ⟨hf1, hf2, hf3⟩ := resFun_spec hT f
  have hu : c • resFun hT f ∈ T.domain := T.domain.smul_mem c hf1
  have hu' : tot T (c • resFun hT f) ∈ T.domain := by
    rw [tot_smul c hf1]; exact T.domain.smul_mem c hf2
  have e : c • resFun hT f + tot T (tot T (c • resFun hT f)) = c • f := by
    rw [tot_smul c hf1, tot_smul c hf2, ← smul_add, hf3]
  calc resFun hT (c • f) = resFun hT (c • resFun hT f + tot T (tot T (c • resFun hT f))) := by
        rw [e]
    _ = _ := resFun_eq hT hu hu'

noncomputable def res : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := resFun hT
      map_add' := resFun_add hT
      map_smul' := resFun_smul hT } 1 fun f => by
    simpa using resFun_norm_le hT f

theorem res_apply (f : E) : res hT f = resFun hT f := rfl

theorem res_mem (f : E) : res hT f ∈ T.domain := (resFun_spec hT f).1

noncomputable def resT : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => tot T (res hT f)
      map_add' := fun f g => by
        rw [_root_.map_add, tot_add (res_mem hT f) (res_mem hT g)]
      map_smul' := fun c f => by
        rw [_root_.map_smul, tot_smul c (res_mem hT f), RingHom.id_apply] } 1 fun f => by
    change ‖tot T (res hT f)‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact resFun_T_norm_le hT f

theorem resT_apply (f : E) : resT hT f = tot T (res hT f) := rfl

theorem resT_mem (f : E) : resT hT f ∈ T.domain := (resFun_spec hT f).2.1

theorem res_add_resT (f : E) : res hT f + tot T (resT hT f) = f := (resFun_spec hT f).2.2

theorem res_eq {u : E} (hu : u ∈ T.domain) (hu' : tot T u ∈ T.domain) :
    res hT (u + tot T (tot T u)) = u :=
  resFun_eq hT hu hu'

theorem inner_res_left (f g : E) :
    ⟪res hT f, g⟫_ℂ = ⟪res hT f, res hT g⟫_ℂ + ⟪resT hT f, resT hT g⟫_ℂ := by
  conv_lhs => rw [← res_add_resT hT g]
  rw [inner_add_right, resT_apply hT f, sa_inner hT (res_mem hT f) (resT_mem hT g)]

theorem isSelfAdjoint_res : IsSelfAdjoint (res hT) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪res hT f, g⟫_ℂ = ⟪f, res hT g⟫_ℂ
  have h1 := inner_res_left hT f g
  have h2 := inner_res_left hT g f
  rw [h1, ← inner_conj_symm f, h2, _root_.map_add, inner_conj_symm, inner_conj_symm]

theorem res_nonneg : 0 ≤ res hT := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_res hT, fun f => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_res_left, _root_.map_add,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  positivity

theorem isSelfAdjoint_resT : IsSelfAdjoint (resT hT) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪resT hT f, g⟫_ℂ = ⟪f, resT hT g⟫_ℂ
  conv_lhs => rw [← res_add_resT hT g]
  conv_rhs => rw [← res_add_resT hT f]
  rw [inner_add_right, inner_add_left, sa_inner hT (resT_mem hT f) (resT_mem hT g)]
  have h := sa_inner hT (res_mem hT f) (res_mem hT g)
  rw [← resT_apply, ← resT_apply] at h
  rw [h]

theorem res_injective : Function.Injective (res hT) := by
  intro f g h
  have e : resT hT f = resT hT g := by rw [resT_apply, resT_apply, h]
  calc f = res hT f + tot T (resT hT f) := (res_add_resT hT f).symm
    _ = res hT g + tot T (resT hT g) := by rw [h, e]
    _ = g := res_add_resT hT g

theorem res_tot {x : E} (hx : x ∈ T.domain) : res hT (tot T x) = tot T (res hT x) := by
  have h1 := res_mem hT x
  have h2 : tot T (res hT x) ∈ T.domain := resT_mem hT x
  have h3 : res hT x + tot T (tot T (res hT x)) = x := res_add_resT hT x
  have h4 : tot T (tot T (res hT x)) = x - res hT x := by
    rw [eq_sub_iff_add_eq, add_comm]; exact h3
  have h5 : tot T (tot T (res hT x)) ∈ T.domain := by
    rw [h4]; exact T.domain.sub_mem hx h1
  have e : tot T (res hT x) + tot T (tot T (tot T (res hT x))) = tot T x := by
    rw [h4, tot_sub hx h1]; abel
  rw [← e]
  exact res_eq hT h2 h5

theorem commute_res_resT : Commute (res hT) (resT hT) := by
  ext f
  change res hT (resT hT f) = resT hT (res hT f)
  rw [resT_apply hT f, res_tot hT (res_mem hT f), resT_apply]

theorem resT_mul_resT : resT hT * resT hT = res hT - res hT * res hT := by
  ext f
  change resT hT (resT hT f) = res hT f - res hT (res hT f)
  rw [resT_apply hT (resT hT f), resT_apply hT f, res_tot hT (res_mem hT f)]
  have h := res_add_resT hT (res hT f)
  rw [resT_apply] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

theorem sa_inner' {S : E →L[ℂ] E} (hS : IsSelfAdjoint S) (x y : E) :
    ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ :=
  hS.isSymmetric x y

theorem denseRange_of_isSelfAdjoint {S : E →L[ℂ] E} (hS : IsSelfAdjoint S)
    (hinj : Function.Injective S) : DenseRange S := by
  have h : S.rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq,
      Submodule.eq_bot_iff]
    intro x hx
    have hx' : S x = 0 := by simpa using hx
    exact hinj (hx'.trans (map_zero S).symm)
  have h2 := (Submodule.topologicalClosure_eq_top_iff (K := S.range)).2 h
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe] at h2
  exact h2

noncomputable def sres : E →L[ℂ] E := CFC.sqrt (res hT)

theorem sres_mul_sres : sres hT * sres hT = res hT :=
  CFC.sqrt_mul_sqrt_self (res hT) (res_nonneg hT)

theorem isSelfAdjoint_sres : IsSelfAdjoint (sres hT) :=
  IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)

theorem sres_injective : Function.Injective (sres hT) := by
  intro f g h
  apply res_injective hT
  rw [← sres_mul_sres]
  change sres hT (sres hT f) = sres hT (sres hT g)
  rw [h]

theorem denseRange_sres : DenseRange (sres hT) :=
  denseRange_of_isSelfAdjoint (isSelfAdjoint_sres hT) (sres_injective hT)

theorem denseRange_res : DenseRange (res hT) :=
  denseRange_of_isSelfAdjoint (isSelfAdjoint_res hT) (res_injective hT)

theorem commute_sres_resT : Commute (sres hT) (resT hT) :=
  (commute_res_resT hT).cfcₙ_nnreal NNReal.sqrt

theorem norm_resT_le_sres (f : E) : ‖resT hT f‖ ≤ ‖sres hT f‖ := by
  have h1 : ⟪sres hT f, sres hT f⟫_ℂ = ⟪res hT f, f⟫_ℂ := by
    rw [← sa_inner' (isSelfAdjoint_sres hT), ← sres_mul_sres]
    rfl
  have h2 := inner_res_left hT f f
  rw [← h1] at h2
  have h3 := congrArg (RCLike.re (K := ℂ)) h2
  rw [_root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h3
  have h4 : ‖resT hT f‖ ^ 2 ≤ ‖sres hT f‖ ^ 2 := by nlinarith [sq_nonneg ‖res hT f‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4

noncomputable def btr : E →L[ℂ] E :=
  LinearMap.extendOfNorm (resT hT : E →ₗ[ℂ] E) (sres hT : E →ₗ[ℂ] E)

theorem btr_sres (f : E) : btr hT (sres hT f) = resT hT f :=
  LinearMap.extendOfNorm_eq (denseRange_sres hT) ⟨1, fun x => by
    simpa using norm_resT_le_sres hT x⟩ f

theorem norm_btr_le : ‖btr hT‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_sres hT) zero_le_one fun x => by
    simpa using norm_resT_le_sres hT x

theorem isSelfAdjoint_btr : IsSelfAdjoint (btr hT) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪btr hT u, v⟫_ℂ = ⟪u, btr hT v⟫_ℂ
  refine (denseRange_sres hT).induction_on₂
    (p := fun u v => ⟪btr hT u, v⟫_ℂ = ⟪u, btr hT v⟫_ℂ) ?_ (fun x y => ?_) u v
  · exact isClosed_eq (((btr hT).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((btr hT).continuous.comp continuous_snd))
  · rw [btr_sres, btr_sres]
    calc ⟪resT hT x, sres hT y⟫_ℂ = ⟪sres hT (resT hT x), y⟫_ℂ :=
          (sa_inner' (isSelfAdjoint_sres hT) _ _).symm
      _ = ⟪resT hT (sres hT x), y⟫_ℂ := by
          rw [← mul_apply_eq_comp, (commute_sres_resT hT).eq]; rfl
      _ = ⟪sres hT x, resT hT y⟫_ℂ := sa_inner' (isSelfAdjoint_resT hT) _ _

theorem btr_comm_sres (z : E) : btr hT (sres hT z) = sres hT (btr hT z) := by
  refine (denseRange_sres hT).induction_on (p := fun z => btr hT (sres hT z) = sres hT (btr hT z))
    z ?_ (fun x => ?_)
  · exact isClosed_eq ((btr hT).continuous.comp (sres hT).continuous)
      ((sres hT).continuous.comp (btr hT).continuous)
  · rw [btr_sres, btr_sres]
    change (resT hT * sres hT) x = (sres hT * resT hT) x
    rw [(commute_sres_resT hT).eq]

theorem commute_btr_sres : Commute (btr hT) (sres hT) := by
  ext z
  exact btr_comm_sres hT z

theorem commute_btr_res : Commute (btr hT) (res hT) := by
  rw [← sres_mul_sres]
  exact (commute_btr_sres hT).mul_right (commute_btr_sres hT)

theorem btr_mul_btr : btr hT * btr hT = 1 - res hT := by
  ext z
  change btr hT (btr hT z) = z - res hT z
  refine (denseRange_res hT).induction_on (p := fun z => btr hT (btr hT z) = z - res hT z)
    z ?_ (fun x => ?_)
  · exact isClosed_eq ((btr hT).continuous.comp (btr hT).continuous)
      (continuous_id.sub (res hT).continuous)
  · have e1 : res hT x = sres hT (sres hT x) := by rw [← sres_mul_sres]; rfl
    have e2 : resT hT (sres hT x) = sres hT (resT hT x) := by
      rw [← mul_apply_eq_comp, ← (commute_sres_resT hT).eq]; rfl
    calc btr hT (btr hT (res hT x)) = btr hT (btr hT (sres hT (sres hT x))) := by rw [← e1]
      _ = resT hT (resT hT x) := by rw [btr_sres, e2, btr_sres]
      _ = res hT x - res hT (res hT x) := by
        rw [← mul_apply_eq_comp, resT_mul_resT, _root_.sub_apply,
          mul_apply_eq_comp]

end Bost.Lafforgue.Dirac
