module

public import Bost.KK.Existence.ComplexCycle
public import Mathlib.Analysis.Normed.Operator.Banach
public import Bost.Analytic.HilbertModuleMixedCompact
public import Bost.KK.RealCStar.Adjointable

@[expose] public noncomputable section

namespace Bost.KK.Existence.ComplexModule

open Complex Analytic ContinuousLinearMap

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B]
  [StarModule ℝ B] {B' : Type*} [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  (R : RealForm B B') (M : HilbertModule ℝ B)


def realEmbedCLM : M.V →L[ℝ] (module R M).V :=
  ⟨realEmbed R M,continuous_realEmbed R M⟩

def pairEmbed : M.V × M.V →L[ℝ] (module R M).V :=
  (realEmbedCLM R M).comp (ContinuousLinearMap.fst ℝ M.V M.V) +
    ((I • ((1 : (module R M).V →L[ℂ] (module R M).V))).restrictScalars ℝ).comp
      ((realEmbedCLM R M).comp (ContinuousLinearMap.snd ℝ M.V M.V))

omit [StarModule ℝ B] in
theorem pairEmbed_apply (z : M.V × M.V) : pairEmbed R M z=embed R M (Cx.mk z.1 z.2) :=
  (embed_mk R M z.1 z.2).symm

omit [StarModule ℝ B] in
theorem norm_le_pairEmbed (z : M.V × M.V) : ‖z‖ ≤ ‖pairEmbed R M z‖ := by
  rw [Prod.norm_def,pairEmbed_apply,max_le_iff]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_embed_sq]
    exact norm_fst_sq_le R M (Cx.mk z.1 z.2)
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_embed_sq]
    exact norm_snd_sq_le R M (Cx.mk z.1 z.2)

omit [StarModule ℝ B] in
theorem pairEmbed_antiLipschitz : AntilipschitzWith 1 (pairEmbed R M) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
  exact norm_le_pairEmbed R M (x-y)

omit [StarModule ℝ B] in
theorem pairEmbed_surjective : Function.Surjective (pairEmbed R M) := by
  have hc : IsClosed (Set.range (pairEmbed R M)) :=
    (pairEmbed_antiLipschitz R M).isClosed_range (pairEmbed R M).uniformContinuous
  have hD : DenseRange (pairEmbed R M) := by
    intro v
    apply closure_mono _ (denseRange_embed R M v)
    rintro _ ⟨z,rfl⟩
    exact ⟨(Cx.fst z,Cx.snd z),pairEmbed_apply R M _⟩
  intro v
  have hv := hD v
  rw [hc.closure_eq] at hv
  exact hv

def coordinates : (module R M).V ≃L[ℝ] M.V × M.V :=
  (ContinuousLinearEquiv.ofBijective (pairEmbed R M) (LinearMap.ker_eq_bot.mpr (pairEmbed_antiLipschitz R M).injective)
    (LinearMap.range_eq_top.mpr (pairEmbed_surjective R M))).symm

omit [StarModule ℝ B] in
theorem coordinates_pairEmbed (z : M.V × M.V) : coordinates R M (pairEmbed R M z)=z :=
  (coordinates R M).apply_symm_apply z

omit [StarModule ℝ B] in
theorem pairEmbed_coordinates (v : (module R M).V) : pairEmbed R M (coordinates R M v)=v :=
  (coordinates R M).symm_apply_apply v

def reCLM : (module R M).V →L[ℝ] M.V :=
  (ContinuousLinearMap.fst ℝ M.V M.V).comp (coordinates R M).toContinuousLinearMap

def imCLM : (module R M).V →L[ℝ] M.V :=
  (ContinuousLinearMap.snd ℝ M.V M.V).comp (coordinates R M).toContinuousLinearMap

omit [StarModule ℝ B] in
theorem re_embed (z : Cx M.V) : reCLM R M (embed R M z)=Cx.fst z := by
  have h : pairEmbed R M (Cx.fst z,Cx.snd z)=embed R M z := pairEmbed_apply R M _
  rw [← h]
  exact congrArg Prod.fst (coordinates_pairEmbed R M _)

omit [StarModule ℝ B] in
theorem im_embed (z : Cx M.V) : imCLM R M (embed R M z)=Cx.snd z := by
  have h : pairEmbed R M (Cx.fst z,Cx.snd z)=embed R M z := pairEmbed_apply R M _
  rw [← h]
  exact congrArg Prod.snd (coordinates_pairEmbed R M _)

omit [StarModule ℝ B] in
theorem re_realEmbed (x : M.V) : reCLM R M (realEmbed R M x)=x := re_embed R M (Cx.mk x 0)
omit [StarModule ℝ B] in
theorem im_realEmbed (x : M.V) : imCLM R M (realEmbed R M x)=0 := im_embed R M (Cx.mk x 0)

omit [StarModule ℝ B] in
theorem embed_coordinates (v : (module R M).V) :
    embed R M (Cx.mk (reCLM R M v) (imCLM R M v))=v :=
  (pairEmbed_apply R M (coordinates R M v)).symm.trans (pairEmbed_coordinates R M v)

omit [StarModule ℝ B] in
theorem re_inner_realEmbed_left (v : (module R M).V) (x : M.V) :
    R.re ((module R M).inner v (realEmbed R M x))=M.inner (reCLM R M v) x := by
  rw [← embed_coordinates R M v,realEmbed_apply,inner_embed,re_pairFun,Cx.fst_mk,Cx.fst_mk,Cx.snd_mk,Cx.snd_mk,
    M.inner_zero_right,add_zero,re_embed,Cx.fst_mk]

omit [StarModule ℝ B] in
theorem re_inner_realEmbed_right (v : (module R M).V) (x : M.V) :
    R.re ((module R M).inner (realEmbed R M x) v)=M.inner x (reCLM R M v) := by
  rw [← (module R M).inner_star, R.re_star,re_inner_realEmbed_left,M.inner_star]

variable (N : HilbertModule ℝ B)

def reOperator (T : (module R M).V →L[ℂ] (module R N).V) : M.V →L[ℝ] N.V :=
  (reCLM R N).comp ((T.restrictScalars ℝ).comp (realEmbedCLM R M))

omit [StarModule ℝ B] in
theorem reOperator_apply (T : (module R M).V →L[ℂ] (module R N).V) (x : M.V) :
    reOperator R M N T x = reCLM R N (T (realEmbed R M x)) := rfl

omit [StarModule ℝ B] in
theorem reOperator_complexify (T : M.V →L[ℝ] M.V) :
    reOperator R M M (complexify R M T)=T := by
  ext x
  rw [reOperator_apply,complexify_realEmbed,re_realEmbed]

omit [StarModule ℝ B] in
theorem reOperator_comp_complexify (T : (module R M).V →L[ℂ] (module R N).V) (S : M.V →L[ℝ] M.V) :
    reOperator R M N (T.comp (complexify R M S)) = (reOperator R M N T).comp S := by
  ext x
  rw [reOperator_apply,comp_apply,complexify_realEmbed,comp_apply,reOperator_apply]

omit [StarModule ℝ B] in
theorem reOperator_comp_left (T : (module R M).V →L[ℂ] (module R N).V) (S : N.V →L[ℝ] N.V) :
    reOperator R M N ((complexify R N S).comp T)=S.comp (reOperator R M N T) := by
  ext x
  rw [reOperator_apply,comp_apply,comp_apply,reOperator_apply]
  let v := T (realEmbed R M x)
  change reCLM R N (complexify R N S v)=S (reCLM R N v)
  rw [← embed_coordinates R N v,complexify_embed,re_embed,fst_opFun,Cx.fst_mk,re_embed,Cx.fst_mk]

def reOperatorL : ((module R M).V →L[ℂ] (module R N).V) →L[ℝ] (M.V →L[ℝ] N.V) :=
  ({ toFun := reOperator R M N
     map_add' T S := by ext x; simp [reOperator_apply]
     map_smul' a T := by
       ext x
       change reCLM R N (a • T (realEmbed R M x))=a • reCLM R N (T (realEmbed R M x))
       rw [map_smul] } : _ →ₗ[ℝ] _).mkContinuous (‖reCLM R N‖ * ‖realEmbedCLM R M‖) (fun T => by
    calc ‖reOperator R M N T‖ ≤ ‖reCLM R N‖*‖(T.restrictScalars ℝ).comp (realEmbedCLM R M)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖reCLM R N‖*(‖T‖*‖realEmbedCLM R M‖) := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = _ := by ring)

omit [StarModule ℝ B] in
theorem reOperator_isAdjoint {T S : (module R M).V →L[ℂ] (module R M).V}
    (h : (module R M).IsAdjoint T S) : M.IsAdjoint (reOperator R M M T) (reOperator R M M S) := by
  intro x y
  rw [reOperator_apply,reOperator_apply,← re_inner_realEmbed_left,← re_inner_realEmbed_right,h]

def reAdjointable (T : (module R M).adjointable) : M.adjointable :=
  ⟨reOperator R M M T.val,reOperator R M M (star T).val,reOperator_isAdjoint R M ((module R M).isAdjoint_star T)⟩

omit [StarModule ℝ B] in
theorem reOperator_mixedRankOne (x : (module R N).V) (y : (module R M).V) :
    reOperator R M N ((module R M).mixedRankOne (module R N) x y)=
      M.mixedRankOne N (reCLM R N x) (reCLM R M y)+M.mixedRankOne N (imCLM R N x) (imCLM R M y) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [reOperator_apply,HilbertModule.mixedRankOne_apply,add_apply,
    HilbertModule.mixedRankOne_apply,HilbertModule.mixedRankOne_apply]
  let xr := reCLM R N x
  let xi := imCLM R N x
  let yr := reCLM R M y
  let yi := imCLM R M y
  change reCLM R N ((module R N).right ((module R M).inner y (realEmbed R M z)) x)=
    N.right (M.inner yr z) xr+N.right (M.inner yi z) xi
  rw [← embed_coordinates R M y,realEmbed_apply,inner_embed,← embed_coordinates R N x,right_embed,re_embed,
    fst_rightFun,re_pairFun,im_pairFun]
  simp only [Cx.fst_mk,Cx.snd_mk,M.inner_zero_right,add_zero,zero_sub,map_neg,neg_apply,sub_neg_eq_add]
  rfl

omit [StarModule ℝ B] in
theorem reOperator_mem_mixedCompact {T : (module R M).V →L[ℂ] (module R N).V}
    (hT : T ∈ (module R M).mixedCompactOperators (module R N)) : reOperator R M N T ∈ M.mixedCompactOperators N := by
  let K := M.mixedCompactOperators N
  let S := Submodule.span ℂ (Set.range fun p : (module R N).V × (module R M).V =>
    (module R M).mixedRankOne (module R N) p.1 p.2)
  have hS : ∀ T ∈ S, ∀ c : ℂ, reOperator R M N (c • T) ∈ K := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨⟨x,y⟩,rfl⟩ := hT
      intro c
      have he : c • (module R M).mixedRankOne (module R N) x y =
          (module R M).mixedRankOne (module R N) (c • x) y := by
        ext z
        rw [smul_apply,HilbertModule.mixedRankOne_apply,HilbertModule.mixedRankOne_apply,map_smul]
      rw [he,reOperator_mixedRankOne]
      exact K.add_mem (M.mixedRankOne_mem_compact N _ _) (M.mixedRankOne_mem_compact N _ _)
    | zero =>
      intro c
      rw [smul_zero,show reOperator R M N 0=0 from map_zero (reOperatorL R M N)]
      exact K.zero_mem
    | add T S hT hS ihT ihS =>
      intro c
      rw [smul_add,show reOperator R M N (c • T+c • S)=reOperator R M N (c • T)+reOperator R M N (c • S) from
        map_add (reOperatorL R M N) _ _]
      exact K.add_mem (ihT c) (ihS c)
    | smul a T hT ih =>
      intro c
      rw [smul_smul]
      exact ih (c*a)
  have hClosed : IsClosed {T : (module R M).V →L[ℂ] (module R N).V | reOperator R M N T ∈ K} :=
    (Submodule.isClosed_topologicalClosure _).preimage (reOperatorL R M N).continuous
  have hspan : (S : Set ((module R M).V →L[ℂ] (module R N).V)) ⊆
      {T | reOperator R M N T ∈ K} := by
    intro T hT
    change reOperator R M N T ∈ K
    simpa only [one_smul] using hS T hT 1
  exact closure_minimal hspan hClosed hT

omit [StarModule ℝ B] in
theorem reOperator_mem_compact {T : (module R M).V →L[ℂ] (module R M).V}
    (hT : T ∈ (module R M).compactOperators) : reOperator R M M T ∈ M.compactOperators := by
  have h₁ : (module R M).compactOperators=(module R M).mixedCompactOperators (module R M) := by rfl
  have h₂ : M.compactOperators=M.mixedCompactOperators M := by rfl
  rw [h₂]
  exact reOperator_mem_mixedCompact R M M (h₁ ▸ hT)

theorem reAdjointable_star (T : (module R M).adjointable) :
    star (reAdjointable R M T)=reAdjointable R M (star T) := by
  apply Subtype.ext
  exact (M.isAdjoint_star (reAdjointable R M T)).unique (reOperator_isAdjoint R M ((module R M).isAdjoint_star T))

theorem reAdjointable_pos [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
    [Fact (Statement.IsCStar ℝ B)] [PartialOrder (module R M).adjointable] [StarOrderedRing (module R M).adjointable]
    (T : (module R M).adjointable) (hT : 0 ≤ T) : RealCStar.IsPos (reAdjointable R M T) := by
  have hs : IsSelfAdjoint (reAdjointable R M T) := by
    rw [IsSelfAdjoint,reAdjointable_star,hT.isSelfAdjoint.star_eq]
  apply (RealCStar.adjointable_isPos_iff_inner M _ hs).2
  intro x
  change RealCStar.IsPos (M.inner x (reCLM R M (T.val (realEmbed R M x))))
  rw [← re_inner_realEmbed_right R M]
  let p := (module R M).inner (realEmbed R M x) (T.val (realEmbed R M x))
  have hp : 0 ≤ p := by
    obtain ⟨s,hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
    dsimp only [p]
    rw [hs]
    change 0 ≤ (module R M).inner (realEmbed R M x) ((star s).val (s.val (realEmbed R M x)))
    rw [← (module R M).isAdjoint_star s]
    obtain ⟨a,ha⟩ := (module R M).inner_positive (s.val (realEmbed R M x))
    rw [ha]
    exact star_mul_self_nonneg _
  have hpr : 0 ≤ R.ι (R.re p) := by
    rw [ι_re_eq R]
    exact smul_nonneg (by norm_num : 0 ≤ (2⁻¹:ℝ)) (add_nonneg hp (R.conj_nonneg hp))
  obtain ⟨a,ha⟩ := R.exists_eq_ι_star_mul_self hpr (R.conj_ι _)
  exact ⟨a,R.ι_injective ha⟩

def reAdjointableL : (module R M).adjointable →L[ℝ] M.adjointable where
  toFun := reAdjointable R M
  map_add' T S := Subtype.ext (map_add (reOperatorL R M M) T.val S.val)
  map_smul' r T := Subtype.ext (map_smul (reOperatorL R M M) r T.val)
  cont := ((reOperatorL R M M).continuous.comp continuous_subtype_val).subtype_mk _

theorem reAdjointable_complexify (S : M.adjointable) : reAdjointable R M (complexifyAdj R M S)=S :=
  Subtype.ext (reOperator_complexify R M S.val)

theorem reAdjointable_one : reAdjointable R M 1=1 := by
  rw [← complexifyAdj_one R M,reAdjointable_complexify]

theorem reAdjointable_mul_right (T : (module R M).adjointable) (S : M.adjointable) :
    reAdjointable R M (T*complexifyAdj R M S)=reAdjointable R M T*S :=
  Subtype.ext (reOperator_comp_complexify R M M T.val S.val)

theorem reAdjointable_mul_left (S : M.adjointable) (T : (module R M).adjointable) :
    reAdjointable R M (complexifyAdj R M S*T)=S*reAdjointable R M T :=
  Subtype.ext (reOperator_comp_left R M M T.val S.val)

theorem reAdjointable_mem_compact {T : (module R M).adjointable}
    (hT : T.val ∈ (module R M).compactOperators) : (reAdjointable R M T).val ∈ M.compactOperators :=
  reOperator_mem_compact R M hT

section Equivariant

variable {G : Type*} [Group G] {β : IsometricAction ℝ G B} [β.PreservesStar]
  (E : EquivariantHilbertModule β)

open ComplexCycle

omit [StarModule ℝ B] in
theorem reOperator_translate (g : G) (T : (module R E.hilbert).V →L[ℂ] (module R E.hilbert).V) :
    reOperator R E.hilbert E.hilbert ((equivariant R E).translateMap g T)=E.translateMap g (reOperator R E.hilbert E.hilbert T) := by
  have he : (equivariant R E).translateMap g T =
      (actC R E g).comp (T.comp (actC R E g⁻¹)) := ContinuousLinearMap.ext fun x => rfl
  have he' : E.translateMap g (reOperator R E.hilbert E.hilbert T)=
      (actCLM E g).comp ((reOperator R E.hilbert E.hilbert T).comp (actCLM E g⁻¹)) :=
    ContinuousLinearMap.ext fun x => rfl
  rw [he,he',actC,actC,reOperator_comp_left,reOperator_comp_complexify]

theorem reAdjointable_translate (g : G) (T : (module R E.hilbert).adjointable) :
    reAdjointable R E.hilbert ((equivariant R E).translate g T)=E.translate g (reAdjointable R E.hilbert T) :=
  Subtype.ext (reOperator_translate R E g T.val)

end Equivariant

end Bost.KK.Existence.ComplexModule
