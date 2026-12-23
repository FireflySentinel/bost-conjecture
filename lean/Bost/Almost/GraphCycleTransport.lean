module

public import Bost.Almost.GraphHodgeCycleData
public import Bost.Almost.PairRenorm

@[expose] public noncomputable section

open Set Topology Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {len : ContinuousLength G}


structure ScalarCycleBaseIso (x y : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len) where
  left : x.E.Left ≃L[ℂ] y.E.Left
  right : x.E.Right ≃L[ℂ] y.E.Right
  left_coeff a z : left (x.E.left a z)=y.E.left a (left z)
  right_coeff a z : right (x.E.right a z)=y.E.right a (right z)
  pairing z w : y.E.pairing (left z) (right w)=x.E.pairing z w
  left_group g z : left (x.cov.group.leftAction.action g z)=y.cov.group.leftAction.action g (left z)
  right_group g z : right (x.cov.group.rightAction.action g z)=y.cov.group.rightAction.action g (right z)
  left_source a z : left (x.cov.left a z)=y.cov.left a (left z)
  right_source a z : right (x.cov.right.representation a z)=y.cov.right.representation a (right z)
  left_grade z : left (x.grading.1 z)=y.grading.1 (left z)
  right_grade z : right (x.grading.2 z)=y.grading.2 (right z)

namespace ScalarCycleBaseIso

variable {x y : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len} (f : ScalarCycleBaseIso x y)

omit [IsTopologicalGroup G] in
def pullOperator : y.E.Operator→L[ℂ] x.E.Operator :=
  ((renormConjugation f.left.symm).comp (fst ℂ _ _)).prod
    ((renormConjugation f.right.symm).comp (snd ℂ _ _))

omit [IsTopologicalGroup G] in
theorem pull_left (T : y.E.Operator) (z : x.E.Left) :
    (f.pullOperator T).1 z=f.left.symm (T.1 (f.left z)) := rfl

omit [IsTopologicalGroup G] in
theorem pull_right (T : y.E.Operator) (z : x.E.Right) :
    (f.pullOperator T).2 z=f.right.symm (T.2 (f.right z)) := rfl

omit [IsTopologicalGroup G] in
theorem pull_comp (T S : y.E.Operator) :
    f.pullOperator (composeOperator T S)=composeOperator (f.pullOperator T) (f.pullOperator S) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro z
    change f.left.symm (S.1 (T.1 (f.left z)))=
      f.left.symm (S.1 (f.left (f.left.symm (T.1 (f.left z)))))
    rw [f.left.apply_symm_apply]
  · intro z
    change f.right.symm (T.2 (S.2 (f.right z)))=
      f.right.symm (T.2 (f.right (f.right.symm (S.2 (f.right z)))))
    rw [f.right.apply_symm_apply]

omit [IsTopologicalGroup G] in
theorem pull_id : f.pullOperator (operatorId y.E)=operatorId x.E := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · exact f.left.symm_apply_apply
  · exact f.right.symm_apply_apply

omit [IsTopologicalGroup G] in
theorem pull_grade : f.pullOperator y.grading=x.grading := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro z
    rw [f.pull_left,← f.left_grade,f.left.symm_apply_apply]
  · intro z
    rw [f.pull_right,← f.right_grade,f.right.symm_apply_apply]

omit [IsTopologicalGroup G] in
theorem pull_module {T : y.E.Operator} (hT : y.E.IsModuleOperator T) :
    x.E.IsModuleOperator (f.pullOperator T) := by
  refine ⟨?_,?_,?_⟩
  · intro a z
    apply f.left.injective
    rw [f.pull_left,f.left.apply_symm_apply,f.left_coeff,hT.left_linear,f.left_coeff,f.pull_left,f.left.apply_symm_apply]
  · intro a z
    apply f.right.injective
    rw [f.pull_right,f.right.apply_symm_apply,f.right_coeff,hT.right_linear,f.right_coeff,f.pull_right,f.right.apply_symm_apply]
  · intro z w
    rw [← f.pairing,← f.pairing,f.pull_left,f.pull_right,f.left.apply_symm_apply,f.right.apply_symm_apply,hT.pairing]

omit [IsTopologicalGroup G] in
theorem pull_rankOne (w : y.E.Right) (z : y.E.Left) :
    f.pullOperator (y.E.rankOne w z)=x.E.rankOne (f.right.symm w) (f.left.symm z) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro v
    apply f.left.injective
    rw [f.pull_left,f.left.apply_symm_apply,y.E.rankOne_left,x.E.rankOne_left,f.left_coeff,f.left.apply_symm_apply,
      ← f.pairing,f.right.apply_symm_apply]
  · intro v
    apply f.right.injective
    rw [f.pull_right,f.right.apply_symm_apply,y.E.rankOne_right,x.E.rankOne_right,f.right_coeff,f.right.apply_symm_apply,
      ← f.pairing,f.left.apply_symm_apply]

omit [IsTopologicalGroup G] in
theorem pull_compact {T : y.E.Operator} (hT : T ∈ y.E.compactOperators) :
    f.pullOperator T ∈ x.E.compactOperators := by
  have h : Submodule.span ℂ (Set.range fun p : y.E.Right × y.E.Left => y.E.rankOne p.1 p.2) ≤
      x.E.compactOperators.comap f.pullOperator.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v⟩,rfl⟩
    change f.pullOperator (y.E.rankOne u v) ∈ x.E.compactOperators
    rw [f.pull_rankOne]
    exact x.E.rankOne_mem_compact _ _
  exact closure_minimal h (x.E.isClosed_compactOperators.preimage f.pullOperator.continuous) hT

omit [IsTopologicalGroup G] in
theorem pull_translate (g : G) (T : y.E.Operator) :
    f.pullOperator (y.cov.group.translate g T)=x.cov.group.translate g (f.pullOperator T) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro z
    apply f.left.injective
    rw [f.pull_left,f.left.apply_symm_apply,WeightedBanachPairAction.translate_left,
      WeightedBanachPairAction.translate_left,f.left_group,f.pull_left,f.left.apply_symm_apply,f.left_group]
  · intro z
    apply f.right.injective
    rw [f.pull_right,f.right.apply_symm_apply,WeightedBanachPairAction.translate_right,
      WeightedBanachPairAction.translate_right,f.right_group,f.pull_right,f.right.apply_symm_apply,f.right_group]

variable (hx : ∀ a : ℂ, x.cov.sourceOperator a=a • operatorId x.E)
  (hy : ∀ a : ℂ, y.cov.sourceOperator a=a • operatorId y.E)

include hx hy in
omit [IsTopologicalGroup G] in
theorem pull_defects {T : y.E.Operator} (hT : y.cov.HasCompactDefects T) :
    x.cov.HasCompactDefects (f.pullOperator T) := by
  constructor
  · intro a
    rw [hx,compose_smul_left,compose_smul_right,compose_id_left,compose_id_right,sub_self]
    exact x.E.compactOperators.zero_mem
  · intro g a
    have h := hT.localizedConjugate g 1
    rw [hy,one_smul,compose_id_right] at h
    have h' := f.pull_compact h
    rw [map_sub,f.pull_translate] at h'
    rw [hx,compose_smul_right,compose_id_right]
    exact x.E.compactOperators.smul_mem a h'
  · intro a
    have h := hT.continuous_localizedConjugate 1
    simp only [hy,one_smul,compose_id_right] at h
    refine ((f.pullOperator.continuous.comp h).const_smul a).congr ?_
    intro g
    dsimp only [Pi.smul_apply,Function.comp_apply]
    rw [hx,compose_smul_right,compose_id_right,map_sub,f.pull_translate]

include hx hy in
omit [IsTopologicalGroup G] in
theorem pull_inD {T : y.E.Operator} (hT : y.InD T) :
    x.InD (f.pullOperator T) := by
  refine ⟨f.pull_module hT.module,?_,f.pull_defects hx hy hT.defects⟩
  rw [← f.pull_grade,← f.pull_comp,hT.odd,map_neg,f.pull_comp,f.pull_grade]

include hx hy in
theorem pull_inE {D J : y.E.Operator} (hJ : y.InE D J) :
    x.InE (f.pullOperator D) (f.pullOperator J) := by
  refine ⟨f.pull_inD hx hy hJ.base,?_⟩
  have h := hJ.unit.left 1
  rw [hy,one_smul,compose_id_right] at h
  have h' := f.pull_compact h
  rw [map_sub,map_add,f.pull_comp,f.pull_comp,f.pull_id] at h'
  exact scalarCompact_negligible x hx h'

include hx hy in
omit [IsTopologicalGroup G] in
theorem pull_square :
    ∀ a, composeOperator (composeOperator (f.pullOperator y.op) (f.pullOperator y.op)-operatorId x.E)
      (x.cov.sourceOperator a) ∈ x.E.compactOperators := by
  intro a
  have h := y.square 1
  rw [hy,one_smul,compose_id_right] at h
  have h' := f.pull_compact h
  rw [map_sub,f.pull_comp,f.pull_id] at h'
  rw [hx,compose_smul_right,compose_id_right]
  exact x.E.compactOperators.smul_mem a h'

omit [IsTopologicalGroup G] in
def pullCycle : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len :=
  let hD := f.pull_inD hx hy (show y.InD y.op from ⟨y.op_module,y.op_odd,y.defects⟩)
  x.withOp (f.pullOperator y.op) hD.module hD.odd hD.defects (f.pull_square hx hy)

omit [IsTopologicalGroup G] in
def pullCycleIso : (f.pullCycle hx hy).Iso y where
  left := f.left
  right := f.right
  left_coeff := f.left_coeff
  right_coeff := f.right_coeff
  pairing := f.pairing
  left_group := f.left_group
  right_group := f.right_group
  left_source := f.left_source
  right_source := f.right_source
  left_grading := f.left_grade
  right_grading := f.right_grade
  left_op z := (congrArg f.left (f.pull_left y.op z)).trans (f.left.apply_symm_apply _)
  right_op z := (congrArg f.right (f.pull_right y.op z)).trans (f.right.apply_symm_apply _)

include hx hy in
theorem compare_contraction (Dx Jx : x.E.Operator) (hDx : x.InD Dx)
    (hX : x.op=Dx+Jx) (hDxSq : composeOperator Dx Dx=0) (hJxSq : composeOperator Jx Jx=0)
    (Dy Jy : y.E.Operator) (hJy : y.InE Dy Jy)
    (hY : y.op=Dy+composeOperator Jy (composeOperator Dy Jy))
    (hEq : f.pullOperator Dy=Dx) :
    y.toKK=x.toKK := by
  let J := f.pullOperator Jy
  have hJ : x.InE Dx J := by rw [← hEq]; exact f.pull_inE hx hy hJy
  let hsq : Negligible x.cov (composeOperator Dx Dx) := hDxSq.symm ▸ negligible_zero x.cov
  let z := x.ofE Dx (composeOperator J (composeOperator Dx J)) hDx hsq (hJ.tst hDx hsq) (tst_sq hDx hsq hJ)
  have hO : z.op=f.pullOperator y.op := by
    change Dx+composeOperator J (composeOperator Dx J)=f.pullOperator y.op
    rw [hY,map_add,f.pull_comp,f.pull_comp,hEq]
  have hz : z=f.pullCycle hx hy := x.withOp_congr hO _ _ _ _ _ _ _ _
  have hp := BanachCycle.toKK_eq_of_iso (f.pullCycleIso hx hy)
  have hc := canonicalContraction_compare x hx Dx Jx hDx hX hDxSq hJxSq J hJ
  exact hp.symm.trans ((congrArg BanachCycle.toKK hz).symm.trans hc)

end ScalarCycleBaseIso
namespace Dirac

set_option backward.isDefEq.respectTransparency false

open scoped unitInterval

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (DL DR : NormalizedGraphData (E:=E) (G:=G))
    (hproper : ∀ r : ℝ, IsCompact {g : G | len g≤r})
    (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)
    (Γ : E→L[ℂ] E) (H : GraphHodgeCycleData DL DR Γ)

variable (t : I) (y : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len)
    (l : Conj E ≃L[ℂ] y.E.Left) (r : E ≃L[ℂ] y.E.Right)
    (hL : ∀ a z, y.E.left a z=a • z) (hR : ∀ a z, y.E.right a z=a • z)
    (hLS : ∀ a z, y.cov.left a z=a • z) (hRS : ∀ a z, y.cov.right.representation a z=a • z)
    (hP : ∀ z w, y.E.pairing (l z) (r w)=normalizedPairing DL DR t z w)
    (hLG : ∀ g z, l (Conj.map (DL.interpolatedOp t g) z)=y.cov.group.leftAction.action g (l z))
    (hRG : ∀ g w, r (DR.interpolatedOp t g w)=y.cov.group.rightAction.action g (r w))
    (hLΓ : ∀ z, l (Conj.map Γ z)=y.grading.1 (l z))
    (hRΓ : ∀ w, r (Γ w)=y.grading.2 (r w))

def normalizedGraphBaseIso : ScalarCycleBaseIso (H.fiber len hproper hD t) y where
  left := ((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm.trans l
  right := ((DR.toInterpolationSide len hproper).iso t).symm.trans r
  left_coeff a z := by
    change l (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm (a • z))=y.E.left a (l (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm z))
    rw [hL,map_smul,map_smul]
  right_coeff a w := by
    change r (((DR.toInterpolationSide len hproper).iso t).symm (a • w))=y.E.right a (r (((DR.toInterpolationSide len hproper).iso t).symm w))
    rw [hR,map_smul,map_smul]
  pairing z w := hP (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm z) (((DR.toInterpolationSide len hproper).iso t).symm w)
  left_group g z := by
    change l (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm ((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t (Conj.map (DL.interpolatedOp t g) (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm z)))) = _
    exact congrArg l (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm_apply_apply _)|>.trans (hLG g _)
  right_group g w := by
    change r (((DR.toInterpolationSide len hproper).iso t).symm ((DR.toInterpolationSide len hproper).iso t (DR.interpolatedOp t g (((DR.toInterpolationSide len hproper).iso t).symm w)))) = _
    exact congrArg r (((DR.toInterpolationSide len hproper).iso t).symm_apply_apply _)|>.trans (hRG g _)
  left_source a z := by
    change l (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm (a • z))=y.cov.left a (l (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm z))
    rw [hLS,map_smul,map_smul]
  right_source a w := by
    change r (((DR.toInterpolationSide len hproper).iso t).symm (a • w))=y.cov.right.representation a (r (((DR.toInterpolationSide len hproper).iso t).symm w))
    rw [hRS,map_smul,map_smul]
  left_grade z := by
    change l (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm ((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).operatorAt t (Conj.map Γ) z)) = _
    rw [InterpolationSide.operatorAt_apply,((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm_apply_apply,hLΓ]
    rfl
  right_grade w := by
    change r (((DR.toInterpolationSide len hproper).iso t).symm ((DR.toInterpolationSide len hproper).operatorAt t Γ w)) = _
    rw [InterpolationSide.operatorAt_apply,((DR.toInterpolationSide len hproper).iso t).symm_apply_apply,hRΓ]
    rfl

local notation "f" => normalizedGraphBaseIso DL DR hproper hD Γ H t y l r hL hR hLS hRS hP hLG hRG hLΓ hRΓ

theorem normalizedGraph_sepLeft (z : (H.fiber len hproper hD t).E.Left)
    (hz : ∀ w : (H.fiber len hproper hD t).E.Right,(H.fiber len hproper hD t).E.pairing z w=0) : z=0 := by
  let PL := DL.K+DL.W*(1-DL.K)
  let PR := DR.K+DR.W*(1-DR.K)
  let q := hilbertPairWeight PL PR t
  have hq := hilbertPairWeight_nonneg PL PR DL.graphWeight_nonneg DR.graphWeight_nonneg H.commute_weight t
  have hI := hilbertPairWeight_injective PL PR DL.graphWeight_nonneg DR.graphWeight_nonneg
    DL.graphWeight_injective DR.graphWeight_injective t
  apply ((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm.injective
  rw [map_zero]
  apply weightedHilbertPair_sepLeft q (hilbertPairWeight_norm PL PR t) (IsSelfAdjoint.of_nonneg hq) hI
  intro w
  have he := hz ((DR.toInterpolationSide len hproper).iso t w)
  change normalizedPairing DL DR t (((InterpolationSide.conjugate (NormalizedGraphData.toInterpolationSide DL len hproper)).iso t).symm z) (((DR.toInterpolationSide len hproper).iso t).symm ((DR.toInterpolationSide len hproper).iso t w))=0 at he
  rw [((DR.toInterpolationSide len hproper).iso t).symm_apply_apply] at he
  exact he

theorem normalizedGraphBaseIso_pull_right (A B : E→L[ℂ] E) (Dy : y.E.Operator)
    (hDy : y.E.IsModuleOperator Dy)
    (hAB : star A*hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t=
      hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t*B)
    (hB : ∀ w, r (B w)=Dy.2 (r w)) :
    (f).pullOperator Dy=normalizedFiberOperator DL DR len hproper hD A B t := by
  let T := (f).pullOperator Dy
  let S := normalizedFiberOperator DL DR len hproper hD A B t
  have hS : (H.fiber len hproper hD t).E.IsModuleOperator S := normalizedFiberOperator_apply_module DL DR len hproper hD A B t hAB
  have hT : (H.fiber len hproper hD t).E.IsModuleOperator T := (f).pull_module hDy
  have hr : T.2=S.2 := by
    apply ContinuousLinearMap.ext
    intro w
    apply (f).right.injective
    change (f).right (((f).pullOperator Dy).2 w)=(f).right (S.2 w)
    rw [(f).pull_right,(f).right.apply_symm_apply]
    change Dy.2 (r (((DR.toInterpolationSide len hproper).iso t).symm w))=r (((DR.toInterpolationSide len hproper).iso t).symm ((DR.toInterpolationSide len hproper).operatorAt t B w))
    rw [InterpolationSide.operatorAt_apply,((DR.toInterpolationSide len hproper).iso t).symm_apply_apply,hB]
  apply Prod.ext _ hr
  apply ContinuousLinearMap.ext
  intro z
  apply sub_eq_zero.mp
  apply normalizedGraph_sepLeft DL DR hproper hD Γ H t
  intro w
  rw [map_sub,sub_apply,hT.pairing,hS.pairing,hr,sub_self]

include H hP in
omit [IsTopologicalGroup G] in
theorem normalizedGraphTarget_sepLeft (z : y.E.Left) (hz : ∀ w : y.E.Right,y.E.pairing z w=0) : z=0 := by
  obtain ⟨v,rfl⟩ := l.surjective z
  let PL := DL.K+DL.W*(1-DL.K)
  let PR := DR.K+DR.W*(1-DR.K)
  let q := hilbertPairWeight PL PR t
  have hq := hilbertPairWeight_nonneg PL PR DL.graphWeight_nonneg DR.graphWeight_nonneg H.commute_weight t
  have hI := hilbertPairWeight_injective PL PR DL.graphWeight_nonneg DR.graphWeight_nonneg
    DL.graphWeight_injective DR.graphWeight_injective t
  have hv : v=0 := by
    apply weightedHilbertPair_sepLeft q (hilbertPairWeight_norm PL PR t) (IsSelfAdjoint.of_nonneg hq) hI
    intro w
    exact (hP v w).symm.trans (hz (r w))
  rw [hv,map_zero]

include hD H hP hRG in
omit [IsTopologicalGroup G] in
theorem normalizedGraphBaseIso_groupLeft (g : G) (z : Conj E) :
    l (Conj.map (DL.interpolatedOp t g) z)=y.cov.group.leftAction.action g (l z) := by
  apply sub_eq_zero.mp
  apply normalizedGraphTarget_sepLeft DL DR Γ H t y l r hP
  intro w
  obtain ⟨u,rfl⟩ := r.surjective w
  let v := DR.interpolationAction t g⁻¹ u
  have hv : DR.interpolationAction t g v=u := by
    change (DR.interpolationAction t g*DR.interpolationAction t g⁻¹) u=u
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  change DR.interpolatedOp t g v=u at hv
  rw [← hv,map_sub,sub_apply,hP]
  have h := normalizedPairing_action DL DR hD t g z v
  change normalizedPairing DL DR t (Conj.map (DL.interpolatedOp t g) z) (DR.interpolatedOp t g v)=
    normalizedPairing DL DR t z v at h
  rw [h,← hP]
  have hy := y.cov.group.pairing_compatible g (l z) (r v)
  change y.E.pairing (y.cov.group.leftAction.action g (l z)) (y.cov.group.rightAction.action g (r v))=
    y.E.pairing (l z) (r v) at hy
  rw [← hRG] at hy
  rw [hy,sub_self]

include H hP hRΓ in
omit [IsTopologicalGroup G] in
theorem normalizedGraphBaseIso_gradeLeft (z : Conj E) :
    l (Conj.map Γ z)=y.grading.1 (l z) := by
  apply sub_eq_zero.mp
  apply normalizedGraphTarget_sepLeft DL DR Γ H t y l r hP
  intro w
  obtain ⟨v,rfl⟩ := r.surjective w
  rw [map_sub,sub_apply,hP,y.grading_module.pairing,← hRΓ,hP]
  have he : normalizedPairing DL DR t (Conj.map Γ z) v=normalizedPairing DL DR t z (Γ v) := by
    simp only [normalizedPairing,weightedHilbertPairing_apply,Conj.ofConj_map]
    rw [← Γ.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,← mul_apply_eq_comp,H.grading_pair t]
    rfl
  rw [he,sub_self]

include hP hRG hRΓ hL hR hLS hRS in
def normalizedGraphBaseIso_of_right : ScalarCycleBaseIso (H.fiber len hproper hD t) y :=
  normalizedGraphBaseIso DL DR hproper hD Γ H t y l r hL hR hLS hRS hP
    (normalizedGraphBaseIso_groupLeft DL DR hD Γ H t y l r hP hRG) hRG
    (normalizedGraphBaseIso_gradeLeft DL DR Γ H t y l r hP hRΓ) hRΓ

end Dirac

end Bost.Lafforgue
