module

public import Bost.Criterion.Haar.RealificationAssemblyNatural
public import Bost.Criterion.Haar.AssemblySeparable
public import Bost.Criterion.Haar.Assembly
public import Bost.Criterion.Haar.Lift
public import Bost.Criterion.Naturality
public import Bost.KK.Realify.Adjunction
public import Bost.KK.Complexify.FunctionForms
public import Bost.KK.Complexify.InducedComparison
public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.Analytic.IdempotentKZero
public import Bost.Analytic.NonUnitalKFunctoriality


@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.TopK.map Bost.Analytic.scalarQuotient

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open KK KK.Existence Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

attribute [local instance] Top.group realifyActionContinuous

variable [BottData ℝ] [NeZero (BottData.d ℝ)] [NeZero (BottData.c ℝ)]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

variable (K : KScalarComparison.{max u v})

def scalarForm : RealForm ℝ ℂ where
  ι :=
    { toFun := Complex.ofReal
      map_smul' := fun r x => by
        change ((r * x : ℝ) : ℂ) = r • (x : ℂ)
        rw [Complex.ofReal_mul, Complex.real_smul]
      map_zero' := Complex.ofReal_zero
      map_add' := Complex.ofReal_add
      map_mul' := Complex.ofReal_mul
      map_star' := fun x => (Complex.conj_ofReal x).symm }
  norm_ι := Complex.norm_real
  re := Complex.reCLM
  im := Complex.imCLM
  re_ι := Complex.ofReal_re
  im_ι := Complex.ofReal_im
  re_I b := by
    change (Complex.I * (b : ℂ)).re = 0
    simp
  im_I b := by
    change (Complex.I * (b : ℂ)).im = b
    simp
  decompose x := by
    change (x.re : ℂ) + Complex.I * (x.im : ℂ) = x
    rw [mul_comm]
    exact Complex.re_add_im x
  norm_conj x := by
    change ‖(x.re : ℂ) + Complex.I * ((-x.im : ℝ) : ℂ)‖ = ‖x‖
    have h : (x.re : ℂ) + Complex.I * ((-x.im : ℝ) : ℂ) = (starRingEnd ℂ) x := by
      apply Complex.ext <;> simp
    rw [h, Complex.norm_conj]

section Space

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

local instance spaceRealContinuous (Y : CocompactSubspace G S) :
    (spaceObj ℝ Y).alg.action.StronglyContinuous := (spaceObj ℝ Y).continuous

local instance spaceComplexContinuous (Y : CocompactSubspace G S) :
    (spaceObj ℂ Y).alg.action.StronglyContinuous := (spaceObj ℂ Y).continuous

def spaceForm (Y : CocompactSubspace G S) :
    RealForm (spaceObj ℝ Y).alg.carrier (spaceObj ℂ Y).alg.carrier :=
  KK.Complexify.c0RealForm scalarForm

omit [MeasurableSpace G] [BorelSpace G] [BottData ℝ] [NeZero (BottData.d ℝ)]
    [NeZero (BottData.c ℝ)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    [T2Space G] [SecondCountableTopology G] in
theorem spaceForm_compat (Y : CocompactSubspace G S) :
    KK.Complexify.IsCompat (KK.Complexify.asData (spaceForm Y)) (spaceObj ℝ Y).alg.action (spaceObj ℂ Y).alg.action :=
  fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

def spaceHom (Y : CocompactSubspace G S) :
    EquivHom (spaceObj ℝ Y) (Realify.obj (spaceObj ℂ Y)) :=
  (Realify.unit (spaceObj ℝ Y)).comp (Realify.hom (KK.Complexify.formMap
    (KK.Complexify.form (spaceObj ℝ Y)) (spaceForm Y) (KK.Complexify.compat (spaceObj ℝ Y))
    (spaceForm_compat Y)))

omit [MeasurableSpace G] [BorelSpace G] [BottData ℝ] [NeZero (BottData.d ℝ)]
    [NeZero (BottData.c ℝ)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    [T2Space G] [SecondCountableTopology G] in
theorem spaceHom_apply (Y : CocompactSubspace G S) (x : (spaceObj ℝ Y).alg.carrier) :
    (spaceHom Y).toHom x = (spaceForm Y).ι x :=
  KK.Complexify.formMap_ι (KK.Complexify.form (spaceObj ℝ Y)) (spaceForm Y)
    (KK.Complexify.compat (spaceObj ℝ Y)) (spaceForm_compat Y) x

def spaceClass (Y : CocompactSubspace G S) {A : Obj.{u} ℂ G} (a : spaceObj ℂ Y ⟶ A) :
    spaceObj ℝ Y ⟶ Realify.obj A :=
  ofHom (spaceHom Y) ≫ Realify.classMap a

omit [MeasurableSpace G] [BorelSpace G] [BottData ℝ] [NeZero (BottData.d ℝ)]
    [NeZero (BottData.c ℝ)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem spaceClass_surjective (Y : CocompactSubspace G S) (A : Obj.{u} ℂ G) :
    Function.Surjective (spaceClass Y (A := A)) := by
  intro b
  let X : Obj.{u} ℝ G := spaceObj ℝ Y
  let i := KK.Complexify.formMap (KK.Complexify.form X) (spaceForm Y) (KK.Complexify.compat X)
    (spaceForm_compat Y)
  let j := KK.Complexify.formMap (spaceForm Y) (KK.Complexify.form X) (spaceForm_compat Y)
    (KK.Complexify.compat X)
  have hij : ofHom i ≫ ofHom j = 𝟙 (KK.Complexify.obj X) := by
    rw [← ofHom_comp, show i.comp j = EquivHom.id _ from KK.Complexify.formMap_inverse
      (KK.Complexify.form X) (spaceForm Y) (KK.Complexify.compat X) (spaceForm_compat Y), ofHom_id]
  have hu : (Realify.unit X).comp (Realify.hom i) = spaceHom Y := rfl
  refine ⟨ofHom j ≫ (Realify.homEquiv X A).symm b, ?_⟩
  change ofHom (spaceHom Y) ≫ Realify.classMap (ofHom j ≫ (Realify.homEquiv X A).symm b) = b
  rw [← hu, ofHom_comp, ← Realify.classMap_ofHom, Category.assoc, ← Realify.classMap_comp,
    ← Category.assoc (ofHom i), hij, Category.id_comp]
  exact (Realify.homEquiv X A).apply_symm_apply b

omit [MeasurableSpace G] [BorelSpace G] [BottData ℝ] [NeZero (BottData.d ℝ)]
    [NeZero (BottData.c ℝ)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem spaceClass_restrict {Y W : CocompactSubspace G S} (h : Y ≤ W) {A : Obj.{u} ℂ G}
    (a : spaceObj ℂ Y ⟶ A) :
    ofHom (restrict (𝕜 := ℝ) h) ≫ spaceClass Y a =
      spaceClass W (ofHom (restrict (𝕜 := ℂ) h) ≫ a) := by
  have he : (restrict (𝕜 := ℝ) h).comp (spaceHom Y) =
      (spaceHom W).comp (Realify.hom (restrict (𝕜 := ℂ) h)) := by
    apply EquivHom.ext
    intro f
    change (spaceHom Y).toHom ((restrict (𝕜 := ℝ) h).toHom f) =
      (restrict (𝕜 := ℂ) h).toHom ((spaceHom W).toHom f)
    rw [spaceHom_apply, spaceHom_apply]
    exact ZeroAtInftyContinuousMap.ext fun _ => rfl
  simp only [spaceClass]
  rw [Realify.classMap_comp, Realify.classMap_ofHom, ← Category.assoc, ← Category.assoc,
    ← ofHom_comp, ← ofHom_comp, he]

variable [ProperSMul G S]

theorem crossedComparisonK_point (Y : CocompactSubspace G S) :
    crossedComparisonK μ K (spaceObj ℂ Y)
        (liftK μ 0 (ofHom (spaceHom Y)) (cutoff μ ℝ Y)) =
      cutoff μ ℂ Y := by
  refine (Y.exists_cutoff μ).elim fun c => ?_
  have hr : cutoff μ ℝ Y = idealIdempotentKZero (𝕜 := ℝ) (c.projection ℝ (-1 / 2))
      (c.projection_idempotent ℝ (-1 / 2)) :=
    CocompactSubspace.cutoffClass_eq ℝ Y c (-1 / 2)
  have hc : cutoff μ ℂ Y = idealIdempotentKZero (𝕜 := ℂ) (c.projection ℂ (-1 / 2))
      (c.projection_idempotent ℂ (-1 / 2)) :=
    CocompactSubspace.cutoffClass_eq ℂ Y c (-1 / 2)
  have he : crossedForget μ (spaceObj ℂ Y)
      (crossed μ (spaceHom Y) (c.projection ℝ (-1 / 2))) = c.projection ℂ (-1 / 2) := by
    apply HaarCrossedProduct.ext
    have h₁ := HaarCrossedProduct.coe_mapCoefficients (μ := μ) (α := (spaceObj ℝ Y).alg.action)
      (β := (Realify.obj (spaceObj ℂ Y)).alg.action)
      (spaceHom Y).toHom.toNonUnitalAlgHom (continuous (spaceHom Y))
      (spaceHom Y).equivariant (c.projection ℝ (-1 / 2))
    have h₂ := HaarCrossedProduct.coe_ofIntegrable
      (α := zeroAtInftyAction (𝕜 := ℝ) (G := G) (X := Y) (A := ℝ))
      (c.coefficient ℝ (-1 / 2)) (c.integrable_coefficient ℝ (-1 / 2))
    have h₃ := HaarCrossedProduct.coe_ofIntegrable
      (α := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ))
      (c.coefficient ℂ (-1 / 2)) (c.integrable_coefficient ℂ (-1 / 2))
    filter_upwards [h₁, h₂, h₃] with g hg₁ hg₂ hg₃
    refine hg₁.trans (Eq.trans ?_ hg₃.symm)
    refine (congrArg (spaceHom Y).toHom hg₂).trans ?_
    exact (spaceHom_apply Y _).trans (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  have hidem (p q : GAlgebra.Crossed μ (spaceObj ℂ Y).alg) (hp : p * p = p) (hq : q * q = q)
      (h : p = q) : idealIdempotentKZero (𝕜 := ℂ) p hp = idealIdempotentKZero (𝕜 := ℂ) q hq := by
    subst h
    rfl
  have e₁ := DFunLike.congr_fun (liftK_ofHom μ 0 (spaceHom Y)) (cutoff μ ℝ Y)
  have e₂ := congrArg (nonUnitalKComparisonMap (crossed μ (spaceHom Y))
    (continuous_crossed μ (spaceHom Y)) 0) hr
  have e₃ := e₁.trans e₂
  refine (congrArg (crossedComparisonK μ K (spaceObj ℂ Y)) e₃).trans ?_
  refine Eq.trans ?_ hc.symm
  refine (congrArg (fun z => K.equiv _ (nonUnitalKComparisonMap (crossedForget μ (spaceObj ℂ Y))
    (continuous_crossedForget μ (spaceObj ℂ Y)) 0 z))
    (map_idealIdempotentKZero (crossed μ (spaceHom Y)) (continuous_crossed μ (spaceHom Y)) _ _)).trans ?_
  refine (congrArg (K.equiv _) (map_idealIdempotentKZero (crossedForget μ (spaceObj ℂ Y))
    (continuous_crossedForget μ (spaceObj ℂ Y)) _ _)).trans ?_
  exact (K.idempotent _ _ _).trans (hidem _ _ _ _ he)

end Space

end Bost.Criterion.Haar
