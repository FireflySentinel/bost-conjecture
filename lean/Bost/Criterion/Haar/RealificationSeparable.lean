module

public import Bost.RealComplex.ScalarComparison
public import Bost.Criterion.Haar.AssemblyWeak
public import Bost.Criterion.Haar.Homological
public import Bost.Criterion.Haar.TopExact
public import Bost.Criterion.Haar.LiftCofiber
public import Bost.Criterion.NilpotentTriangle

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.nonUnitalKComparisonMap HomotopyGroup.commGroup Bost.Analytic.BanachAlgebraObject.kFunctor

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MeasureTheory
  MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact MeyerNest

universe u v

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option hygiene false in
local notation "S" => (KK.suspension : Obj.{u} ℝ G ⥤ Obj.{u} ℝ G)

local instance : Pretriangulated (Stable.Stab S) :=
  (KKCone.coneClass (𝕜 := ℝ) (G := G)).pretriangulated

variable (G) in
def SchickTriangle : Prop :=
  ∀ A : Obj.{u} ℝ G,
    ∃ (φ : (Stable.mk S A 0)⟦(1 : ℤ)⟧ ⟶ Stable.mk S A 0)
      (ψ : Stable.mk S (Realify.obj (Complexify.obj A)) 0 ⟶
        (Stable.mk S A 0)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧),
      Triangle.mk φ ((Stable.incl S 0).map (ofHom (Realify.unit A))) ψ ∈
          distTriang (Stable.Stab S) ∧
        (φ⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫ φ⟦(1 : ℤ)⟧' ≫ φ = 0

private theorem isIso_app_of_eq {C D : Type*} [Category C] [Category D] {F F' : C ⥤ D}
    (η : F ⟶ F') {X Y : C} (e : X = Y) (h : IsIso (η.app Y)) : IsIso (η.app X) := by
  subst e
  exact h

private def realifySuspHom (W : Obj.{u} ℂ G) :
    EquivHom (Realify.obj W).susp (Realify.obj W.susp) where
  toHom :=
    { toFun := fun f => f
      map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  equivariant _ _ := rfl

private theorem exists_realify_shift (W₀ : Obj.{u} ℂ G) (n : ℤ) :
    ∃ W : Obj.{u} ℂ G, Nonempty ((Stable.incl S 0).obj (Realify.obj W) ≅
      (Stable.mk S (Realify.obj W₀) 0)⟦n⟧) := by
  have hs (W : Obj.{u} ℂ G) : Nonempty (((Stable.incl S 0).obj (Realify.obj W))⟦(-1 : ℤ)⟧ ≅
      (Stable.incl S 0).obj (Realify.obj W.susp)) := by
    let i : (Realify.obj W).susp ≅ Realify.obj W.susp :=
      KKCone.isoOfBijective (realifySuspHom W) Function.bijective_id
    exact ⟨Stable.suspIso S (Realify.obj W) 1 0 rfl ≪≫ (Stable.incl S 0).mapIso i⟩
  induction n using Int.induction_on with
  | zero => exact ⟨W₀, ⟨((shiftFunctorZero (Stable.Stab S) ℤ).app _).symm⟩⟩
  | succ n ih =>
    obtain ⟨W, ⟨e⟩⟩ := ih
    let W' := (KK.suspension : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G).objPreimage W
    let w : W'.susp ≅ W :=
      (KK.suspension : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G).objObjPreimageIso W
    obtain ⟨j⟩ := hs W'
    exact ⟨W', ⟨((shiftFunctorCompIsoId (Stable.Stab S) (-1 : ℤ) 1 (by omega)).app _).symm ≪≫
      (shiftFunctor (Stable.Stab S) (1 : ℤ)).mapIso
        (j ≪≫ (Stable.incl S 0).mapIso (Realify.functor.mapIso w) ≪≫ e) ≪≫
      ((shiftFunctorAdd' (Stable.Stab S) (n : ℤ) 1 (n + 1) rfl).app _).symm⟩⟩
  | pred n ih =>
    obtain ⟨W, ⟨e⟩⟩ := ih
    obtain ⟨j⟩ := hs W
    exact ⟨W.susp, ⟨j.symm ≪≫ (shiftFunctor (Stable.Stab S) (-1 : ℤ)).mapIso e ≪≫
      ((shiftFunctorAdd' (Stable.Stab S) (-(n : ℤ)) (-1) (-(n : ℤ) - 1)
        (by omega)).app _).symm⟩⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  [NeZero (BottData.d ℝ)] [NeZero (BottData.c ℝ)]
  [NeZero (BottData.c ℂ)]

theorem separableAssemblyAt_real_of_complex (hT : SchickTriangle.{u} G)
    (h : SeparableAssemblyAt.{u,v} ℂ μ) :
    SeparableAssemblyAt.{u,v} ℝ μ := by
  intro X _ _ _ _ _ _ _ hE A
  refine (hT A).elim fun φ h₁ => h₁.elim fun ψ h₂ => h₂.elim fun hd hn => ?_
  let H₀ : Obj.{u} ℝ G ⥤ AddCommGrpCat.{max (u+1) v} := Top.functor X
  let F₀ : Obj.{u} ℝ G ⥤ AddCommGrpCat.{max (u+1) v} :=
    lift.{u,v} μ 0 ⋙ AddCommGrpCat.uliftFunctor.{u+1}
  let η₀ : H₀ ⟶ F₀ := (family μ X).assembly
  have : H₀.Additive := Top.additive X
  have hF₀ : ConeExact F₀ := by
    intro B C g y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (lift_exact μ 0 g y.down).1 (congrArg ULift.down hy)
      exact ⟨ULift.up x, congrArg ULift.up hx⟩
    · rintro ⟨x, rfl⟩
      exact congrArg ULift.up ((lift_exact μ 0 g _).2 ⟨x.down, rfl⟩)
  have := stabilizedFunctor_isHomological H₀ (Top.coneExact X)
  have := stabilizedFunctor_isHomological F₀ hF₀
  let η : stabilizedFunctor H₀ ⟶ stabilizedFunctor F₀ :=
    Functor.whiskerLeft (Stable.incl S 0).asEquivalence.inverse η₀
  have hincl (W : Obj.{u} ℝ G) : IsIso (η.app ((Stable.incl S 0).obj W)) ↔ IsIso (η₀.app W) :=
    (NatTrans.isIso_app_iff_of_iso η₀ ((Stable.incl S 0).asEquivalence.unitIso.app W)).symm
  have hbij (W : Obj.{u} ℝ G) :
      Function.Bijective (η₀.app W) ↔ Function.Bijective (assembly μ X W) := by
    have h₁ : Function.Bijective (η₀.app W) ↔ Function.Bijective ((family μ X).assemble W) :=
      Function.Bijective.of_comp_iff' (f := AddEquiv.ulift.symm) AddEquiv.ulift.symm.bijective
        ((family μ X).assemble W)
    exact h₁.trans (Function.Bijective.of_comp_iff' (liftValue_bijective μ W)
      ((family μ X).assemble W)).symm
  have hY (n : ℤ) : Function.Bijective
      (η.app ((Stable.mk S (Realify.obj (Complexify.obj A)) 0)⟦n⟧)) := by
    obtain ⟨W, ⟨e⟩⟩ := exists_realify_shift (Complexify.obj A) n
    apply (ConcreteCategory.isIso_iff_bijective _).1
    apply (NatTrans.isIso_app_iff_of_iso η e).1
    apply (hincl _).2
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact (hbij _).2
      (assembly_realify_bijective μ RealComplex.kScalarComparison.{max u v} h hE W)
  have hX : Function.Bijective (η.app (Stable.mk S A 0)) :=
    bijective_of_nilpotent_triangle (stabilizedFunctor H₀) (stabilizedFunctor F₀) η φ
      ((Stable.incl S 0).map (ofHom (Realify.unit A))) ψ hd hn hY
  apply (hbij A).1
  apply (ConcreteCategory.isIso_iff_bijective _).1
  have e : (Stable.incl S 0).obj A = Stable.mk S A 0 := rfl
  exact (hincl A).1 (isIso_app_of_eq η e ((ConcreteCategory.isIso_iff_bijective _).2 hX))

end Bost.Criterion.Haar
