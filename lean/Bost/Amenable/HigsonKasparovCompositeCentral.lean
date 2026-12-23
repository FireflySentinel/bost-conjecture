module

public import Bost.Amenable.HigsonKasparovDiracComposite
public import Bost.Amenable.HigsonKasparovDiracPathBott
public import Bost.Amenable.HigsonKasparovDualDiracEndpoints
public import Bost.Amenable.Asymptotic.CentralLifts
public import Bost.Amenable.Asymptotic.CompositionSuspension
public import Bost.Amenable.Asymptotic.ReparamFamily

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v

local notation "T" => Set.Ici (1 : ℝ)

local instance compositeCentralCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)
  {Idx : Type*} [Preorder Idx] [IsDirectedOrder Idx] [Nonempty Idx] {F : Idx → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (fam : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((fam i x).2 t s)) (hfam : IsBasicFamily fam)
  (hmotion : ∀ (g : G) i x, ∃ j y,
    hilbertAlgebraAction A g (diracSections fam hc i x).1 = (diracSections fam hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction A t g ((diracSections fam hc i x).2 t) -
      (diracSections fam hc j y).2 t‖) zeroFilter (𝓝 0))

local notation "Ed" => diracBottTarget A hlinear hcocycle

variable (H) in
def baseDualDirac : Susp 1 (dualUnit.{u,v} G).alg.carrier →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  (dualDiracMorphism H unitTime).comp (pullHom.comp downSections.{u})

def diracDilationPath (t : T) :
    Susp 1 (dualUnit.{u,v} G).alg.carrier →⋆ₙₐ[ℂ] C(I, HilbertAlgebra H) :=
  let τ (l : I) : T := ⟨1 + (l : ℝ) * ((t : ℝ) - 1),
    le_add_of_nonneg_right (mul_nonneg l.property.1 (sub_nonneg.mpr t.property))⟩
  have hτ : Continuous τ := Continuous.subtype_mk
    (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
  { toFun := fun a => ⟨fun l => dualDiracMorphism H (τ l) (pullHom (downSections a)),
      (continuous_dualDiracMorphism H (pullHom (downSections a))).comp hτ⟩
    map_smul' := fun c a => ContinuousMap.ext fun l =>
      map_smul ((dualDiracMorphism H (τ l)).comp (pullHom.comp downSections.{u})) c a
    map_zero' := ContinuousMap.ext fun l =>
      map_zero ((dualDiracMorphism H (τ l)).comp (pullHom.comp downSections.{u}))
    map_add' := fun a b => ContinuousMap.ext fun l =>
      map_add ((dualDiracMorphism H (τ l)).comp (pullHom.comp downSections.{u})) a b
    map_mul' := fun a b => ContinuousMap.ext fun l =>
      map_mul ((dualDiracMorphism H (τ l)).comp (pullHom.comp downSections.{u})) a b
    map_star' := fun a => ContinuousMap.ext fun l =>
      map_star ((dualDiracMorphism H (τ l)).comp (pullHom.comp downSections.{u})) a }

omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] in
theorem continuous_diracDilationPath (a : Susp 1 (dualUnit.{u,v} G).alg.carrier) :
    Continuous fun t : T => diracDilationPath (H := H) (G := G) t a := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun p : T × I => (⟨1 + (p.2 : ℝ) * ((p.1 : ℝ) - 1),
      le_add_of_nonneg_right (mul_nonneg p.2.property.1 (sub_nonneg.mpr p.1.property))⟩ : T) :=
    Continuous.subtype_mk (continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const))) _
  exact (continuous_dualDiracMorphism H (pullHom (downSections a))).comp h

omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] in
theorem baseDualDirac_fixed (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (a : Susp 1 (dualUnit.{u,v} G).alg.carrier) :
    hilbertAlgebraAction A g (baseDualDirac H (G := G) a) = baseDualDirac H (G := G) a :=
  dualDiracMorphism_equivariant_of_linear A h₀ g _ _

def baseDualDiracMorphism (h₀ : ∀ g, A.cocycle g = 0) :
    AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (hilbertAlgebraAction A) :=
  AsymptoticMorphism.ofFamily (fun _ => baseDualDirac H) (fun _ => continuous_const)
    (fun _ _ => rfl) (fun _ => baseDualDirac_fixed A h₀)

omit [CompleteSpace H] [SeparableSpace H] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] in
theorem eqvGen_dualDirac_base (h₀ : ∀ g, A.cocycle g = 0) :
    Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y))
      (dualDiracPrecomposed.{u,v} A hcocycle) (baseDualDiracMorphism A h₀) := by
  have hfix (t : T) (g : G) (a : Susp 1 (dualUnit.{u,v} G).alg.carrier) :
      sectionAction (J := I) (hilbertAlgebraAction A) g (diracDilationPath t a) =
        diracDilationPath t a :=
    ContinuousMap.ext fun l => dualDiracMorphism_equivariant_of_linear A h₀ g _ _
  refine .symm _ _ (.rel _ _ ⟨⟨AsymptoticMorphism.ofFamily diracDilationPath
    continuous_diracDilationPath (fun _ _ => rfl) hfix, fun t a => ?_, fun t a => ?_⟩⟩)
  · refine congrArg (fun s => dualDiracMorphism H s (pullHom (downSections a)))
      (Subtype.ext ?_)
    change 1 + ((0 : I) : ℝ) * ((t : ℝ) - 1) = 1
    rw [Set.Icc.coe_zero, zero_mul, add_zero]
  · refine congrArg (fun s => dualDiracMorphism H s (pullHom (downSections a)))
      (Subtype.ext ?_)
    change 1 + ((1 : I) : ℝ) * ((t : ℝ) - 1) = (t : ℝ)
    rw [Set.Icc.coe_one, one_mul, add_sub_cancel]

omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] in
include hmotion in
theorem diracLift_sub_mem [BaireSpace G] (x y : DiracExtension fam hc hfam)
    (h : diracQuotient fam hc hfam x = diracQuotient fam hc hfam y) :
    diracBottOperator A hlinear hcocycle fam hc hfam x -
        diracBottOperator A hlinear hcocycle fam hc hfam y ∈
      range (diracBottTarget A hlinear hcocycle).compactsInclusion :=
  diracBottOperator_sub_mem_range fam hc hfam A hlinear hcocycle (fun _ => MonoidHom.id G)
    continuous_snd hmotion 0 A hlinear hcocycle (fun _ => rfl) (fun _ => rfl) x y h

omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] in
include hmotion in
theorem diracLift_translate [BaireSpace G] (g : G) (x : DiracExtension fam hc hfam) :
    multiplierAction (diracBottTarget A hlinear hcocycle).module g
        (diracBottOperator A hlinear hcocycle fam hc hfam x) =
      diracBottOperator A hlinear hcocycle fam hc hfam
        (diracExtensionAction A hlinear hcocycle fam hc hfam hmotion g x) :=
  multiplierAction_diracBottOperator fam hc hfam A hlinear hcocycle (fun _ => MonoidHom.id G)
    continuous_snd hmotion 0 A hlinear hcocycle (fun _ => rfl) (fun _ => rfl) g x

local instance compositeCentralAdjointable :
    CStarAlgebra (diracBottTarget A hlinear hcocycle).module.hilbert.adjointable :=
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  Bost.Analytic.HilbertModule.complexAdjointable _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
include hmotion in
theorem diracLift_relations [BaireSpace G] (h₀ : ∀ g, A.cocycle g = 0)
    (x : Susp 1 (dualUnit.{u,v} G).alg.carrier → DiracExtension fam hc hfam)
    (hx : ∀ a, diracQuotient fam hc hfam (x a) = baseDualDirac H (G := G) a) :
    (∀ a, Continuous fun g : G => multiplierAction (diracBottTarget A hlinear hcocycle).module g
      (diracBottOperator A hlinear hcocycle fam hc hfam (x a))) ∧
    (∀ a b, diracBottOperator A hlinear hcocycle fam hc hfam (x (a * b)) -
      diracBottOperator A hlinear hcocycle fam hc hfam (x a) *
        diracBottOperator A hlinear hcocycle fam hc hfam (x b) ∈
      range (diracBottTarget A hlinear hcocycle).compactsInclusion) ∧
    (∀ a b, diracBottOperator A hlinear hcocycle fam hc hfam (x (a + b)) -
      (diracBottOperator A hlinear hcocycle fam hc hfam (x a) +
        diracBottOperator A hlinear hcocycle fam hc hfam (x b)) ∈
      range (diracBottTarget A hlinear hcocycle).compactsInclusion) ∧
    (∀ (c : ℂ) a, diracBottOperator A hlinear hcocycle fam hc hfam (x (c • a)) -
      c • diracBottOperator A hlinear hcocycle fam hc hfam (x a) ∈
      range (diracBottTarget A hlinear hcocycle).compactsInclusion) ∧
    (∀ a, diracBottOperator A hlinear hcocycle fam hc hfam (x (star a)) -
      star (diracBottOperator A hlinear hcocycle fam hc hfam (x a)) ∈
      range (diracBottTarget A hlinear hcocycle).compactsInclusion) ∧
    ∀ g a, multiplierAction (diracBottTarget A hlinear hcocycle).module g
        (diracBottOperator A hlinear hcocycle fam hc hfam (x a)) -
      diracBottOperator A hlinear hcocycle fam hc hfam
        (x (suspensionAction (dualUnit.{u,v} G).alg.action 1 g a)) ∈
      range (diracBottTarget A hlinear hcocycle).compactsInclusion := by
  have : (hilbertAlgebraAction A).PreservesStar := hilbertAlgebraAction_preservesStar A
  let φ := baseDualDirac.{u,v} H (G := G)
  have hm := diracLift_sub_mem A hlinear hcocycle fam hc hfam hmotion
  refine ⟨fun a => ?_, fun a b => ?_, fun a b => ?_, fun c a => ?_, fun a => ?_, fun g a => ?_⟩
  · exact continuous_multiplierAction_diracBottOperator fam hc hfam A hlinear hcocycle
      (fun _ => MonoidHom.id G) continuous_snd hmotion 0 A hlinear hcocycle (fun _ => rfl)
      (fun _ => rfl) (x a)
  · rw [show diracBottOperator A hlinear hcocycle fam hc hfam (x a) *
        diracBottOperator A hlinear hcocycle fam hc hfam (x b) =
        diracBottOperator A hlinear hcocycle fam hc hfam (x a * x b) from
      (map_mul (extensionOperatorHom fam hc hfam) (x a) (x b)).symm]
    exact hm _ _ (by rw [map_mul, hx, hx, hx, map_mul])
  · rw [show diracBottOperator A hlinear hcocycle fam hc hfam (x a) +
        diracBottOperator A hlinear hcocycle fam hc hfam (x b) =
        diracBottOperator A hlinear hcocycle fam hc hfam (x a + x b) from
      (map_add (extensionOperatorHom fam hc hfam) (x a) (x b)).symm]
    exact hm _ _ (by rw [map_add, hx, hx, hx, map_add])
  · rw [show c • diracBottOperator A hlinear hcocycle fam hc hfam (x a) =
        diracBottOperator A hlinear hcocycle fam hc hfam (c • x a) from
      (map_smul (extensionOperatorHom fam hc hfam) c (x a)).symm]
    exact hm _ _ (by rw [map_smul, hx, hx, map_smul])
  · rw [show star (diracBottOperator A hlinear hcocycle fam hc hfam (x a)) =
        diracBottOperator A hlinear hcocycle fam hc hfam (star (x a)) from
      (map_star (extensionOperatorHom fam hc hfam) (x a)).symm]
    exact hm _ _ (by rw [map_star, hx, hx, map_star])
  · rw [diracLift_translate A hlinear hcocycle fam hc hfam hmotion]
    refine hm _ _ ?_
    refine (diracQuotient_equivariant A hlinear hcocycle fam hc hfam hmotion g (x a)).trans ?_
    refine (congrArg (hilbertAlgebraAction A g) (hx a)).trans ?_
    exact (baseDualDirac_fixed A h₀ g a).trans (hx _).symm

include hmotion in
theorem exists_composite_eqvGen_central (h₀ : ∀ g, A.cocycle g = 0)
    (α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
      (diracBottTarget A hlinear hcocycle).compacts.alg.action)
    (hα : IsDiracMorphism A hlinear hcocycle fam hc hfam α)
    (sβ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1))
    (hsβ : IsSuspendedDualDirac A sβ)
    (q₀ : Susp 1 (dualUnit.{u,v} G).alg.carrier → DiracExtension fam hc hfam)
    (hq₀ : ∀ a, diracQuotient fam hc hfam (q₀ a) = baseDualDirac H (G := G) a)
    (v : QuasicentralUnit (diracBottTarget A hlinear hcocycle).compacts.alg.action
      (diracBottTarget A hlinear hcocycle).compactsInclusion
      (range fun a => diracBottOperator A hlinear hcocycle fam hc hfam (q₀ a)))
    (ψ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1)
      (diracBottTarget A hlinear hcocycle).compacts.alg.action)
    (hψ : IsCentralMorphism (diracBottTarget A hlinear hcocycle).compactsInclusion v.unit
      (fun a => diracBottOperator A hlinear hcocycle fam hc hfam (q₀ a)) ψ)
    (d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)) (hd : DenseRange d) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
        (dualUnit.{u,v} G).alg.action 1) 1)
        (diracBottTarget A hlinear hcocycle).compacts.alg.action,
        (∀ z : StarExpr, Tendsto (fun t =>
          χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
          Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) χ ψ := by
  obtain ⟨q, hq, w, hw⟩ := hα
  have : BaireSpace G := inferInstance
  have : (hilbertAlgebraAction A).StronglyContinuous :=
    hilbertAlgebraAction_stronglyContinuous A hlinear hcocycle
  have : (hilbertAlgebraAction A).PreservesStar := hilbertAlgebraAction_preservesStar A
  have : (diracBottTarget A hlinear hcocycle).compacts.alg.action.StronglyContinuous :=
    (diracBottTarget A hlinear hcocycle).compacts.continuous
  have : (diracBottTarget A hlinear hcocycle).compacts.alg.action.PreservesStar :=
    (diracBottTarget A hlinear hcocycle).compacts.admissible.1
  have : SeparableSpace (diracBottTarget A hlinear hcocycle).compacts.alg.carrier :=
    (diracBottTarget A hlinear hcocycle).compacts.admissible.2.2
  let φ := baseDualDirac.{u,v} H (G := G)
  have hfix (g : G) (a) : hilbertAlgebraAction A g (φ a) = φ a := baseDualDirac_fixed A h₀ g a
  let s₁ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1) :=
    AsymptoticMorphism.ofFamily (fun _ => suspendedStarHom φ) (fun _ => continuous_const)
      (fun _ _ => rfl) (fun _ g a => ZeroAtInftyContinuousMap.ext fun z => hfix g (a z))
  have hs₁ : IsSuspensionOf (baseDualDiracMorphism.{u,v} A h₀) s₁ := fun f ε hε =>
    .of_forall fun t x => by
      change ‖φ (f x) - φ (f x)‖ < ε
      rwa [sub_self, norm_zero]
  obtain ⟨r₁, hb₁, h₁⟩ := exists_composite_eqvGen_left (dualDiracPrecomposed.{u,v} A hcocycle)
    (baseDualDiracMorphism A h₀) (eqvGen_dualDirac_base A hcocycle h₀) α sβ s₁ hsβ hs₁ d hd
  refine ⟨fun t => max (r₁ t) (t : ℝ), hb₁.max ⟨id, continuous_id, fun _ => le_rfl⟩,
    fun r hr hle χ hχ => ?_⟩
  have hge (t : T) : t ≤ r t := Subtype.coe_le_coe.mp
    ((le_max_right (r₁ t) (t : ℝ)).trans (hle t))
  have htop : Tendsto r atTop atTop := tendsto_atTop_mono hge tendsto_id
  have he : ∀ g a, suspendedStarHom φ (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1 g a) =
        suspensionAction (hilbertAlgebraAction A) 1 g (suspendedStarHom φ a) :=
    fun g a => ZeroAtInftyContinuousMap.ext fun z => (hfix g (a z)).symm
  let χ₁ := (α.reparametrize r hr htop).precompose (suspendedStarHom φ) he
  have hχ₁ : ∀ z : StarExpr, Tendsto (fun t =>
      χ₁.map t (z.eval d) - α.map (r t) (s₁.map t (z.eval d))) atTop (𝓝 0) := fun z =>
    tendsto_const_nhds.congr fun t => (sub_self (α.map (r t) (suspendedStarHom φ (z.eval d)))).symm
  refine .trans _ χ₁ _ (h₁ r hr (fun t => (le_max_left _ _).trans (hle t)) χ χ₁ hχ hχ₁) ?_
  let s (a : Susp 1 (dualUnit.{u,v} G).alg.carrier) :=
    diracBottOperator A hlinear hcocycle fam hc hfam (q (φ a))
  let wr := (w.reparam r hr htop).restrict (S := range s)
    (range_subset_iff.mpr fun a => mem_range_self (φ a))
  have hcentral : IsCentralMorphism (diracBottTarget A hlinear hcocycle).compactsInclusion
      wr.unit s χ₁ := fun f a => by
    have e : suspendedStarHom φ (scalarCoefficientSection f a) =
        scalarCoefficientSection f (φ a) :=
      ZeroAtInftyContinuousMap.ext fun z => map_smul φ (f z) a
    refine ((hw f (φ a)).comp htop).congr fun t => ?_
    change _ = (diracBottTarget A hlinear hcocycle).compactsInclusion
      (α.map (r t) (suspendedStarHom φ (scalarCoefficientSection f a))) - _
    rw [e]
    rfl
  have hm := diracLift_sub_mem A hlinear hcocycle fam hc hfam hmotion
  obtain ⟨hc₁, hm₁, ha₁, hs₁', hst₁, hg₁⟩ := diracLift_relations A hlinear hcocycle fam hc hfam
    hmotion h₀ (fun a => q (φ a)) fun a => hq (φ a)
  obtain ⟨hc₂, hm₂, ha₂, hs₂', hst₂, hg₂⟩ := diracLift_relations A hlinear hcocycle fam hc hfam
    hmotion h₀ q₀ hq₀
  have hsep : IsSeparable (range s ∪ range fun a =>
      diracBottOperator A hlinear hcocycle fam hc hfam (q₀ a)) := by
    have : SeparableSpace (DiracExtension fam hc hfam) := diracExtension_separable fam hc hfam
    have : SecondCountableTopology (DiracExtension fam hc hfam) :=
      UniformSpace.secondCountable_of_separable _
    refine (isSeparable_range (continuous_diracBottOperator fam hc hfam A hlinear hcocycle)).mono
      (union_subset (range_subset_iff.mpr fun a => mem_range_self _)
        (range_subset_iff.mpr fun a => mem_range_self _))
  exact IsCentralMorphism.eqvGen_of_lifts
    (multiplierAction (diracBottTarget A hlinear hcocycle).module)
    (diracBottTarget A hlinear hcocycle).compactsInclusion
    (diracBottTarget A hlinear hcocycle).compactsInclusion_injective
    (diracBottTarget A hlinear hcocycle).exists_compactsInclusion_mul
    (diracBottTarget A hlinear hcocycle).compactsInclusion_equivariant hc₁ hc₂ hm₁ hm₂ ha₁ ha₂
    hs₁' hs₂' hst₁ hst₂ hg₁ hg₂
    (fun a => hm _ _ ((hq (φ a)).trans (hq₀ a).symm)) hsep wr v hcentral hψ

include hmotion in
theorem exists_central_of_composite (h₀ : ∀ g, A.cocycle g = 0)
    (α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
      (diracBottTarget A hlinear hcocycle).compacts.alg.action)
    (hα : IsDiracMorphism A hlinear hcocycle fam hc hfam α)
    (sβ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1))
    (hsβ : IsSuspendedDualDirac A sβ)
    (q₀ : Susp 1 (dualUnit.{u,v} G).alg.carrier → DiracExtension fam hc hfam)
    (hq₀ : ∀ a, diracQuotient fam hc hfam (q₀ a) = baseDualDirac H (G := G) a)
    (d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)) (hd : DenseRange d) :
    ∃ (v : QuasicentralUnit (diracBottTarget A hlinear hcocycle).compacts.alg.action
        (diracBottTarget A hlinear hcocycle).compactsInclusion
        (range fun a => diracBottOperator A hlinear hcocycle fam hc hfam (q₀ a)))
      (ψ : AsymptoticMorphism (suspensionAction (suspensionAction
        (dualUnit.{u,v} G).alg.action 1) 1)
        (diracBottTarget A hlinear hcocycle).compacts.alg.action),
      IsCentralMorphism (diracBottTarget A hlinear hcocycle).compactsInclusion v.unit
        (fun a => diracBottOperator A hlinear hcocycle fam hc hfam (q₀ a)) ψ ∧
      ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
          (dualUnit.{u,v} G).alg.action 1) 1)
          (diracBottTarget A hlinear hcocycle).compacts.alg.action,
          (∀ z : StarExpr, Tendsto (fun t =>
            χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
            Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) χ ψ := by
  have : BaireSpace G := inferInstance
  have : (diracBottTarget A hlinear hcocycle).compacts.alg.action.StronglyContinuous :=
    (diracBottTarget A hlinear hcocycle).compacts.continuous
  have : SeparableSpace (diracBottTarget A hlinear hcocycle).compacts.alg.carrier :=
    (diracBottTarget A hlinear hcocycle).compacts.admissible.2.2
  obtain ⟨hc₂, hm₂, ha₂, hs₂, hst₂, hg₂⟩ := diracLift_relations A hlinear hcocycle fam hc hfam
    hmotion h₀ q₀ hq₀
  have hsep : IsSeparable (range fun a =>
      diracBottOperator A hlinear hcocycle fam hc hfam (q₀ a)) := by
    have : SeparableSpace (DiracExtension fam hc hfam) := diracExtension_separable fam hc hfam
    have : SecondCountableTopology (DiracExtension fam hc hfam) :=
      UniformSpace.secondCountable_of_separable _
    exact (isSeparable_range (continuous_diracBottOperator fam hc hfam A hlinear hcocycle)).mono
      (range_subset_iff.mpr fun a => mem_range_self _)
  obtain ⟨v⟩ := exists_diracBottUnit A hlinear hcocycle _ hsep (by
    rintro _ ⟨a, rfl⟩
    exact hc₂ a)
  obtain ⟨ψ, hψ⟩ := exists_centralAsymptoticMorphism
    (diracBottTarget A hlinear hcocycle).compacts.alg.action
    (multiplierAction (diracBottTarget A hlinear hcocycle).module)
    (diracBottTarget A hlinear hcocycle).compactsInclusion
    (diracBottTarget A hlinear hcocycle).compactsInclusion_injective
    (diracBottTarget A hlinear hcocycle).exists_compactsInclusion_mul
    (diracBottTarget A hlinear hcocycle).compactsInclusion_equivariant
    (fun a => diracBottOperator A hlinear hcocycle fam hc hfam (q₀ a)) hc₂ hm₂ ha₂ hs₂ hst₂
    (suspensionAction (dualUnit.{u,v} G).alg.action 1) hg₂ v
  exact ⟨v, ψ, hψ, exists_composite_eqvGen_central A hlinear hcocycle fam hc hfam hmotion h₀ α hα
    sβ hsβ q₀ hq₀ v ψ hψ d hd⟩

end Bost.Amenable.HigsonKasparov
