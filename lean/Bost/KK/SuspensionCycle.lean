module

public import Bost.KK.SuspensionModule
public import Bost.Analytic.KasparovCoefficientEquiv
public import Bost.LocallyCompact.KasparovHomotopyClasses

@[expose] public section

noncomputable section


open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.KK.Suspension

universe uG uA uB w

open Bost.Analytic Statement

section Translate

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G] [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

theorem norm_translateMap_le (g : G) (T : E.hilbert.V →L[𝕜] E.hilbert.V) :
    ‖E.translateMap g T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [E.translateMap_apply, LinearIsometryEquiv.norm_map]
    calc ‖T (E.act g⁻¹ x)‖ ≤ ‖T‖ * ‖E.act g⁻¹ x‖ := T.le_opNorm _
      _ = ‖T‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]

end Translate

section Pointwise

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y]

theorem stronglyContinuous_of_pointwise {α : IsometricAction 𝕜 G A} [α.StronglyContinuous]
    (α' : IsometricAction 𝕜 G C₀(Y, A)) (hα : ∀ g a t, α' g a t = α g (a t)) :
    α'.StronglyContinuous where
  continuous_orbit a := continuous_of_lipschitz_family (fun g x => α g x) 1 zero_le_one
    (fun g x y => by rw [one_mul, ← map_sub, α.norm_apply])
    (fun x => IsometricAction.StronglyContinuous.continuous_orbit x) a _ fun g t => hα g a t

end Pointwise

section Cycle

variable {𝕜 : Type} [RCLike 𝕜] {G : Type uG} [Group G]
  {A : Type uA} {B : Type uB} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] (hB : IsCStar 𝕜 B)
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem continuous_representation (c : KasparovCycle α β) : Continuous c.representation :=
  AddMonoidHomClass.continuous_of_bound c.representation 1 fun a => by
    rw [one_mul]
    exact c.representation_bound a

def repFamily (c : KasparovCycle α β) (a : C₀(Y, A)) :
    C₀(Y, c.E.hilbert.V →L[𝕜] c.E.hilbert.V) :=
  ofBound (fun t => c.representation (a t)) ((continuous_representation c).comp a.continuous) a 1
    fun t => by
      rw [one_mul]
      exact c.representation_bound (a t)

def suspRep (c : KasparovCycle α β) :
    C₀(Y, A) →ₙₐ[𝕜] (C₀(Y, c.E.hilbert.V) →L[𝕜] C₀(Y, c.E.hilbert.V)) where
  toFun a := field (toBCFCLM (𝕜 := 𝕜) (repFamily Y c a))
  map_smul' r a := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change c.representation (r • a t) (v t) = r • c.representation (a t) (v t)
    rw [map_smul]
    rfl
  map_zero' := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change c.representation 0 (v t) = 0
    rw [map_zero]
    rfl
  map_add' a b := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change c.representation (a t + b t) (v t) =
      c.representation (a t) (v t) + c.representation (b t) (v t)
    rw [map_add]
    rfl
  map_mul' a b := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
    change c.representation (a t * b t) (v t) = c.representation (a t) (c.representation (b t) (v t))
    rw [map_mul]
    rfl

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
@[simp] theorem suspRep_apply (c : KasparovCycle α β) (a : C₀(Y, A)) (v : C₀(Y, c.E.hilbert.V))
    (t : Y) : suspRep Y c a v t = c.representation (a t) (v t) := rfl

omit [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [SecondCountableTopology Y] in
theorem mem_compact_of_family (M : HilbertModule 𝕜 B) (Φ : A → (M.V →L[𝕜] M.V))
    (hΦ : Continuous Φ) (C : ℝ) (hC : ∀ b, ‖Φ b‖ ≤ C * ‖b‖) (hK : ∀ b, Φ b ∈ M.compactOperators)
    (a : C₀(Y, A)) (X : C₀(Y, M.V) →L[𝕜] C₀(Y, M.V)) (hX : ∀ v t, X v t = Φ (a t) (v t)) :
    X ∈ (c0Module hB M Y).compactOperators := by
  let fam : C₀(Y, M.V →L[𝕜] M.V) :=
    ofBound (fun t => Φ (a t)) (hΦ.comp a.continuous) a C fun t => hC (a t)
  have e : X = field (toBCFCLM (𝕜 := 𝕜) fam) :=
    ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => hX v t
  rw [e]
  exact field_mem_compact hB fam fun t => hK (a t)

omit [CStarRing A] [SecondCountableTopology Y] in
theorem mem_compact_of_const_mul (c : KasparovCycle α β) (K : c.E.hilbert.V →L[𝕜] c.E.hilbert.V)
    (hK : ∀ b, K * c.representation b ∈ c.E.hilbert.compactOperators) (a : C₀(Y, A))
    (X : C₀(Y, c.E.hilbert.V) →L[𝕜] C₀(Y, c.E.hilbert.V))
    (hX : ∀ v t, X v t = K (c.representation (a t) (v t))) :
    X ∈ (c0Module hB c.E.hilbert Y).compactOperators :=
  mem_compact_of_family hB Y c.E.hilbert (fun b => K * c.representation b)
    (continuous_const.mul (continuous_representation c)) ‖K‖
    (fun b => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (c.representation_bound b) (norm_nonneg K))) hK a X hX

variable (α' : IsometricAction 𝕜 G C₀(Y, A)) (hα : ∀ g a t, α' g a t = α g (a t))
  (β' : IsometricAction 𝕜 G C₀(Y, B)) (hβ : ∀ g b t, β' g b t = β g (b t))

def cycle (c : KasparovCycle.{w} α β) : KasparovCycle.{w} α' β' where
  E := c0Equivariant hB c.E Y β' hβ
  countablyGenerated := countablyGenerated hB c.countablyGenerated
  grading := constHom hB c.E.hilbert Y c.grading
  grading_star := by rw [← map_star, c.grading_star]
  grading_square := by rw [← map_mul, c.grading_square, map_one]
  grading_equivariant g := Subtype.ext
    ((c0Equivariant_translate_const hB c.E Y β' hβ g c.grading.val).trans
      (congrArg (fun T : c.E.hilbert.adjointable => constField (Y := Y) T.val)
        (c.grading_equivariant g)))
  representation := suspRep Y c
  representation_star a := fun x y => ZeroAtInftyContinuousMap.ext fun t =>
    c.representation_star (a t) (x t) (y t)
  representation_bound a := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun v => ?_
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg a) (norm_nonneg v))).mpr
      fun t => ?_
    change ‖c.representation (a t) (v t)‖ ≤ _
    exact ((c.representation (a t)).le_opNorm (v t)).trans
      (mul_le_mul ((c.representation_bound (a t)).trans (norm_apply_le a t)) (norm_apply_le v t)
        (norm_nonneg _) (norm_nonneg a))
  representation_even a := ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t =>
    congrArg (fun T => T (v t)) (c.representation_even (a t))
  representation_equivariant g a := ContinuousLinearMap.ext fun v =>
    ZeroAtInftyContinuousMap.ext fun t => by
      change c.E.translateMap g (c.representation (a t)) (v t) = c.representation (α' g a t) (v t)
      rw [c.representation_equivariant, hα]
  operator := constHom hB c.E.hilbert Y c.operator
  operator_odd := Subtype.ext (ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t =>
    congrArg (fun T : c.E.hilbert.adjointable => T.val (v t)) c.operator_odd)
  compact_commutator a := by
    have hc : Continuous fun b => c.operator.val * c.representation b -
        c.representation b * c.operator.val :=
      (continuous_const.mul (continuous_representation c)).sub
        ((continuous_representation c).mul continuous_const)
    have hb (b : A) : ‖c.operator.val * c.representation b - c.representation b * c.operator.val‖ ≤
        (2 * ‖c.operator.val‖) * ‖b‖ := by
      have h1 := mul_le_mul_of_nonneg_left (c.representation_bound b) (norm_nonneg c.operator.val)
      calc _ ≤ ‖c.operator.val * c.representation b‖ + ‖c.representation b * c.operator.val‖ :=
            norm_sub_le _ _
        _ ≤ ‖c.operator.val‖ * ‖c.representation b‖ + ‖c.representation b‖ * ‖c.operator.val‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ _ := by nlinarith [norm_nonneg c.operator.val, norm_nonneg (c.representation b)]
    exact mem_compact_of_family hB Y c.E.hilbert _ hc _ hb c.compact_commutator a _
      fun v t => rfl
  compact_square a :=
    mem_compact_of_const_mul hB Y c _ c.compact_square a _ fun v t => rfl
  compact_adjoint a := by
    have e : (star (constHom hB c.E.hilbert Y c.operator)).val = constField (star c.operator).val :=
      congrArg Subtype.val (map_star (constHom hB c.E.hilbert Y) c.operator).symm
    refine mem_compact_of_const_mul hB Y c _ c.compact_adjoint a _ fun v t => ?_
    rw [e]
    rfl
  compact_equivariance g a :=
    mem_compact_of_const_mul hB Y c _ (c.compact_equivariance g) a _ fun v t => rfl

@[simp] theorem cycle_representation (c : KasparovCycle.{w} α β) (a : C₀(Y, A))
    (v : C₀(Y, c.E.hilbert.V)) (t : Y) :
    (show C₀(Y, c.E.hilbert.V) from (cycle hB Y α' hα β' hβ c).representation a v) t =
      c.representation (a t) (v t) := rfl

@[simp] theorem cycle_operator (c : KasparovCycle.{w} α β) (v : C₀(Y, c.E.hilbert.V)) (t : Y) :
    (show C₀(Y, c.E.hilbert.V) from (cycle hB Y α' hα β' hβ c).operator.val v) t =
      c.operator.val (v t) := rfl

@[simp] theorem cycle_grading (c : KasparovCycle.{w} α β) (v : C₀(Y, c.E.hilbert.V)) (t : Y) :
    (show C₀(Y, c.E.hilbert.V) from (cycle hB Y α' hα β' hβ c).grading.val v) t =
      c.grading.val (v t) := rfl

variable [TopologicalSpace G]

def continuousCycle (c : ContinuousKasparovCycle.{uG, 0, uA, uB, w} α β) : ContinuousKasparovCycle.{uG, 0, uA, uB, w} α' β' where
  toKasparovCycle := cycle hB Y α' hα β' hβ c.toKasparovCycle
  continuous_domain :=
    haveI := c.continuous_domain
    stronglyContinuous_of_pointwise α' hα
  continuous_codomain :=
    haveI := c.continuous_codomain
    stronglyContinuous_of_pointwise β' hβ
  continuous_module :=
    haveI := c.continuous_module
    c0Equivariant_stronglyContinuous hB c.E Y β' hβ
  continuous_equivariance_defect a := by
    let F := c.operator.val
    let D : G → A → (c.E.hilbert.V →L[𝕜] c.E.hilbert.V) := fun g b =>
      (c.E.translateMap g F - F) * c.representation b
    have hK (g : G) : ‖c.E.translateMap g F - F‖ ≤ 2 * ‖F‖ := by
      have := norm_translateMap_le c.E g F
      calc _ ≤ ‖c.E.translateMap g F‖ + ‖F‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have hb (g : G) (b : A) : ‖D g b‖ ≤ (2 * ‖F‖) * ‖b‖ :=
      (norm_mul_le _ _).trans (mul_le_mul (hK g) (c.representation_bound b) (norm_nonneg _)
        (by positivity))
    let Fam : G → C₀(Y, c.E.hilbert.V →L[𝕜] c.E.hilbert.V) := fun g =>
      ofBound (fun t => D g (a t)) ((continuous_const.mul (continuous_representation c.toKasparovCycle)).comp
        a.continuous) a _ fun t => hb g (a t)
    have hcont : Continuous Fam := continuous_of_lipschitz_family D (2 * ‖F‖) (by positivity)
      (fun g x y => by
        change ‖(c.E.translateMap g F - F) * c.representation x -
          (c.E.translateMap g F - F) * c.representation y‖ ≤ _
        rw [← mul_sub, ← map_sub]
        exact (norm_mul_le _ _).trans (mul_le_mul (hK g) (c.representation_bound _) (norm_nonneg _)
          (by positivity)))
      (fun b => c.continuous_equivariance_defect b) a Fam fun _ _ => rfl
    exact ((fieldCLM.comp toBCFCLM).continuous.comp hcont).congr fun g =>
      ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => rfl

end Cycle

section Homotopy

variable {𝕜 : Type} [RCLike 𝕜] {G : Type uG} [Group G] [TopologicalSpace G]
  {A : Type uA} {B : Type uB} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] (hB : IsCStar 𝕜 B)
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (m : ℕ)

def pathsStarEquiv :
    IsometricStarAlgebraEquiv 𝕜 C₀(openCube m, C(unitInterval, B)) C(unitInterval, C₀(openCube m, B)) where
  toLinearIsometryEquiv := pathsEquiv
  map_mul _ _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

abbrev suspCycle (c : ContinuousKasparovCycle.{uG, 0, uA, uB, w} α β) :
    ContinuousKasparovCycle.{uG, 0, uA, uB, w} (suspensionAction α m) (suspensionAction β m) :=
  continuousCycle hB (openCube m) (suspensionAction α m) (fun _ _ _ => rfl)
    (suspensionAction β m) (fun _ _ _ => rfl) c

def suspPathCycle (P : ContinuousKasparovCycle.{uG, 0, uA, uB, w} α (sectionAction (J := unitInterval) β)) :
    ContinuousKasparovCycle.{uG, 0, uA, uB, w} (suspensionAction α m)
      (sectionAction (J := unitInterval) (suspensionAction β m)) :=
  ContinuousKasparovCycle.changeCoefficients (pathsStarEquiv m)
    (β := suspensionAction (sectionAction (J := unitInterval) β) m)
    (δ := sectionAction (J := unitInterval) (suspensionAction β m))
    (fun _ _ => ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (continuousCycle (RealCStar.isCStar_continuousMap unitInterval hB) (openCube m)
      (suspensionAction α m) (fun _ _ _ => rfl)
      (suspensionAction (sectionAction (J := unitInterval) β) m) (fun _ _ _ => rfl) P)

def fiberEval {P : ContinuousKasparovCycle.{uG, 0, uA, uB, w} α (sectionAction (J := unitInterval) β)}
    {s : unitInterval} {c : ContinuousKasparovCycle.{uG, 0, uA, uB, w} α β}
    (ev : KasparovFiberEvaluation P.toKasparovCycle s c.toKasparovCycle) :
    KasparovFiberEvaluation (suspPathCycle hB m P).toKasparovCycle s
      (suspCycle hB m c).toKasparovCycle where
  map := constField ev.map
  dense := by
    have hd := dense_weighted (𝕜 := 𝕜) (Y := openCube m) ev.dense
    refine hd.mono fun x hx => ?_
    have hle : Submodule.span 𝕜 {p : C₀(openCube m, c.E.hilbert.V) | ∃ v ∈ range ev.map,
        ∃ g h : C₀(openCube m, 𝕜), weighted (g * star h) v = p} ≤
        LinearMap.range (constField (Y := openCube m) ev.map).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨v, rfl⟩, g, h, rfl⟩
      exact LinearMap.mem_range.mpr ⟨weighted (g * star h) v,
        ZeroAtInftyContinuousMap.ext fun _ => map_smul ev.map _ _⟩
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hle hx)
    exact ⟨y, hy⟩
  right x b := ZeroAtInftyContinuousMap.ext fun z =>
    ev.right ((show C₀(openCube m, P.E.hilbert.V) from x) z) _
  inner x y := ZeroAtInftyContinuousMap.ext fun z =>
    ev.inner ((show C₀(openCube m, P.E.hilbert.V) from x) z)
      ((show C₀(openCube m, P.E.hilbert.V) from y) z)
  action g x := ZeroAtInftyContinuousMap.ext fun z =>
    ev.action g ((show C₀(openCube m, P.E.hilbert.V) from x) z)
  grading x := ZeroAtInftyContinuousMap.ext fun z =>
    ev.grading ((show C₀(openCube m, P.E.hilbert.V) from x) z)
  representation a x := ZeroAtInftyContinuousMap.ext fun z =>
    ev.representation (a z) ((show C₀(openCube m, P.E.hilbert.V) from x) z)
  operator x := ZeroAtInftyContinuousMap.ext fun z =>
    ev.operator ((show C₀(openCube m, P.E.hilbert.V) from x) z)

def homotopy {c d : ContinuousKasparovCycle.{uG, 0, uA, uB, w} α β} (H : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (suspCycle hB m c) (suspCycle hB m d) where
  pathCycle := suspPathCycle hB m H.pathCycle
  start := fiberEval hB m H.start
  finish := fiberEval hB m H.finish

def classes :
    ContinuousKasparovHomotopyClasses.{0, uG, uA, uB, w} α β →
      ContinuousKasparovHomotopyClasses.{0, uG, uA, uB, w} (suspensionAction α m) (suspensionAction β m) :=
  Quotient.map (suspCycle hB m) fun c d (h : Relation.EqvGen _ c d) => by
    change Relation.EqvGen _ _ _
    induction h with
    | rel x y hxy => exact Relation.EqvGen.rel _ _ (hxy.map (homotopy hB m))
    | refl => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

@[simp] theorem classes_mk (c : ContinuousKasparovCycle.{uG, 0, uA, uB, w} α β) :
    classes hB m (Quotient.mk _ c) = Quotient.mk _ (suspCycle hB m c) := rfl

end Homotopy

end Bost.KK.Suspension
