module

public import Bost.Lafforgue.Homotopy.Ops
public import Bost.Analytic.ContinuousSectionSpan
public import Bost.LocallyCompact.BanachPairPath

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w

section Pointwise

variable {𝕜 : Type} [RCLike 𝕜] {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]

def pwPath : C(I, V →L[𝕜] W) →L[𝕜] C(I, V) →L[𝕜] C(I, W) :=
  sectionBilinear (ContinuousLinearMap.id 𝕜 (V →L[𝕜] W))

@[simp] theorem pwPath_apply (K : C(I, V →L[𝕜] W)) (x : C(I, V)) (t : I) :
    pwPath K x t = K t (x t) := rfl

def pw : (V →L[𝕜] W) →L[𝕜] C(I, V) →L[𝕜] C(I, W) :=
  pwPath.comp (constSection (𝕜 := 𝕜))

@[simp] theorem pw_apply (T : V →L[𝕜] W) (x : C(I, V)) (t : I) : pw T x t = T (x t) := rfl

theorem norm_pw_le (T : V →L[𝕜] W) : ‖pw T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      (T.le_opNorm (x t)).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg T))

def scalarPath (φ : C(I, 𝕜)) : C(I, V) →L[𝕜] C(I, V) :=
  pwPath (weightedConstant φ (ContinuousLinearMap.id 𝕜 V))

@[simp] theorem scalarPath_apply (φ : C(I, 𝕜)) (x : C(I, V)) (t : I) :
    scalarPath φ x t = φ t • x t := rfl

def wconstCLM (φ : C(I, 𝕜)) : V →L[𝕜] C(I, V) :=
  LinearMap.mkContinuous (weightedConstant φ) ‖φ‖ fun v =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
      rw [weightedConstant_apply, norm_smul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm t) (norm_nonneg v)

def pathEquiv (e : V ≃L[𝕜] V) : C(I, V) ≃L[𝕜] C(I, V) :=
  ContinuousLinearEquiv.equivOfInverse (pw (e : V →L[𝕜] V)) (pw (e.symm : V →L[𝕜] V))
    (fun x => ContinuousMap.ext fun t => e.symm_apply_apply (x t))
    (fun x => ContinuousMap.ext fun t => e.apply_symm_apply (x t))

@[simp] theorem pathEquiv_apply (e : V ≃L[𝕜] V) (x : C(I, V)) (t : I) :
    pathEquiv e x t = e (x t) := rfl

def pwHom : (V →L[𝕜] V) →ₙₐ[𝕜] (C(I, V) →L[𝕜] C(I, V)) where
  toFun := pw
  map_smul' c T := map_smul pw c T
  map_zero' := map_zero pw
  map_add' := map_add pw
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}

def pathWeightedAction (U : WeightedAction (𝕜 := 𝕜) L V) : WeightedAction (𝕜 := 𝕜) L C(I, V) where
  action :=
    { toFun := fun g => pathEquiv (U.action g)
      map_one' := by
        apply ContinuousLinearEquiv.ext
        funext x
        apply ContinuousMap.ext
        intro t
        change U.action 1 (x t) = x t
        rw [map_one]
        rfl
      map_mul' := fun g h => by
        apply ContinuousLinearEquiv.ext
        funext x
        apply ContinuousMap.ext
        intro t
        change U.action (g * h) (x t) = U.action g (U.action h (x t))
        rw [map_mul]
        rfl }
  continuous_orbit v := ContinuousMap.continuous_of_continuous_uncurry _
    (U.continuous_apply.comp (continuous_fst.prodMk (v.continuous.comp continuous_snd)))
  growth g v := (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg v))).mpr fun t =>
    (U.growth g (v t)).trans (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) (Real.exp_pos _).le)

end Pointwise

section PathPair

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L : ContinuousLength G}

def pathPairAction {E : BanachPair ℂ B} (U : WeightedBanachPairAction L E β.toMonoidHom) :
    WeightedBanachPairAction L E.pathPair (sectionAction (J := I) β).toMonoidHom where
  leftAction := pathWeightedAction U.leftAction
  rightAction := pathWeightedAction U.rightAction
  left_compatible g a (x : C(I, E.Left)) := ContinuousMap.ext fun t =>
    U.left_compatible g (a t) (x t)
  right_compatible g a (x : C(I, E.Right)) := ContinuousMap.ext fun t =>
    U.right_compatible g (a t) (x t)
  pairing_compatible g (x : C(I, E.Left)) (y : C(I, E.Right)) := ContinuousMap.ext fun t =>
    U.pairing_compatible g (x t) (y t)

def pathCovariance {E : BanachPair ℂ B} (P : WeightedPairedCovariance α β L E) :
    WeightedPairedCovariance α (sectionAction (J := I) β) L E.pathPair where
  group := pathPairAction P.group
  right :=
    { action := pathWeightedAction P.right.action
      representation := pwHom.comp P.right.representation
      representation_bound := fun a => (norm_pw_le _).trans (P.right.representation_bound a)
      covariant := fun g a (x : C(I, E.Right)) => ContinuousMap.ext fun t =>
        P.right.covariant g a (x t) }
  right_group := by
    change pathWeightedAction P.right.action = pathWeightedAction P.group.rightAction
    rw [P.right_group]
  left := pw.comp P.left
  left_bound a := (norm_pw_le _).trans (P.left_bound a)
  left_mul a b (x : C(I, E.Left)) := ContinuousMap.ext fun t => P.left_mul a b (x t)
  left_covariance g a (x : C(I, E.Left)) := ContinuousMap.ext fun t => P.left_covariance g a (x t)
  module_operator a :=
    { left_linear := fun b (x : C(I, E.Left)) => ContinuousMap.ext fun t =>
        (P.module_operator a).left_linear (b t) (x t)
      right_linear := fun b (x : C(I, E.Right)) => ContinuousMap.ext fun t =>
        (P.module_operator a).right_linear (b t) (x t)
      pairing := fun (x : C(I, E.Left)) (y : C(I, E.Right)) => ContinuousMap.ext fun t =>
        (P.module_operator a).pairing (x t) (y t) }

def pathOp (E : BanachPair ℂ B) :
    C(I, E.Operator) →L[ℂ] (C(I, E.Left) →L[ℂ] C(I, E.Left)) × (C(I, E.Right) →L[ℂ] C(I, E.Right)) :=
  (pwPath.comp (ContinuousLinearMap.compLeftContinuous ℂ I (ContinuousLinearMap.fst ℂ _ _))).prod
    (pwPath.comp (ContinuousLinearMap.compLeftContinuous ℂ I (ContinuousLinearMap.snd ℂ _ _)))

@[simp] theorem pathOp_fst_apply (E : BanachPair ℂ B) (K : C(I, E.Operator)) (x : C(I, E.Left)) (t : I) :
    (pathOp E K).1 x t = (K t).1 (x t) := rfl

@[simp] theorem pathOp_snd_apply (E : BanachPair ℂ B) (K : C(I, E.Operator)) (x : C(I, E.Right)) (t : I) :
    (pathOp E K).2 x t = (K t).2 (x t) := rfl

def constOp (E : BanachPair ℂ B) :
    E.Operator →L[ℂ] (C(I, E.Left) →L[ℂ] C(I, E.Left)) × (C(I, E.Right) →L[ℂ] C(I, E.Right)) :=
  (pathOp E).comp (constSection (𝕜 := ℂ))

theorem pathPair_operator_ext {E : BanachPair ℂ B}
    {T S : (C(I, E.Left) →L[ℂ] C(I, E.Left)) × (C(I, E.Right) →L[ℂ] C(I, E.Right))}
    (h₁ : ∀ x t, T.1 x t = S.1 x t) (h₂ : ∀ y t, T.2 y t = S.2 y t) : T = S :=
  Prod.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext (h₁ x))
    (ContinuousLinearMap.ext fun y => ContinuousMap.ext (h₂ y))

theorem pathOp_isModuleOperator (E : BanachPair ℂ B) (K : C(I, E.Operator))
    (hK : ∀ t, E.IsModuleOperator (K t)) : E.pathPair.IsModuleOperator (pathOp E K) where
  left_linear b (x : C(I, E.Left)) := ContinuousMap.ext fun t => (hK t).left_linear (b t) (x t)
  right_linear b (x : C(I, E.Right)) := ContinuousMap.ext fun t => (hK t).right_linear (b t) (x t)
  pairing (x : C(I, E.Left)) (y : C(I, E.Right)) := ContinuousMap.ext fun t =>
    (hK t).pairing (x t) (y t)

theorem pathOp_wconst_rankOne (E : BanachPair ℂ B) (φ : C(I, ℂ)) (x : E.Right) (y : E.Left) :
    pathOp E (weightedConstant φ (E.rankOne x y)) =
      E.pathPair.rankOne (constSection (𝕜 := ℂ) x) (weightedConstant φ y) := by
  apply pathPair_operator_ext
  · intro z t
    change (φ t • E.rankOne x y).1 (z t) = E.left (E.pairing (z t) x) (φ t • y)
    simp [map_smul]
  · intro z t
    change (φ t • E.rankOne x y).2 (z t) = E.right (E.pairing (φ t • y) (z t)) x
    simp [map_smul]

theorem pathOp_wconst_mem_compact (E : BanachPair ℂ B) (φ : C(I, ℂ)) {T : E.Operator}
    (hT : T ∈ E.compactOperators) :
    pathOp E (weightedConstant φ T) ∈ E.pathPair.compactOperators := by
  let F : E.Operator →L[ℂ] E.pathPair.Operator := (pathOp E).comp (wconstCLM φ)
  have hspan : Submodule.span ℂ (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤
      E.pathPair.compactOperators.comap F.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change pathOp E (weightedConstant φ (E.rankOne x y)) ∈ E.pathPair.compactOperators
    rw [pathOp_wconst_rankOne]
    exact E.pathPair.rankOne_mem_compact _ _
  exact Submodule.topologicalClosure_minimal _ hspan
    (E.pathPair.isClosed_compactOperators.preimage F.continuous) hT

theorem pathOp_mem_compact (E : BanachPair ℂ B) (K : C(I, E.Operator))
    (hK : ∀ t, K t ∈ E.compactOperators) : pathOp E K ∈ E.pathPair.compactOperators := by
  let ι : C(I, E.compactOperators) →L[ℂ] C(I, E.Operator) :=
    ContinuousLinearMap.compLeftContinuous ℂ I E.compactOperators.subtypeL
  let Φ : C(I, E.compactOperators) →L[ℂ] E.pathPair.Operator := (pathOp E).comp ι
  let M : Submodule ℂ C(I, E.compactOperators) := E.pathPair.compactOperators.comap Φ.toLinearMap
  have hM : IsClosed (M : Set C(I, E.compactOperators)) :=
    E.pathPair.isClosed_compactOperators.preimage Φ.continuous
  have hd := dense_weightedConstants (𝕜 := ℂ) (J := I) (V := E.compactOperators) (K := Set.univ)
    dense_univ
  have hsub : (Submodule.span ℂ {p : C(I, E.compactOperators) | ∃ (v : E.compactOperators)
      (_ : v ∈ Set.univ) (f : C(I, ℂ)), weightedConstant f v = p} : Set C(I, E.compactOperators)) ⊆ M := by
    intro p hp
    refine (Submodule.span_le.mpr ?_ : _ ≤ M) hp
    rintro _ ⟨v, -, f, rfl⟩
    have h : ι (weightedConstant f v) = weightedConstant f (v : E.Operator) :=
      ContinuousMap.ext fun _ => rfl
    change pathOp E (ι (weightedConstant f v)) ∈ E.pathPair.compactOperators
    rw [h]
    exact pathOp_wconst_mem_compact E f v.2
  let K' : C(I, E.compactOperators) := ⟨fun t => ⟨K t, hK t⟩, K.continuous.subtype_mk _⟩
  have hK' : K' ∈ M := closure_minimal hsub hM (hd K')
  have h : ι K' = K := ContinuousMap.ext fun _ => rfl
  change pathOp E (ι K') ∈ E.pathPair.compactOperators at hK'
  rwa [h] at hK'

end PathPair

section Density

variable {𝕜 : Type} [RCLike 𝕜] {B V : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem dense_pathSpan (act : B →L[𝕜] V →L[𝕜] V)
    (h : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, act b y = x} : Set V)) :
    Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set C(I, B)), ∃ y, sectionBilinear act b y = x} :
      Set C(I, V)) := by
  refine (dense_weightedConstants (𝕜 := 𝕜) (J := I) h).mono ?_
  intro p hp
  refine (Submodule.span_le.mpr ?_ : _ ≤ _) hp
  rintro _ ⟨v, hv, f, rfl⟩
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b, -, y, rfl⟩ := hv
    refine Submodule.subset_span ⟨weightedConstant f b, Set.mem_univ _, constSection (𝕜 := 𝕜) y, ?_⟩
    apply ContinuousMap.ext
    intro t
    change act (f t • b) y = f t • act b y
    rw [map_smul, smul_apply]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

theorem mem_closure_pathSpan_of_eval (act : B →L[𝕜] V →L[𝕜] V)
    (h : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, act b y = x} : Set V))
    (t : I) (ξ : C(I, V)) (hξ : ξ t = 0) :
    ξ ∈ (Submodule.span 𝕜 {x | ∃ b ∈ {b : C(I, B) | b t = 0}, ∃ y, sectionBilinear act b y = x}).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδξ⟩ : ∃ δ > 0, ∀ s : I, dist s t < δ → ‖ξ s‖ < ε / 2 := by
    obtain ⟨δ, hδ, h'⟩ := Metric.continuous_iff.mp ξ.continuous t (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have := h' s hs
    rwa [dist_eq_norm, hξ, sub_zero] at this
  obtain ⟨η, hη, hξη⟩ := Metric.mem_closure_iff.mp (dense_pathSpan act h ξ) (ε / 2) (by positivity)
  rw [dist_eq_norm] at hξη
  let r : C(I, ℝ) := ⟨fun s => min 1 (dist s t / δ),
    continuous_const.min ((continuous_id.dist continuous_const).div_const δ)⟩
  let φ : C(I, 𝕜) := ⟨fun s => (r s : 𝕜), RCLike.continuous_ofReal.comp r.continuous⟩
  have hr0 (s : I) : 0 ≤ r s := le_min zero_le_one (div_nonneg dist_nonneg hδ.le)
  have hr1 (s : I) : r s ≤ 1 := min_le_left _ _
  have hrt : r t = 0 := by
    change min 1 (dist t t / δ) = 0
    rw [dist_self, zero_div, min_eq_right zero_le_one]
  refine ⟨scalarPath φ η, ?_, ?_⟩
  · have key : ∀ η ∈ Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set C(I, B)), ∃ y, sectionBilinear act b y = x},
        scalarPath φ η ∈ Submodule.span 𝕜 {x | ∃ b ∈ {b : C(I, B) | b t = 0}, ∃ y, sectionBilinear act b y = x} := by
      intro η hη
      induction hη using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨b, -, y, rfl⟩ := hv
        refine Submodule.subset_span ⟨scalarPath φ b, ?_, y, ?_⟩
        · change (r t : 𝕜) • b t = 0
          rw [hrt, RCLike.ofReal_zero, zero_smul]
        · apply ContinuousMap.ext
          intro s
          change act (φ s • b s) (y s) = φ s • act (b s) (y s)
          rw [map_smul, smul_apply]
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
      | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
    exact key η hη
  · rw [dist_eq_norm]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun s => ?_
    have h1 : (1 - r s) * ‖ξ s‖ ≤ ε / 2 := by
      by_cases hs : dist s t < δ
      · exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr0 s])).trans (hδξ s hs).le
      · have : r s = 1 := min_eq_left ((one_le_div hδ).mpr (not_lt.mp hs))
        rw [this, sub_self, zero_mul]
        positivity
    have hs2 : ‖ξ s - η s‖ < ε / 2 := lt_of_le_of_lt ((ξ - η).norm_coe_le_norm s) hξη
    have h2 : r s * ‖ξ s - η s‖ < ε / 2 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hr1 s)) hs2
    have heq : (ξ - scalarPath φ η) s = ((1 - r s : ℝ) : 𝕜) • ξ s + (r s : 𝕜) • (ξ s - η s) := by
      change ξ s - (r s : 𝕜) • η s = _
      rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    calc ‖((1 - r s : ℝ) : 𝕜) • ξ s + (r s : 𝕜) • (ξ s - η s)‖
        ≤ ‖((1 - r s : ℝ) : 𝕜) • ξ s‖ + ‖(r s : 𝕜) • (ξ s - η s)‖ := norm_add_le _ _
      _ = (1 - r s) * ‖ξ s‖ + r s * ‖ξ s - η s‖ := by
        rw [norm_smul, norm_smul, RCLike.norm_of_nonneg (by linarith [hr1 s]),
          RCLike.norm_of_nonneg (hr0 s)]
      _ < ε := by linarith

end Density

section Cycle

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L : ContinuousLength G}

def BanachCycle.withOp (x : BanachCycle.{w} α β L) (T : x.E.Operator) (hmod : x.E.IsModuleOperator T)
    (hodd : composeOperator x.grading T = -composeOperator T x.grading)
    (hdef : x.cov.HasCompactDefects T)
    (hsq : ∀ a, composeOperator (composeOperator T T - operatorId x.E) (x.cov.sourceOperator a) ∈
      x.E.compactOperators) : BanachCycle.{w} α β L :=
  { x with op := T, op_module := hmod, op_odd := hodd, defects := hdef, square := hsq }

theorem BanachCycle.withOp_eq (x : BanachCycle.{w} α β L) {T : x.E.Operator} (hT : T = x.op)
    (hmod : x.E.IsModuleOperator T) (hodd : composeOperator x.grading T = -composeOperator T x.grading)
    (hdef : x.cov.HasCompactDefects T)
    (hsq : ∀ a, composeOperator (composeOperator T T - operatorId x.E) (x.cov.sourceOperator a) ∈
      x.E.compactOperators) : x.withOp T hmod hodd hdef hsq = x := by
  subst hT
  rfl

structure BanachCycle.OpPath (x : BanachCycle.{w} α β L) where
  op : C(I, x.E.Operator)
  module (t : I) : x.E.IsModuleOperator (op t)
  odd (t : I) : composeOperator x.grading (op t) = -composeOperator (op t) x.grading
  commutator (t : I) (a : A) : composeOperator (op t) (x.cov.sourceOperator a) -
    composeOperator (x.cov.sourceOperator a) (op t) ∈ x.E.compactOperators
  conj (t : I) (g : G) (a : A) :
    composeOperator (x.cov.group.translate g (op t) - op t) (x.cov.sourceOperator a) ∈ x.E.compactOperators
  conj_continuous (a : A) : Continuous (Function.uncurry fun (g : G) (t : I) =>
    composeOperator (x.cov.group.translate g (op t) - op t) (x.cov.sourceOperator a))
  square (t : I) (a : A) : composeOperator (composeOperator (op t) (op t) - operatorId x.E)
    (x.cov.sourceOperator a) ∈ x.E.compactOperators

namespace BanachCycle.OpPath

variable {x : BanachCycle.{w} α β L} (p : x.OpPath)

theorem defects (t : I) : x.cov.HasCompactDefects (p.op t) where
  commutator a := p.commutator t a
  localizedConjugate g a := p.conj t g a
  continuous_localizedConjugate a := (p.conj_continuous a).uncurry_right t

def fiber (t : I) : BanachCycle.{w} α β L :=
  x.withOp (p.op t) (p.module t) (p.odd t) (p.defects t) (p.square t)

def commutatorPath (a : A) : C(I, x.E.Operator) :=
  ⟨fun t => composeOperator (p.op t) (x.cov.sourceOperator a) -
      composeOperator (x.cov.sourceOperator a) (p.op t),
    (continuous_compose p.op.continuous continuous_const).sub
      (continuous_compose continuous_const p.op.continuous)⟩

def conjPath (g : G) (a : A) : C(I, x.E.Operator) :=
  ⟨fun t => composeOperator (x.cov.group.translate g (p.op t) - p.op t) (x.cov.sourceOperator a),
    (p.conj_continuous a).uncurry_left g⟩

def squarePath (a : A) : C(I, x.E.Operator) :=
  ⟨fun t => composeOperator (composeOperator (p.op t) (p.op t) - operatorId x.E) (x.cov.sourceOperator a),
    continuous_compose ((continuous_compose p.op.continuous p.op.continuous).sub continuous_const)
      continuous_const⟩

def pathOperator : x.E.pathPair.Operator := pathOp x.E p.op

theorem commutator_eq (a : A) :
    composeOperator p.pathOperator ((pathCovariance x.cov).sourceOperator a) -
      composeOperator ((pathCovariance x.cov).sourceOperator a) p.pathOperator =
      pathOp x.E (p.commutatorPath a) :=
  pathPair_operator_ext (fun _ _ => rfl) (fun _ _ => rfl)

theorem conj_eq (g : G) (a : A) :
    composeOperator ((pathCovariance x.cov).group.translate g p.pathOperator - p.pathOperator)
      ((pathCovariance x.cov).sourceOperator a) = pathOp x.E (p.conjPath g a) :=
  pathPair_operator_ext (fun _ _ => rfl) (fun _ _ => rfl)

theorem square_eq (a : A) :
    composeOperator (composeOperator p.pathOperator p.pathOperator - operatorId x.E.pathPair)
      ((pathCovariance x.cov).sourceOperator a) = pathOp x.E (p.squarePath a) :=
  pathPair_operator_ext (fun _ _ => rfl) (fun _ _ => rfl)

theorem pathDefects : (pathCovariance x.cov).HasCompactDefects p.pathOperator where
  commutator a := by
    rw [p.commutator_eq]
    exact pathOp_mem_compact x.E (p.commutatorPath a) fun t => p.commutator t a
  localizedConjugate g a := by
    rw [p.conj_eq]
    exact pathOp_mem_compact x.E (p.conjPath g a) fun t => p.conj t g a
  continuous_localizedConjugate a := by
    have hc : Continuous fun g => pathOp x.E (p.conjPath g a) := (pathOp x.E).continuous.comp
      (ContinuousMap.continuous_of_continuous_uncurry _ (p.conj_continuous a))
    exact hc.congr fun g => (p.conj_eq g a).symm

def cycle : BanachCycle.{w} α (sectionAction (J := I) β) L where
  E := x.E.pathPair
  cov := pathCovariance x.cov
  dense_left := dense_pathSpan x.E.left x.dense_left
  dense_right := dense_pathSpan x.E.right x.dense_right
  grading := constOp x.E x.grading
  grading_module := pathOp_isModuleOperator x.E _ fun _ => x.grading_module
  grading_sq := pathPair_operator_ext
    (fun ξ t => congrArg (fun T : x.E.Operator => T.1 (ξ t)) x.grading_sq)
    (fun y t => congrArg (fun T : x.E.Operator => T.2 (y t)) x.grading_sq)
  grading_source a := pathPair_operator_ext
    (fun ξ t => congrArg (fun T : x.E.Operator => T.1 (ξ t)) (x.grading_source a))
    (fun y t => congrArg (fun T : x.E.Operator => T.2 (y t)) (x.grading_source a))
  grading_translate g := pathPair_operator_ext
    (fun ξ t => congrArg (fun T : x.E.Operator => T.1 (ξ t)) (x.grading_translate g))
    (fun y t => congrArg (fun T : x.E.Operator => T.2 (y t)) (x.grading_translate g))
  op := p.pathOperator
  op_module := pathOp_isModuleOperator x.E _ p.module
  op_odd := pathPair_operator_ext
    (fun ξ t => congrArg (fun T : x.E.Operator => T.1 (ξ t)) (p.odd t))
    (fun y t => congrArg (fun T : x.E.Operator => T.2 (y t)) (p.odd t))
  defects := p.pathDefects
  square a := by
    rw [p.square_eq]
    exact pathOp_mem_compact x.E (p.squarePath a) fun t => p.square t a

def eval (t : I) : p.cycle.Evaluation t (p.fiber t) where
  left := (ContinuousMap.evalCLM ℂ t : C(I, x.E.Left) →L[ℂ] x.E.Left)
  right := (ContinuousMap.evalCLM ℂ t : C(I, x.E.Right) →L[ℂ] x.E.Right)
  left_surjective v := ⟨constSection (𝕜 := ℂ) v, rfl⟩
  right_surjective v := ⟨constSection (𝕜 := ℂ) v, rfl⟩
  left_ker ξ hξ := mem_closure_pathSpan_of_eval x.E.left x.dense_left t ξ hξ
  right_ker y hy := mem_closure_pathSpan_of_eval x.E.right x.dense_right t y hy
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing _ _ := rfl
  left_group _ _ := rfl
  right_group _ _ := rfl
  left_source _ _ := rfl
  right_source _ _ := rfl
  left_grading _ := rfl
  right_grading _ := rfl
  left_op _ := rfl
  right_op _ := rfl

def homotopy : BanachHomotopy (p.fiber 0) (p.fiber 1) := ⟨p.cycle, p.eval 0, p.eval 1⟩

end BanachCycle.OpPath

end Cycle

end Bost.Lafforgue
