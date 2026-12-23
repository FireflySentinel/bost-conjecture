module

public import Bost.Lafforgue.Banach.Cone

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w

section Actions

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  {V W M : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup M] [NormedSpace 𝕜 M]

theorem action_inv_apply_apply (ρ : WeightedAction (𝕜 := 𝕜) L V) (g : G) (v : V) :
    ρ.action g⁻¹ (ρ.action g v) = v := by
  change (ρ.action g⁻¹ * ρ.action g) v = v
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

theorem action_apply_inv_apply (ρ : WeightedAction (𝕜 := 𝕜) L V) (g : G) (v : V) :
    ρ.action g (ρ.action g⁻¹ v) = v := by
  change (ρ.action g * ρ.action g⁻¹) v = v
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

def prodAction (ρ₁ : WeightedAction (𝕜 := 𝕜) L V) (ρ₂ : WeightedAction (𝕜 := 𝕜) L W) :
    WeightedAction (𝕜 := 𝕜) L (V × W) where
  action :=
    { toFun := fun g => (ρ₁.action g).prodCongr (ρ₂.action g)
      map_one' := ContinuousLinearEquiv.ext (funext fun p => by
        change (ρ₁.action 1 p.1, ρ₂.action 1 p.2) = p
        rw [map_one, map_one]
        rfl)
      map_mul' := fun g k => ContinuousLinearEquiv.ext (funext fun p => by
        change (ρ₁.action (g * k) p.1, ρ₂.action (g * k) p.2) =
          (ρ₁.action g (ρ₁.action k p.1), ρ₂.action g (ρ₂.action k p.2))
        rw [map_mul, map_mul]
        rfl) }
  continuous_orbit p := (ρ₁.continuous_orbit p.1).prodMk (ρ₂.continuous_orbit p.2)
  growth g p := by
    change max ‖ρ₁.action g p.1‖ ‖ρ₂.action g p.2‖ ≤ L.weight g * max ‖p.1‖ ‖p.2‖
    rw [mul_max_of_nonneg _ _ (show 0 ≤ L.weight g from (Real.exp_pos _).le)]
    exact max_le_max (ρ₁.growth g p.1) (ρ₂.growth g p.2)

@[simp] theorem prodAction_apply (ρ₁ : WeightedAction (𝕜 := 𝕜) L V) (ρ₂ : WeightedAction (𝕜 := 𝕜) L W)
    (g : G) (p : V × W) : (prodAction ρ₁ ρ₂).action g p = (ρ₁.action g p.1, ρ₂.action g p.2) :=
  rfl

def coneRestrictAction (ρ : WeightedAction (𝕜 := 𝕜) L M) (p : Submodule 𝕜 M)
    (hp : ∀ g, ∀ x ∈ p, ρ.action g x ∈ p) : WeightedAction (𝕜 := 𝕜) L p where
  action :=
    { toFun := fun g => ContinuousLinearEquiv.equivOfInverse
        (coneRestrictCLM p (ρ.action g : M →L[𝕜] M) (hp g))
        (coneRestrictCLM p (ρ.action g⁻¹ : M →L[𝕜] M) (hp g⁻¹))
        (fun x => Subtype.ext (action_inv_apply_apply ρ g x.1))
        (fun x => Subtype.ext (action_apply_inv_apply ρ g x.1))
      map_one' := ContinuousLinearEquiv.ext (funext fun x => Subtype.ext (by
        change ρ.action 1 x.1 = x.1
        rw [map_one]
        rfl))
      map_mul' := fun g k => ContinuousLinearEquiv.ext (funext fun x => Subtype.ext (by
        change ρ.action (g * k) x.1 = ρ.action g (ρ.action k x.1)
        rw [map_mul]
        rfl)) }
  continuous_orbit x := (ρ.continuous_orbit x.1).subtype_mk _
  growth g x := ρ.growth g x.1

@[simp] theorem coneRestrictAction_apply (ρ : WeightedAction (𝕜 := 𝕜) L M) (p : Submodule 𝕜 M)
    (hp : ∀ g, ∀ x ∈ p, ρ.action g x ∈ p) (g : G) (x : p) :
    ((coneRestrictAction ρ p hp).action g x : M) = ρ.action g x :=
  rfl

end Actions

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {L : ContinuousLength G}

structure CycleMap (X Y : BanachCycle.{w} α β L) extends PairMap X.E Y.E where
  left_group (g : G) (ξ : X.E.Left) :
    left (X.cov.group.leftAction.action g ξ) = Y.cov.group.leftAction.action g (left ξ)
  right_group (g : G) (x : X.E.Right) :
    right (X.cov.group.rightAction.action g x) = Y.cov.group.rightAction.action g (right x)
  left_source (a : A) (ξ : X.E.Left) : left (X.cov.left a ξ) = Y.cov.left a (left ξ)
  right_source (a : A) (x : X.E.Right) :
    right (X.cov.right.representation a x) = Y.cov.right.representation a (right x)
  left_grading (ξ : X.E.Left) : left (X.grading.1 ξ) = Y.grading.1 (left ξ)
  right_grading (x : X.E.Right) : right (X.grading.2 x) = Y.grading.2 (right x)
  left_op (ξ : X.E.Left) : left (X.op.1 ξ) = Y.op.1 (left ξ)
  right_op (x : X.E.Right) : right (X.op.2 x) = Y.op.2 (right x)

variable {X Y : BanachCycle.{w} α β L} (u : CycleMap X Y)

@[simp] theorem conePair_left_fst (b : C(I, B)) (p : (conePair u.toPairMap).Left) (t : I) :
    ((conePair u.toPairMap).left b p).1.1 t = Y.E.left (b t) (p.1.1 t) :=
  rfl

@[simp] theorem conePair_left_snd (b : C(I, B)) (p : (conePair u.toPairMap).Left) :
    ((conePair u.toPairMap).left b p).1.2 = X.E.left (b 0) p.1.2 :=
  rfl

@[simp] theorem conePair_right_fst (b : C(I, B)) (p : (conePair u.toPairMap).Right) (t : I) :
    ((conePair u.toPairMap).right b p).1.1 t = Y.E.right (b t) (p.1.1 t) :=
  rfl

@[simp] theorem conePair_right_snd (b : C(I, B)) (p : (conePair u.toPairMap).Right) :
    ((conePair u.toPairMap).right b p).1.2 = X.E.right (b 0) p.1.2 :=
  rfl

@[simp] theorem conePair_pairing (ξ : (conePair u.toPairMap).Left) (x : (conePair u.toPairMap).Right)
    (t : I) : (conePair u.toPairMap).pairing ξ x t = Y.E.pairing (ξ.1.1 t) (x.1.1 t) :=
  rfl

def coneLeftAction : WeightedAction (𝕜 := 𝕜) L (conePair u.toPairMap).Left :=
  coneRestrictAction (prodAction (pathWeightedAction Y.cov.group.leftAction) X.cov.group.leftAction)
    (coneSub u.left) fun g p hp => by
      rw [mem_coneSub] at hp ⊢
      change Y.cov.group.leftAction.action g (p.1 0) = u.left (X.cov.group.leftAction.action g p.2)
      rw [hp, u.left_group]

def coneRightAction : WeightedAction (𝕜 := 𝕜) L (conePair u.toPairMap).Right :=
  coneRestrictAction (prodAction (pathWeightedAction Y.cov.group.rightAction) X.cov.group.rightAction)
    (coneSub u.right) fun g p hp => by
      rw [mem_coneSub] at hp ⊢
      change Y.cov.group.rightAction.action g (p.1 0) = u.right (X.cov.group.rightAction.action g p.2)
      rw [hp, u.right_group]

@[simp] theorem coneLeftAction_fst (g : G) (p : (conePair u.toPairMap).Left) (t : I) :
    ((coneLeftAction u).action g p).1.1 t =
      Y.cov.group.leftAction.action g (p.1.1 t) :=
  rfl

@[simp] theorem coneLeftAction_snd (g : G) (p : (conePair u.toPairMap).Left) :
    ((coneLeftAction u).action g p).1.2 =
      X.cov.group.leftAction.action g p.1.2 :=
  rfl

@[simp] theorem coneRightAction_fst (g : G) (p : (conePair u.toPairMap).Right) (t : I) :
    ((coneRightAction u).action g p).1.1 t =
      Y.cov.group.rightAction.action g (p.1.1 t) :=
  rfl

@[simp] theorem coneRightAction_snd (g : G) (p : (conePair u.toPairMap).Right) :
    ((coneRightAction u).action g p).1.2 =
      X.cov.group.rightAction.action g p.1.2 :=
  rfl

def coneGroup : WeightedBanachPairAction L (conePair u.toPairMap) (sectionAction (J := I) β).toMonoidHom where
  leftAction := coneLeftAction u
  rightAction := coneRightAction u
  left_compatible g b p := Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => Y.cov.group.left_compatible g (b t) (p.1.1 t))
    (X.cov.group.left_compatible g (b 0) p.1.2))
  right_compatible g b p := Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => Y.cov.group.right_compatible g (b t) (p.1.1 t))
    (X.cov.group.right_compatible g (b 0) p.1.2))
  pairing_compatible g ξ x := ContinuousMap.ext fun t =>
    Y.cov.group.pairing_compatible g (ξ.1.1 t) (x.1.1 t)

theorem cone_norm_prodMap_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] (f : V →L[𝕜] V) (g : W →L[𝕜] W) : ‖f.prodMap g‖ ≤ max ‖f‖ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun p => by
    change max ‖f p.1‖ ‖g p.2‖ ≤ max ‖f‖ ‖g‖ * max ‖p.1‖ ‖p.2‖
    exact max_le
      ((f.le_opNorm _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
        (le_max_of_le_left (norm_nonneg _))))
      ((g.le_opNorm _).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
        (le_max_of_le_left (norm_nonneg _))))

theorem coneRepresentation_mem (a : A) : ∀ p ∈ coneSub u.right,
    (pw (Y.cov.right.representation a)).prodMap (X.cov.right.representation a) p ∈
      coneSub u.right := by
  intro p hp
  rw [mem_coneSub] at hp ⊢
  change Y.cov.right.representation a (p.1 0) = u.right (X.cov.right.representation a p.2)
  rw [hp, u.right_source]

def coneRepresentation : A →ₙₐ[𝕜] ((conePair u.toPairMap).Right →L[𝕜] (conePair u.toPairMap).Right) where
  toFun a := coneRestrictCLM (coneSub u.right)
    ((pw (Y.cov.right.representation a)).prodMap (X.cov.right.representation a))
    (coneRepresentation_mem u a)
  map_smul' c a := ContinuousLinearMap.ext fun p => Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => by
      change Y.cov.right.representation (c • a) (p.1.1 t) = c • Y.cov.right.representation a (p.1.1 t)
      rw [map_smul]
      rfl)
    (by
      change X.cov.right.representation (c • a) p.1.2 = c • X.cov.right.representation a p.1.2
      rw [map_smul]
      rfl))
  map_zero' := ContinuousLinearMap.ext fun p => Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => by
      change Y.cov.right.representation 0 (p.1.1 t) = 0
      rw [map_zero]
      rfl)
    (by
      change X.cov.right.representation 0 p.1.2 = 0
      rw [map_zero]
      rfl))
  map_add' a b := ContinuousLinearMap.ext fun p => Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => by
      change Y.cov.right.representation (a + b) (p.1.1 t) =
        Y.cov.right.representation a (p.1.1 t) + Y.cov.right.representation b (p.1.1 t)
      rw [map_add]
      rfl)
    (by
      change X.cov.right.representation (a + b) p.1.2 =
        X.cov.right.representation a p.1.2 + X.cov.right.representation b p.1.2
      rw [map_add]
      rfl))
  map_mul' a b := ContinuousLinearMap.ext fun p => Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => by
      change Y.cov.right.representation (a * b) (p.1.1 t) =
        Y.cov.right.representation a (Y.cov.right.representation b (p.1.1 t))
      rw [map_mul]
      rfl)
    (by
      change X.cov.right.representation (a * b) p.1.2 =
        X.cov.right.representation a (X.cov.right.representation b p.1.2)
      rw [map_mul]
      rfl))

theorem coneLeftRep_mem (a : A) : ∀ p ∈ coneSub u.left,
    (ContinuousLinearMap.prodMapL 𝕜 _ _ _ _ ∘L ((pw ∘L Y.cov.left).prod X.cov.left)) a p ∈
      coneSub u.left := by
  intro p hp
  rw [mem_coneSub] at hp ⊢
  change Y.cov.left a (p.1 0) = u.left (X.cov.left a p.2)
  rw [hp, u.left_source]

def coneLeftRep : A →L[𝕜] (conePair u.toPairMap).Left →L[𝕜] (conePair u.toPairMap).Left :=
  restrictFamily (coneSub u.left)
    (ContinuousLinearMap.prodMapL 𝕜 _ _ _ _ ∘L ((pw ∘L Y.cov.left).prod X.cov.left))
    (coneLeftRep_mem u)

theorem coneLeftRep_norm_le (a : A) : ‖coneLeftRep u a‖ ≤ ‖a‖ := by
  change ‖coneRestrictCLM (coneSub u.left) ((pw (Y.cov.left a)).prodMap (X.cov.left a))
    (coneLeftRep_mem u a)‖ ≤ ‖a‖
  exact (norm_coneRestrictCLM_le _ _ _).trans ((cone_norm_prodMap_le _ _).trans
    (max_le ((norm_pw_le _).trans (Y.cov.left_bound a)) (X.cov.left_bound a)))

theorem coneRepresentation_norm_le (a : A) : ‖coneRepresentation u a‖ ≤ ‖a‖ := by
  change ‖coneRestrictCLM (coneSub u.right)
    ((pw (Y.cov.right.representation a)).prodMap (X.cov.right.representation a))
    (coneRepresentation_mem u a)‖ ≤ ‖a‖
  exact (norm_coneRestrictCLM_le _ _ _).trans ((cone_norm_prodMap_le _ _).trans
    (max_le ((norm_pw_le _).trans (Y.cov.right.representation_bound a))
      (X.cov.right.representation_bound a)))

def coneCovariance : WeightedPairedCovariance α (sectionAction (J := I) β) L (conePair u.toPairMap) where
  group := coneGroup u
  right :=
    { action := coneRightAction u
      representation := coneRepresentation u
      representation_bound := coneRepresentation_norm_le u
      covariant := fun g a p => Subtype.ext (Prod.ext
        (ContinuousMap.ext fun t => by
          have h := Y.cov.right.covariant g a (p.1.1 t)
          rw [Y.cov.right_group] at h
          exact h)
        (by
          have h := X.cov.right.covariant g a p.1.2
          rw [X.cov.right_group] at h
          exact h)) }
  right_group := rfl
  left := coneLeftRep u
  left_bound := coneLeftRep_norm_le u
  left_mul a b p := Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Y.cov.left_mul a b (p.1.1 t))
    (X.cov.left_mul a b p.1.2))
  left_covariance g a p := Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => Y.cov.left_covariance g a (p.1.1 t))
    (X.cov.left_covariance g a p.1.2))
  module_operator a :=
    { left_linear := fun b p => Subtype.ext (Prod.ext
        (ContinuousMap.ext fun t => (Y.cov.module_operator a).left_linear (b t) (p.1.1 t))
        ((X.cov.module_operator a).left_linear (b 0) p.1.2))
      right_linear := fun b p => Subtype.ext (Prod.ext
        (ContinuousMap.ext fun t => (Y.cov.module_operator a).right_linear (b t) (p.1.1 t))
        ((X.cov.module_operator a).right_linear (b 0) p.1.2))
      pairing := fun ξ x => ContinuousMap.ext fun t => (Y.cov.module_operator a).pairing (ξ.1.1 t) (x.1.1 t) }

def interSub : Submodule 𝕜 (Y.E.Operator × X.E.Operator) where
  carrier := {P | (∀ ξ, P.1.1 (u.left ξ) = u.left (P.2.1 ξ)) ∧ ∀ x, P.1.2 (u.right x) = u.right (P.2.2 x)}
  add_mem' {P Q} hP hQ := ⟨fun ξ => by
      change P.1.1 (u.left ξ) + Q.1.1 (u.left ξ) = u.left (P.2.1 ξ + Q.2.1 ξ)
      rw [map_add, hP.1, hQ.1], fun x => by
      change P.1.2 (u.right x) + Q.1.2 (u.right x) = u.right (P.2.2 x + Q.2.2 x)
      rw [map_add, hP.2, hQ.2]⟩
  zero_mem' := ⟨fun _ => (map_zero u.left).symm, fun _ => (map_zero u.right).symm⟩
  smul_mem' c P hP := ⟨fun ξ => by
      change c • P.1.1 (u.left ξ) = u.left (c • P.2.1 ξ)
      rw [map_smul, hP.1], fun x => by
      change c • P.1.2 (u.right x) = u.right (c • P.2.2 x)
      rw [map_smul, hP.2]⟩

theorem isClosed_interSub : IsClosed (interSub u : Set (Y.E.Operator × X.E.Operator)) := by
  have h1 : IsClosed {P : Y.E.Operator × X.E.Operator | ∀ ξ, P.1.1 (u.left ξ) = u.left (P.2.1 ξ)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_eq
      ((ContinuousLinearMap.apply 𝕜 Y.E.Left (u.left ξ)).continuous.comp (continuous_fst.comp continuous_fst))
      (u.left.continuous.comp
        ((ContinuousLinearMap.apply 𝕜 X.E.Left ξ).continuous.comp (continuous_fst.comp continuous_snd)))
  have h2 : IsClosed {P : Y.E.Operator × X.E.Operator | ∀ x, P.1.2 (u.right x) = u.right (P.2.2 x)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      ((ContinuousLinearMap.apply 𝕜 Y.E.Right (u.right x)).continuous.comp (continuous_snd.comp continuous_fst))
      (u.right.continuous.comp
        ((ContinuousLinearMap.apply 𝕜 X.E.Right x).continuous.comp (continuous_snd.comp continuous_snd)))
  exact h1.inter h2

theorem coneOp_left_mem (P : interSub u) :
    ∀ p ∈ coneSub u.left, (pw P.1.1.1).prodMap P.1.2.1 p ∈ coneSub u.left := by
  intro p hp
  rw [mem_coneSub] at hp ⊢
  change P.1.1.1 (p.1 0) = u.left (P.1.2.1 p.2)
  rw [hp, P.2.1]

theorem coneOp_right_mem (P : interSub u) :
    ∀ p ∈ coneSub u.right, (pw P.1.1.2).prodMap P.1.2.2 p ∈ coneSub u.right := by
  intro p hp
  rw [mem_coneSub] at hp ⊢
  change P.1.1.2 (p.1 0) = u.right (P.1.2.2 p.2)
  rw [hp, P.2.2]

def coneOpFun (P : interSub u) : (conePair u.toPairMap).Operator :=
  (coneRestrictCLM (coneSub u.left) ((pw P.1.1.1).prodMap P.1.2.1) (coneOp_left_mem u P),
    coneRestrictCLM (coneSub u.right) ((pw P.1.1.2).prodMap P.1.2.2) (coneOp_right_mem u P))

theorem norm_coneOpFun_le (P : interSub u) : ‖coneOpFun u P‖ ≤ ‖P‖ := by
  have h1 : ‖P.1.1‖ ≤ ‖P‖ := (norm_fst_le _).trans (Submodule.norm_coe P).le
  have h2 : ‖P.1.2‖ ≤ ‖P‖ := (norm_snd_le _).trans (Submodule.norm_coe P).le
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · exact (norm_coneRestrictCLM_le _ _ (coneOp_left_mem u P)).trans ((cone_norm_prodMap_le _ _).trans
      (max_le ((norm_pw_le _).trans ((norm_fst_le _).trans h1)) ((norm_fst_le _).trans h2)))
  · exact (norm_coneRestrictCLM_le _ _ (coneOp_right_mem u P)).trans ((cone_norm_prodMap_le _ _).trans
      (max_le ((norm_pw_le _).trans ((norm_snd_le _).trans h1)) ((norm_snd_le _).trans h2)))

theorem coneOperator_ext {T S : (conePair u.toPairMap).Operator}
    (h1 : ∀ p t, (T.1 p).1.1 t = (S.1 p).1.1 t) (h2 : ∀ p, (T.1 p).1.2 = (S.1 p).1.2)
    (h3 : ∀ p t, (T.2 p).1.1 t = (S.2 p).1.1 t) (h4 : ∀ p, (T.2 p).1.2 = (S.2 p).1.2) : T = S :=
  Prod.ext (ContinuousLinearMap.ext fun p => Subtype.ext (Prod.ext (ContinuousMap.ext (h1 p)) (h2 p)))
    (ContinuousLinearMap.ext fun p => Subtype.ext (Prod.ext (ContinuousMap.ext (h3 p)) (h4 p)))

def coneOp : interSub u →L[𝕜] (conePair u.toPairMap).Operator :=
  LinearMap.mkContinuous
    { toFun := coneOpFun u
      map_add' := fun _ _ => coneOperator_ext u (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      map_smul' := fun _ _ => coneOperator_ext u (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) }
    1 fun P => by
      rw [one_mul]
      exact norm_coneOpFun_le u P

theorem coneOp_isModule (P : interSub u) (hY : Y.E.IsModuleOperator P.1.1) (hX : X.E.IsModuleOperator P.1.2) :
    (conePair u.toPairMap).IsModuleOperator (coneOp u P) where
  left_linear b p := Subtype.ext (Prod.ext (ContinuousMap.ext fun t => hY.left_linear (b t) (p.1.1 t))
    (hX.left_linear (b 0) p.1.2))
  right_linear b p := Subtype.ext (Prod.ext (ContinuousMap.ext fun t => hY.right_linear (b t) (p.1.1 t))
    (hX.right_linear (b 0) p.1.2))
  pairing p q := ContinuousMap.ext fun t => hY.pairing (p.1.1 t) (q.1.1 t)

def iComp (P Q : interSub u) : interSub u :=
  ⟨(composeOperator P.1.1 Q.1.1, composeOperator P.1.2 Q.1.2), fun ξ => by
    change Q.1.1.1 (P.1.1.1 (u.left ξ)) = u.left (Q.1.2.1 (P.1.2.1 ξ))
    rw [P.2.1, Q.2.1], fun x => by
    change P.1.1.2 (Q.1.1.2 (u.right x)) = u.right (P.1.2.2 (Q.1.2.2 x))
    rw [Q.2.2, P.2.2]⟩

def iSource (a : A) : interSub u :=
  ⟨(Y.cov.sourceOperator a, X.cov.sourceOperator a), fun ξ => (u.left_source a ξ).symm,
    fun x => (u.right_source a x).symm⟩

def iOp : interSub u := ⟨(Y.op, X.op), fun ξ => (u.left_op ξ).symm, fun x => (u.right_op x).symm⟩

def iGrading : interSub u :=
  ⟨(Y.grading, X.grading), fun ξ => (u.left_grading ξ).symm, fun x => (u.right_grading x).symm⟩

def iId : interSub u := ⟨(operatorId Y.E, operatorId X.E), fun _ => rfl, fun _ => rfl⟩

def iTrans (g : G) (P : interSub u) : interSub u :=
  ⟨(Y.cov.group.translate g P.1.1, X.cov.group.translate g P.1.2), fun ξ => by
    change Y.cov.group.leftAction.action g (P.1.1.1 (Y.cov.group.leftAction.action g⁻¹ (u.left ξ))) =
      u.left (X.cov.group.leftAction.action g (P.1.2.1 (X.cov.group.leftAction.action g⁻¹ ξ)))
    rw [← u.left_group, P.2.1, u.left_group], fun x => by
    change Y.cov.group.rightAction.action g (P.1.1.2 (Y.cov.group.rightAction.action g⁻¹ (u.right x))) =
      u.right (X.cov.group.rightAction.action g (P.1.2.2 (X.cov.group.rightAction.action g⁻¹ x)))
    rw [← u.right_group, P.2.2, u.right_group]⟩

def jointRankOne (q : X.E.Right × X.E.Left) : Y.E.Operator × X.E.Operator :=
  (Y.E.rankOne (u.right q.1) (u.left q.2), X.E.rankOne q.1 q.2)

theorem jointRankOne_mem (q : X.E.Right × X.E.Left) : jointRankOne u q ∈ interSub u :=
  ⟨fun ξ => by
    change Y.E.left (Y.E.pairing (u.left ξ) (u.right q.1)) (u.left q.2) =
      u.left (X.E.left (X.E.pairing ξ q.1) q.2)
    rw [u.left_coeff, u.pairing], fun x => by
    change Y.E.right (Y.E.pairing (u.left q.2) (u.right x)) (u.right q.1) =
      u.right (X.E.right (X.E.pairing q.2 x) q.1)
    rw [u.right_coeff, u.pairing]⟩

def jointCompact : Submodule 𝕜 (Y.E.Operator × X.E.Operator) :=
  (Submodule.span 𝕜 (Set.range (jointRankOne u))).topologicalClosure

theorem coneOp_iComp (P Q : interSub u) :
    coneOp u (iComp u P Q) = composeOperator (coneOp u P) (coneOp u Q) :=
  coneOperator_ext u (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

theorem coneOp_iSource (a : A) : coneOp u (iSource u a) = (coneCovariance u).sourceOperator a :=
  coneOperator_ext u (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

theorem coneOp_iId : coneOp u (iId u) = operatorId (conePair u.toPairMap) :=
  coneOperator_ext u (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

theorem coneOp_iTrans (g : G) (P : interSub u) :
    coneOp u (iTrans u g P) = (coneCovariance u).group.translate g (coneOp u P) :=
  coneOperator_ext u (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

theorem coneOp_jointRankOne (q : X.E.Right × X.E.Left) :
    coneOp u ⟨jointRankOne u q, jointRankOne_mem u q⟩ =
      (conePair u.toPairMap).rankOne (coneConst u.right q.1) (coneConst u.left q.2) := by
  refine coneOperator_ext u (fun _ _ => rfl) (fun p => ?_) (fun _ _ => rfl) (fun p => ?_)
  · change X.E.left (X.E.pairing p.1.2 q.1) q.2 = X.E.left (Y.E.pairing (p.1.1 0) (u.right q.1)) q.2
    rw [mem_coneSub.mp p.2, u.pairing]
  · change X.E.right (X.E.pairing q.2 p.1.2) q.1 = X.E.right (Y.E.pairing (u.left q.2) (p.1.1 0)) q.1
    rw [mem_coneSub.mp p.2, u.pairing]

theorem coneOp_mem_compact (P : interSub u) (hP : (P : Y.E.Operator × X.E.Operator) ∈ jointCompact u) :
    coneOp u P ∈ (conePair u.toPairMap).compactOperators := by
  let S : Submodule 𝕜 (Y.E.Operator × X.E.Operator) :=
    ((conePair u.toPairMap).compactOperators.comap (coneOp u).toLinearMap).map (interSub u).subtype
  have hS : IsClosed (S : Set (Y.E.Operator × X.E.Operator)) := by
    rw [Submodule.map_coe]
    exact (isClosed_interSub u).isClosedEmbedding_subtypeVal.isClosedMap _
      ((conePair u.toPairMap).isClosed_compactOperators.preimage (coneOp u).continuous)
  have hspan : Submodule.span 𝕜 (Set.range (jointRankOne u)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    refine ⟨⟨jointRankOne u q, jointRankOne_mem u q⟩, ?_, rfl⟩
    show coneOp u ⟨jointRankOne u q, jointRankOne_mem u q⟩ ∈ (conePair u.toPairMap).compactOperators
    rw [coneOp_jointRankOne]
    exact (conePair u.toPairMap).rankOne_mem_compact _ _
  obtain ⟨Q, hQ, hQP⟩ := Submodule.topologicalClosure_minimal _ hspan hS hP
  rw [show P = Q from Subtype.ext hQP.symm]
  exact hQ

structure CycleMap.JointCompact : Prop where
  commutator (a : A) : (composeOperator Y.op (Y.cov.sourceOperator a) -
      composeOperator (Y.cov.sourceOperator a) Y.op,
    composeOperator X.op (X.cov.sourceOperator a) - composeOperator (X.cov.sourceOperator a) X.op) ∈
      jointCompact u
  localizedConjugate (g : G) (a : A) :
    (composeOperator (Y.cov.group.translate g Y.op - Y.op) (Y.cov.sourceOperator a),
      composeOperator (X.cov.group.translate g X.op - X.op) (X.cov.sourceOperator a)) ∈ jointCompact u
  square (a : A) : (composeOperator (composeOperator Y.op Y.op - operatorId Y.E) (Y.cov.sourceOperator a),
    composeOperator (composeOperator X.op X.op - operatorId X.E) (X.cov.sourceOperator a)) ∈ jointCompact u

variable {u}

theorem coneOp_localizedConjugate (g : G) (a : A) :
    coneOp u (iComp u (iTrans u g (iOp u) - iOp u) (iSource u a)) =
      composeOperator ((coneCovariance u).group.translate g (coneOp u (iOp u)) - coneOp u (iOp u))
        ((coneCovariance u).sourceOperator a) := by
  rw [coneOp_iComp, map_sub (coneOp u), coneOp_iTrans, coneOp_iSource]

theorem cone_defects (hu : u.JointCompact) : (coneCovariance u).HasCompactDefects (coneOp u (iOp u)) where
  commutator a := by
    rw [← coneOp_iSource, ← coneOp_iComp, ← coneOp_iComp, ← map_sub]
    exact coneOp_mem_compact u _ (hu.commutator a)
  localizedConjugate g a := by
    rw [← coneOp_localizedConjugate]
    exact coneOp_mem_compact u _ (hu.localizedConjugate g a)
  continuous_localizedConjugate a := by
    have hc : Continuous fun g => iComp u (iTrans u g (iOp u) - iOp u) (iSource u a) :=
      continuous_induced_rng.mpr
        ((Y.defects.continuous_localizedConjugate a).prodMk (X.defects.continuous_localizedConjugate a))
    exact ((coneOp u).continuous.comp hc).congr fun g => coneOp_localizedConjugate (u := u) g a

def BanachCycle.cone (hu : u.JointCompact) : BanachCycle.{w} α (sectionAction (J := I) β) L where
  E := conePair u.toPairMap
  cov := coneCovariance u
  dense_left := dense_coneSpan Y.E.left X.E.left u.left u.left_coeff Y.dense_left X.dense_left
  dense_right := dense_coneSpan Y.E.right X.E.right u.right u.right_coeff Y.dense_right X.dense_right
  grading := coneOp u (iGrading u)
  grading_module := coneOp_isModule u _ Y.grading_module X.grading_module
  grading_sq := by
    rw [← coneOp_iComp, ← coneOp_iId]
    exact congrArg (coneOp u) (Subtype.ext (Prod.ext Y.grading_sq X.grading_sq))
  grading_source a := by
    rw [← coneOp_iSource, ← coneOp_iComp, ← coneOp_iComp]
    exact congrArg (coneOp u) (Subtype.ext (Prod.ext (Y.grading_source a) (X.grading_source a)))
  grading_translate g := by
    rw [← coneOp_iTrans]
    exact congrArg (coneOp u) (Subtype.ext (Prod.ext (Y.grading_translate g) (X.grading_translate g)))
  op := coneOp u (iOp u)
  op_module := coneOp_isModule u _ Y.op_module X.op_module
  op_odd := by
    rw [← coneOp_iComp, ← coneOp_iComp, ← map_neg]
    exact congrArg (coneOp u) (Subtype.ext (Prod.ext Y.op_odd X.op_odd))
  defects := cone_defects hu
  square a := by
    rw [← coneOp_iSource, ← coneOp_iId, ← coneOp_iComp, ← map_sub, ← coneOp_iComp]
    exact coneOp_mem_compact u _ (hu.square a)

def coneEval0 (hu : u.JointCompact) : (BanachCycle.cone hu).Evaluation 0 X where
  left := (ContinuousLinearMap.snd 𝕜 _ _).comp (coneSub u.left).subtypeL
  right := (ContinuousLinearMap.snd 𝕜 _ _).comp (coneSub u.right).subtypeL
  left_surjective ξ := ⟨coneConst u.left ξ, rfl⟩
  right_surjective x := ⟨coneConst u.right x, rfl⟩
  left_ker ξ hξ := coneSpan_ker0 Y.E.left X.E.left u.left u.left_coeff Y.dense_left ξ hξ
  right_ker x hx := coneSpan_ker0 Y.E.right X.E.right u.right u.right_coeff Y.dense_right x hx
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing ξ x := by
    change X.E.pairing ξ.1.2 x.1.2 = Y.E.pairing (ξ.1.1 0) (x.1.1 0)
    rw [mem_coneSub.mp ξ.2, mem_coneSub.mp x.2, u.pairing]
  left_group _ _ := rfl
  right_group _ _ := rfl
  left_source _ _ := rfl
  right_source _ _ := rfl
  left_grading _ := rfl
  right_grading _ := rfl
  left_op _ := rfl
  right_op _ := rfl

def coneEval1 (hu : u.JointCompact) : (BanachCycle.cone hu).Evaluation 1 Y where
  left := (ContinuousMap.evalCLM 𝕜 (1 : I)).comp
    ((ContinuousLinearMap.fst 𝕜 _ _).comp (coneSub u.left).subtypeL)
  right := (ContinuousMap.evalCLM 𝕜 (1 : I)).comp
    ((ContinuousLinearMap.fst 𝕜 _ _).comp (coneSub u.right).subtypeL)
  left_surjective v := ⟨⟨(wconstCLM (coeI (𝕜 := 𝕜)) v, 0), by
    rw [mem_coneSub]
    change coeI (𝕜 := 𝕜) 0 • v = u.left 0
    simp [coeI]⟩, by
    change coeI (𝕜 := 𝕜) 1 • v = v
    simp [coeI]⟩
  right_surjective v := ⟨⟨(wconstCLM (coeI (𝕜 := 𝕜)) v, 0), by
    rw [mem_coneSub]
    change coeI (𝕜 := 𝕜) 0 • v = u.right 0
    simp [coeI]⟩, by
    change coeI (𝕜 := 𝕜) 1 • v = v
    simp [coeI]⟩
  left_ker ξ hξ := coneSpan_ker1 Y.E.left X.E.left u.left u.left_coeff Y.dense_left X.dense_left ξ hξ
  right_ker x hx := coneSpan_ker1 Y.E.right X.E.right u.right u.right_coeff Y.dense_right X.dense_right x hx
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

def CycleMap.homotopy (hu : u.JointCompact) : BanachHomotopy X Y :=
  ⟨BanachCycle.cone hu, coneEval0 hu, coneEval1 hu⟩

end Bost.Lafforgue
