module

public import Bost.Statement.Algebra
public import Bost.Analytic.C0OpenClosed
public import Bost.KK.RealCStar.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

namespace Bost.MeyerNest.Cone

open CategoryTheory unitInterval Analytic
open scoped ZeroAtInfty

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

open Statement

structure Hom (X Y : GAlgebra.{u} 𝕜 G) where
  toHom : X.carrier →⋆ₙₐ[𝕜] Y.carrier
  norm_le (a : X.carrier) : ‖toHom a‖ ≤ ‖a‖
  equivariant (g : G) (a : X.carrier) : toHom (X.action g a) = Y.action g (toHom a)

section Quasi

variable {A : Type*} [NonUnitalRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

theorem one_add_mul_one_add (c d : A) :
    (1 + (c : Unitization 𝕜 A)) * (1 + (d : Unitization 𝕜 A)) =
      1 + ((c + d + c * d : A) : Unitization 𝕜 A) := by
  rw [_root_.Unitization.inr_add, _root_.Unitization.inr_add, _root_.Unitization.inr_mul]
  noncomm_ring

theorem isUnit_one_add_iff (c : A) :
    IsUnit (1 + (c : Unitization 𝕜 A)) ↔ ∃ d : A, c + d + c * d = 0 ∧ d + c + d * c = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    have h₁ := u.mul_inv
    have h₂ := u.inv_mul
    have hfst : (↑u⁻¹ : Unitization 𝕜 A).fst = 1 := by
      have := congrArg (fun x : Unitization 𝕜 A => x.fst) h₂
      rw [_root_.Unitization.fst_mul, hu] at this
      simpa using this
    have hv : (↑u⁻¹ : Unitization 𝕜 A) =
        1 + ((↑u⁻¹ : Unitization 𝕜 A).snd : Unitization 𝕜 A) := by
      ext
      · simp [hfst]
      · simp
    refine ⟨(↑u⁻¹ : Unitization 𝕜 A).snd, ?_, ?_⟩
    · rw [hu, hv, one_add_mul_one_add, add_eq_left] at h₁
      exact _root_.Unitization.inr_injective (h₁.trans (_root_.Unitization.inr_zero (R := 𝕜)).symm)
    · rw [hu, hv, one_add_mul_one_add, add_eq_left] at h₂
      exact _root_.Unitization.inr_injective (h₂.trans (_root_.Unitization.inr_zero (R := 𝕜)).symm)
  · rintro ⟨d, h₁, h₂⟩
    refine ⟨⟨1 + (c : Unitization 𝕜 A), 1 + (d : Unitization 𝕜 A), ?_, ?_⟩, rfl⟩
    · rw [one_add_mul_one_add, h₁, _root_.Unitization.inr_zero, add_zero]
    · rw [one_add_mul_one_add, h₂, _root_.Unitization.inr_zero, add_zero]

omit [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem quasi_unique {c e e' : A} (h : c + e + c * e = 0) (h' : e' + c + e' * c = 0) :
    e = e' := by
  calc e = e + (e' + c + e' * c) + (e' + c + e' * c) * e := by rw [h']; simp
    _ = e' + (c + e + c * e) + e' * (c + e + c * e) := by noncomm_ring
    _ = e' := by rw [h]; simp

theorem isCStar_iff {A : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace 𝕜 A]
    [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    IsCStar 𝕜 A ↔ ∀ a : A, ∃ d : A, star a * a + d + star a * a * d = 0 ∧
      d + star a * a + d * (star a * a) = 0 := by
  refine forall_congr' fun a => ?_
  rw [← _root_.Unitization.inr_star, ← _root_.Unitization.inr_mul]
  exact isUnit_one_add_iff _

theorem isCStar_prod {A B : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace 𝕜 A]
    [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [StarRing B] [NormedSpace 𝕜 B]
    [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (hA : IsCStar 𝕜 A) (hB : IsCStar 𝕜 B) : IsCStar 𝕜 (A × B) := by
  rw [isCStar_iff] at hA hB ⊢
  intro a
  obtain ⟨d₁, h₁, h₁'⟩ := hA a.1
  obtain ⟨d₂, h₂, h₂'⟩ := hB a.2
  exact ⟨(d₁, d₂), Prod.ext h₁ h₂, Prod.ext h₁' h₂'⟩

end Quasi

abbrev Amb (X Y : GAlgebra.{u} 𝕜 G) := X.carrier × C(I, Y.carrier)

variable {X Y : GAlgebra.{u} 𝕜 G} (f : Hom X Y)

def sub : NonUnitalStarSubalgebra 𝕜 (Amb X Y) where
  carrier := {p | p.2 0 = 0 ∧ p.2 1 = f.toHom p.1}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, by simp⟩
  mul_mem' {a b} ha hb := ⟨by simp [ha.1], by simp [ha.2, hb.2]⟩
  smul_mem' c a ha := ⟨by simp [ha.1], by simp [ha.2]⟩
  star_mem' {a} ha := ⟨by simp [ha.1], by simp [ha.2, map_star]⟩

omit [TopologicalSpace G] in
theorem isClosed_sub : IsClosed (sub f : Set (Amb X Y)) := by
  have h0 : Continuous fun p : Amb X Y => p.2 0 :=
    (continuous_eval_const (0 : I)).comp continuous_snd
  have h1 : Continuous fun p : Amb X Y => p.2 1 :=
    (continuous_eval_const (1 : I)).comp continuous_snd
  have hf : Continuous fun p : Amb X Y => f.toHom p.1 :=
    (AddMonoidHomClass.continuous_of_bound f.toHom 1 fun a => by
      simpa using f.norm_le a).comp continuous_fst
  exact (isClosed_eq h0 continuous_const).inter (isClosed_eq h1 hf)

instance : CompleteSpace (sub f) := (isClosed_sub f).completeSpace_coe

instance : CStarRing (sub f) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (x : Amb X Y)

def ycomp (g : G) : C(Y.carrier, Y.carrier) :=
  ⟨Y.action g, Y.action.continuous g⟩

def actFun (g : G) (p : sub f) : sub f :=
  ⟨(X.action g p.1.1, (ycomp g).comp p.1.2), by
    refine ⟨?_, ?_⟩
    · change Y.action g (p.1.2 0) = 0
      rw [p.2.1, map_zero]
    · change Y.action g (p.1.2 1) = f.toHom (X.action g p.1.1)
      rw [p.2.2, f.equivariant]⟩

omit [TopologicalSpace G] in
@[simp] theorem actFun_fst (g : G) (p : sub f) : (actFun f g p).1.1 = X.action g p.1.1 := rfl

omit [TopologicalSpace G] in
@[simp] theorem actFun_snd (g : G) (p : sub f) (t : I) :
    (actFun f g p).1.2 t = Y.action g (p.1.2 t) := rfl

omit [TopologicalSpace G] in
theorem actFun_one (p : sub f) : actFun f 1 p = p := by
  ext t
  · simp
  · simp

omit [TopologicalSpace G] in
theorem actFun_mul (g h : G) (p : sub f) : actFun f (g * h) p = actFun f g (actFun f h p) := by
  ext t
  · simp
  · simp

def actEquiv (g : G) : sub f ≃+* sub f where
  toFun := actFun f g
  invFun := actFun f g⁻¹
  left_inv p := by rw [← actFun_mul, inv_mul_cancel, actFun_one]
  right_inv p := by rw [← actFun_mul, mul_inv_cancel, actFun_one]
  map_mul' p q := by
    ext t
    · simp
    · simp
  map_add' p q := by
    ext t
    · simp
    · simp

omit [TopologicalSpace G] in
theorem norm_snd_le (g : G) (p : sub f) : ‖(actFun f g p).1.2‖ ≤ ‖p.1.2‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => by
    rw [actFun_snd, IsometricAction.norm_apply]
    exact p.1.2.norm_coe_le_norm t

omit [TopologicalSpace G] in
theorem norm_actFun (g : G) (p : sub f) : ‖actFun f g p‖ = ‖p‖ := by
  have h₂ : ‖(actFun f g p).1.2‖ = ‖p.1.2‖ := by
    refine le_antisymm (norm_snd_le f g p) ?_
    have := norm_snd_le f g⁻¹ (actFun f g p)
    rwa [← actFun_mul, inv_mul_cancel, actFun_one] at this
  change ‖(actFun f g p : Amb X Y)‖ = ‖(p : Amb X Y)‖
  rw [Prod.norm_def, Prod.norm_def, h₂]
  simp

def action : IsometricAction 𝕜 G (sub f) where
  toMonoidHom :=
    { toFun := actEquiv f
      map_one' := RingEquiv.ext fun p => actFun_one f p
      map_mul' g h := RingEquiv.ext fun p => actFun_mul f g h p }
  norm_toMonoidHom g p := norm_actFun f g p
  smul_toMonoidHom g c p := by
    ext t
    · simp [actEquiv]
    · simp [actEquiv]

omit [TopologicalSpace G] in
@[simp] theorem action_fst (g : G) (p : sub f) : ((action f g p : sub f) : Amb X Y).1 = X.action g p.1.1 :=
  rfl

omit [TopologicalSpace G] in
@[simp] theorem action_snd (g : G) (p : sub f) (t : I) :
    ((action f g p : sub f) : Amb X Y).2 t = Y.action g (p.1.2 t) := rfl

instance [X.action.PreservesStar] [Y.action.PreservesStar] : (action f).PreservesStar where
  map_star g p := by
    ext t
    · exact IsometricAction.PreservesStar.map_star g p.1.1
    · exact IsometricAction.PreservesStar.map_star g (p.1.2 t)

instance [X.action.StronglyContinuous] [Y.action.StronglyContinuous] :
    (action f).StronglyContinuous where
  continuous_orbit p := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact IsometricAction.StronglyContinuous.continuous_orbit p.1.1
    · let F : C(G × I, Y.carrier) := ⟨fun z => Y.action z.1 (p.1.2 z.2),
        (IsometricAction.continuous_uncurry Y.action).comp
          (continuous_fst.prodMk (p.1.2.continuous.comp continuous_snd))⟩
      exact (ContinuousMap.curry F).continuous

instance : IsScalarTower ℝ (sub f) (sub f) :=
  ⟨fun r x y => Subtype.ext (smul_mul_assoc r (x : Amb X Y) (y : Amb X Y))⟩

instance : SMulCommClass ℝ (sub f) (sub f) :=
  ⟨fun r x y => Subtype.ext (smul_comm r (x : Amb X Y) (y : Amb X Y))⟩

abbrev alg : GAlgebra.{u} 𝕜 G where
  carrier := sub f
  action := action f

omit [TopologicalSpace G] in
theorem isCStar_sub (h : IsCStar 𝕜 (Amb X Y)) : IsCStar 𝕜 (sub f) := by
  rw [isCStar_iff] at h ⊢
  intro a
  obtain ⟨d, h₁, h₂⟩ := h (a : Amb X Y)
  have hc : star (a : Amb X Y) * a ∈ sub f := (star a * a).2
  have k₁ := h₁
  have k₂ := h₂
  generalize star (a : Amb X Y) * (a : Amb X Y) = c at h₁ h₂ hc
  have hd : d ∈ sub f := by
    refine ⟨?_, ?_⟩
    · have e := congrArg (fun p : Amb X Y => p.2 0) h₁
      simp only [Prod.snd_add, Prod.snd_mul, ContinuousMap.add_apply, ContinuousMap.mul_apply,
        Prod.snd_zero, ContinuousMap.zero_apply] at e
      rw [hc.1] at e
      simpa using e
    · have e₁ := congrArg (fun p : Amb X Y => p.2 1) h₁
      have e₂ := congrArg (fun p : Amb X Y => f.toHom p.1) h₂
      simp only [Prod.snd_add, Prod.snd_mul, ContinuousMap.add_apply, ContinuousMap.mul_apply,
        Prod.snd_zero, ContinuousMap.zero_apply] at e₁
      simp only [Prod.fst_add, Prod.fst_mul, map_add, map_mul, Prod.fst_zero, map_zero] at e₂
      have hc₂ : c.2 1 = f.toHom c.1 := hc.2
      rw [hc₂] at e₁
      exact quasi_unique e₁ e₂
  exact ⟨⟨d, hd⟩, Subtype.ext k₁, Subtype.ext k₂⟩

omit [TopologicalSpace G] in
theorem admissible (hX : X.Admissible) (hY : Y.Admissible) : (alg f).Admissible := by
  have := hX.1
  have := hY.1
  have := hX.2.2
  have := hY.2.2
  have : SecondCountableTopology X.carrier := UniformSpace.secondCountable_of_separable X.carrier
  have : SecondCountableTopology Y.carrier := UniformSpace.secondCountable_of_separable Y.carrier
  refine ⟨inferInstanceAs (action f).PreservesStar, isCStar_sub f
    (isCStar_prod hX.2.1 (KK.RealCStar.isCStar_continuousMap I hY.2.1)), ?_⟩
  change TopologicalSpace.SeparableSpace (sub f)
  infer_instance

def proj : Hom (alg f) X where
  toHom := (NonUnitalStarAlgHom.fst 𝕜 X.carrier C(I, Y.carrier)).comp
    (NonUnitalStarSubalgebraClass.subtype (sub f))
  norm_le p := norm_fst_le (p : Amb X Y)
  equivariant _ _ := rfl

omit [TopologicalSpace G] in
@[simp] theorem proj_apply (p : (alg f).carrier) : (proj f).toHom p = p.1.1 := rfl

abbrev susp1 (Y : GAlgebra.{u} 𝕜 G) : GAlgebra.{u} 𝕜 G where
  carrier := Susp 1 Y.carrier
  action := suspensionAction Y.action 1

theorem isOpen_openCube : IsOpen (openCube 1) := by
  refine isOpen_compl_iff.mpr ?_
  have : Cube.boundary (Fin 1) = ⋃ i, ({y | y i = 0} ∪ {y | y i = 1}) := by
    ext y
    simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

def diag : C(I, Fin 1 → I) := ⟨fun t _ => t, continuous_pi fun _ => continuous_id⟩

theorem diag_zero_notMem : diag 0 ∉ openCube 1 := fun h => h ⟨0, Or.inl rfl⟩

theorem diag_one_notMem : diag 1 ∉ openCube 1 := fun h => h ⟨0, Or.inr rfl⟩

def interior (b : Susp 1 Y.carrier) : C(I, Y.carrier) :=
  (extendZeroC0 isOpen_openCube b).toContinuousMap.comp diag

omit [TopologicalSpace G] in
theorem interior_apply (b : Susp 1 Y.carrier) (t : I) :
    interior b t = extendZeroC0 isOpen_openCube b (diag t) := rfl

open scoped Classical in
omit [TopologicalSpace G] in
theorem interior_apply' (b : Susp 1 Y.carrier) (t : I) :
    interior b t = if h : diag t ∈ openCube 1 then b ⟨diag t, h⟩ else 0 := by
  rw [interior_apply]
  split_ifs with h
  · exact extendZeroC0_apply_of_mem _ _ _ h
  · exact extendZeroC0_apply_of_notMem _ _ _ h

def incl : Hom (susp1 Y) (alg f) where
  toHom :=
    { toFun := fun b : Susp 1 Y.carrier => (⟨(0, interior b), by
        refine ⟨?_, ?_⟩
        · change interior b 0 = 0
          rw [interior_apply', dite_eq_right (diag_zero_notMem)]
        · change interior b 1 = f.toHom 0
          rw [interior_apply', dite_eq_right (diag_one_notMem), map_zero]⟩ : sub f)
      map_smul' c b := by
        ext t
        · simp
        · change interior (c • b) t = c • interior b t
          rw [interior_apply', interior_apply']
          split_ifs <;> simp
      map_zero' := by
        ext t
        · rfl
        · change interior 0 t = 0
          rw [interior_apply']
          split_ifs <;> rfl
      map_add' b b' := by
        ext t
        · simp
        · change interior (b + b') t = interior b t + interior b' t
          rw [interior_apply', interior_apply', interior_apply']
          split_ifs <;> simp
      map_mul' b b' := by
        ext t
        · simp
        · change interior (b * b') t = interior b t * interior b' t
          rw [interior_apply', interior_apply', interior_apply']
          split_ifs <;> simp
      map_star' b := by
        ext t
        · simp
        · change interior (star b) t = star (interior b t)
          rw [interior_apply', interior_apply']
          split_ifs <;> simp }
  norm_le b := by
    change ‖((0 : X.carrier), interior b)‖ ≤ ‖b‖
    rw [Prod.norm_def, norm_zero]
    refine max_le (norm_nonneg _) ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_)
    rw [interior_apply']
    split_ifs with h
    · exact b.toBCF.norm_coe_le_norm _
    · simp
  equivariant g b := by
    ext t
    · simp
    · change interior (suspensionAction Y.action 1 g b) t = Y.action g (interior b t)
      rw [interior_apply', interior_apply']
      split_ifs
      · rfl
      · simp

omit [TopologicalSpace G] in
theorem exists_incl (p : sub f) (hp : p.1.1 = 0) : ∃ b, (incl f).toHom b = p := by
  let F : C(Fin 1 → I, Y.carrier) := p.1.2.comp ⟨fun y => y 0, continuous_apply 0⟩
  let F' : C₀(Fin 1 → I, Y.carrier) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty F
  have hF : ∀ y ∉ openCube 1, F' y = 0 := by
    intro y hy
    obtain ⟨i, hi⟩ : y ∈ Cube.boundary (Fin 1) := not_not.mp hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change p.1.2 (y 0) = 0
    rcases hi with h | h
    · rw [h]
      exact p.2.1
    · rw [h, p.2.2, hp, map_zero]
  refine ⟨restrictSupportedC0 F' hF, Subtype.ext (Prod.ext hp.symm ?_)⟩
  ext t
  change interior _ t = p.1.2 t
  rw [interior_apply, extendZeroC0_restrictSupportedC0]
  rfl

theorem diag_eq (y : Fin 1 → I) : diag (y 0) = y := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

omit [TopologicalSpace G] in
theorem incl_injective : Function.Injective (incl f).toHom := by
  intro b b' h
  have h₂ : interior b = interior b' := congrArg (fun p : sub f => (p : Amb X Y).2) h
  ext y
  have := congrArg (fun c : C(I, Y.carrier) => c (y.1 0)) h₂
  simp only [interior_apply, diag_eq] at this
  rwa [extendZeroC0_apply_of_mem _ _ _ y.2, extendZeroC0_apply_of_mem _ _ _ y.2] at this

def lift (x : X.carrier) : sub f :=
  ⟨(x, ⟨fun t => ((t : ℝ) : 𝕜) • f.toHom x,
      ((RCLike.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)⟩),
    ⟨by simp, by simp⟩⟩

omit [TopologicalSpace G] in
theorem proj_lift (x : X.carrier) : (proj f).toHom (lift f x) = x := rfl

end Bost.MeyerNest.Cone
