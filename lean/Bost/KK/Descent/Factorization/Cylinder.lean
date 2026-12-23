module

public import Bost.KK.HomomorphismHomotopy
public import Bost.MeyerNest.Cone

@[expose] public section

noncomputable section

namespace Bost.KK.Factorization

open CategoryTheory unitInterval Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

abbrev Amb (X L Y : Obj.{u} 𝕜 G) := X.alg.carrier × C(I, L.alg.carrier) × Y.alg.carrier

variable {X L Y : Obj.{u} 𝕜 G} (ψ : EquivHom X L) (ι : EquivHom Y L)

def sub : NonUnitalStarSubalgebra 𝕜 (Amb X L Y) where
  carrier := {p | p.2.1 0 = ψ.toHom p.1 ∧ p.2.1 1 = ι.toHom p.2.2}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  mul_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' c a ha := ⟨by simp [ha.1], by simp [ha.2]⟩
  star_mem' {a} ha := ⟨by simp [ha.1, map_star], by simp [ha.2, map_star]⟩

theorem continuous_equivHom {Z W : Obj.{u} 𝕜 G} (f : EquivHom Z W) : Continuous f.toHom :=
  AddMonoidHomClass.continuous_of_bound f.toHom 1 fun a => by simpa using f.norm_le a

theorem isClosed_sub : IsClosed (sub ψ ι : Set (Amb X L Y)) := by
  have h0 : Continuous fun p : Amb X L Y => p.2.1 0 :=
    (continuous_eval_const (0 : I)).comp (continuous_fst.comp continuous_snd)
  have h1 : Continuous fun p : Amb X L Y => p.2.1 1 :=
    (continuous_eval_const (1 : I)).comp (continuous_fst.comp continuous_snd)
  have hψ : Continuous fun p : Amb X L Y => ψ.toHom p.1 :=
    (continuous_equivHom ψ).comp continuous_fst
  have hι : Continuous fun p : Amb X L Y => ι.toHom p.2.2 :=
    (continuous_equivHom ι).comp (continuous_snd.comp continuous_snd)
  exact (isClosed_eq h0 hψ).inter (isClosed_eq h1 hι)

instance : CompleteSpace (sub ψ ι) := (isClosed_sub ψ ι).completeSpace_coe

instance : CStarRing (sub ψ ι) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (x : Amb X L Y)

def lcomp (g : G) : C(L.alg.carrier, L.alg.carrier) :=
  ⟨L.alg.action g, L.alg.action.continuous g⟩

def actFun (g : G) (p : sub ψ ι) : sub ψ ι :=
  ⟨(X.alg.action g p.1.1, (lcomp g).comp p.1.2.1, Y.alg.action g p.1.2.2), by
    refine ⟨?_, ?_⟩
    · change L.alg.action g (p.1.2.1 0) = ψ.toHom (X.alg.action g p.1.1)
      rw [p.2.1, ψ.equivariant]
    · change L.alg.action g (p.1.2.1 1) = ι.toHom (Y.alg.action g p.1.2.2)
      rw [p.2.2, ι.equivariant]⟩

@[simp] theorem actFun_fst (g : G) (p : sub ψ ι) :
    (actFun ψ ι g p).1.1 = X.alg.action g p.1.1 := rfl

@[simp] theorem actFun_mid (g : G) (p : sub ψ ι) (t : I) :
    (actFun ψ ι g p).1.2.1 t = L.alg.action g (p.1.2.1 t) := rfl

@[simp] theorem actFun_snd (g : G) (p : sub ψ ι) :
    (actFun ψ ι g p).1.2.2 = Y.alg.action g p.1.2.2 := rfl

theorem actFun_one (p : sub ψ ι) : actFun ψ ι 1 p = p := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · ext t
    simp
  · simp

theorem actFun_mul (g h : G) (p : sub ψ ι) :
    actFun ψ ι (g * h) p = actFun ψ ι g (actFun ψ ι h p) := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · ext t
    simp
  · simp

def actEquiv (g : G) : sub ψ ι ≃+* sub ψ ι where
  toFun := actFun ψ ι g
  invFun := actFun ψ ι g⁻¹
  left_inv p := by rw [← actFun_mul, inv_mul_cancel, actFun_one]
  right_inv p := by rw [← actFun_mul, mul_inv_cancel, actFun_one]
  map_mul' p q := by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · ext t
      simp
    · simp
  map_add' p q := by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · ext t
      simp
    · simp

theorem norm_mid_le (g : G) (p : sub ψ ι) : ‖(actFun ψ ι g p).1.2.1‖ ≤ ‖p.1.2.1‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => by
    rw [actFun_mid, IsometricAction.norm_apply]
    exact p.1.2.1.norm_coe_le_norm t

theorem norm_actFun (g : G) (p : sub ψ ι) : ‖actFun ψ ι g p‖ = ‖p‖ := by
  have h₂ : ‖(actFun ψ ι g p).1.2.1‖ = ‖p.1.2.1‖ := by
    refine le_antisymm (norm_mid_le ψ ι g p) ?_
    have := norm_mid_le ψ ι g⁻¹ (actFun ψ ι g p)
    rwa [← actFun_mul, inv_mul_cancel, actFun_one] at this
  change ‖(actFun ψ ι g p : Amb X L Y)‖ = ‖(p : Amb X L Y)‖
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def, h₂]
  simp [IsometricAction.norm_apply]

def action : IsometricAction 𝕜 G (sub ψ ι) where
  toMonoidHom :=
    { toFun := actEquiv ψ ι
      map_one' := RingEquiv.ext fun p => actFun_one ψ ι p
      map_mul' g h := RingEquiv.ext fun p => actFun_mul ψ ι g h p }
  norm_toMonoidHom g p := norm_actFun ψ ι g p
  smul_toMonoidHom g c p := by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [actEquiv]
    · ext t
      simp [actEquiv]
    · simp [actEquiv]

theorem action_apply (g : G) (p : sub ψ ι) : action ψ ι g p = actFun ψ ι g p := rfl

instance : (action ψ ι).PreservesStar where
  map_star g p := by
    have := X.admissible.1
    have := L.admissible.1
    have := Y.admissible.1
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact IsometricAction.PreservesStar.map_star g p.1.1
    · ext t
      exact IsometricAction.PreservesStar.map_star g (p.1.2.1 t)
    · exact IsometricAction.PreservesStar.map_star g p.1.2.2

instance : (action ψ ι).StronglyContinuous where
  continuous_orbit p := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
    · exact IsometricAction.StronglyContinuous.continuous_orbit p.1.1
    · let F : C(G × I, L.alg.carrier) := ⟨fun z => L.alg.action z.1 (p.1.2.1 z.2),
        (IsometricAction.continuous_uncurry L.alg.action).comp
          (continuous_fst.prodMk (p.1.2.1.continuous.comp continuous_snd))⟩
      exact (ContinuousMap.curry F).continuous
    · exact IsometricAction.StronglyContinuous.continuous_orbit p.1.2.2

instance : IsScalarTower ℝ (sub ψ ι) (sub ψ ι) :=
  ⟨fun r x y => Subtype.ext (smul_mul_assoc r (x : Amb X L Y) (y : Amb X L Y))⟩

instance : SMulCommClass ℝ (sub ψ ι) (sub ψ ι) :=
  ⟨fun r x y => Subtype.ext (smul_comm r (x : Amb X L Y) (y : Amb X L Y))⟩

abbrev alg : GAlgebra.{u} 𝕜 G where
  carrier := sub ψ ι
  action := action ψ ι

theorem isCStar_sub (h : IsCStar 𝕜 (Amb X L Y)) : IsCStar 𝕜 (sub ψ ι) := by
  rw [MeyerNest.Cone.isCStar_iff] at h ⊢
  intro a
  obtain ⟨d, h₁, h₂⟩ := h (a : Amb X L Y)
  have hc : star (a : Amb X L Y) * a ∈ sub ψ ι := (star a * a).2
  have k₁ := h₁
  have k₂ := h₂
  generalize star (a : Amb X L Y) * (a : Amb X L Y) = c at h₁ h₂ hc
  have hd : d ∈ sub ψ ι := by
    refine ⟨?_, ?_⟩
    · have e₁ := congrArg (fun p : Amb X L Y => p.2.1 0) h₁
      have e₂ := congrArg (fun p : Amb X L Y => ψ.toHom p.1) h₂
      simp only [Prod.snd_add, Prod.snd_mul, Prod.fst_add, Prod.fst_mul, ContinuousMap.add_apply,
        ContinuousMap.mul_apply, Prod.snd_zero, Prod.fst_zero, ContinuousMap.zero_apply] at e₁
      simp only [Prod.fst_add, Prod.fst_mul, map_add, map_mul, Prod.fst_zero, map_zero] at e₂
      rw [hc.1] at e₁
      exact MeyerNest.Cone.quasi_unique e₁ e₂
    · have e₁ := congrArg (fun p : Amb X L Y => p.2.1 1) h₁
      have e₂ := congrArg (fun p : Amb X L Y => ι.toHom p.2.2) h₂
      simp only [Prod.snd_add, Prod.snd_mul, Prod.fst_add, Prod.fst_mul, ContinuousMap.add_apply,
        ContinuousMap.mul_apply, Prod.snd_zero, Prod.fst_zero, ContinuousMap.zero_apply] at e₁
      simp only [Prod.snd_add, Prod.snd_mul, map_add, map_mul, Prod.snd_zero, map_zero] at e₂
      rw [hc.2] at e₁
      exact MeyerNest.Cone.quasi_unique e₁ e₂
  exact ⟨⟨d, hd⟩, Subtype.ext k₁, Subtype.ext k₂⟩

theorem admissible : (alg ψ ι).Admissible := by
  have := X.admissible.2.2
  have := L.admissible.2.2
  have := Y.admissible.2.2
  have : SecondCountableTopology X.alg.carrier :=
    UniformSpace.secondCountable_of_separable X.alg.carrier
  have : SecondCountableTopology L.alg.carrier :=
    UniformSpace.secondCountable_of_separable L.alg.carrier
  have : SecondCountableTopology Y.alg.carrier :=
    UniformSpace.secondCountable_of_separable Y.alg.carrier
  refine ⟨inferInstanceAs (action ψ ι).PreservesStar, isCStar_sub ψ ι
    (MeyerNest.Cone.isCStar_prod X.admissible.2.1
      (MeyerNest.Cone.isCStar_prod (RealCStar.isCStar_continuousMap I L.admissible.2.1)
        Y.admissible.2.1)), ?_⟩
  change TopologicalSpace.SeparableSpace (sub ψ ι)
  infer_instance

def obj : Obj.{u} 𝕜 G where
  alg := alg ψ ι
  admissible := admissible ψ ι
  continuous := inferInstanceAs (action ψ ι).StronglyContinuous

def pr : EquivHom (obj ψ ι) X :=
  ⟨(NonUnitalStarAlgHom.fst 𝕜 X.alg.carrier (C(I, L.alg.carrier) × Y.alg.carrier)).comp
    (NonUnitalStarSubalgebraClass.subtype (sub ψ ι)), fun _ _ => rfl⟩

def ev : EquivHom (obj ψ ι) Y :=
  ⟨(NonUnitalStarAlgHom.snd 𝕜 C(I, L.alg.carrier) Y.alg.carrier).comp
    ((NonUnitalStarAlgHom.snd 𝕜 X.alg.carrier (C(I, L.alg.carrier) × Y.alg.carrier)).comp
      (NonUnitalStarSubalgebraClass.subtype (sub ψ ι))), fun _ _ => rfl⟩

def path : (obj ψ ι).alg.carrier →⋆ₙₐ[𝕜] C(I, L.alg.carrier) :=
  (NonUnitalStarAlgHom.fst 𝕜 C(I, L.alg.carrier) Y.alg.carrier).comp
    ((NonUnitalStarAlgHom.snd 𝕜 X.alg.carrier (C(I, L.alg.carrier) × Y.alg.carrier)).comp
      (NonUnitalStarSubalgebraClass.subtype (sub ψ ι)))

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem ofHom_pr_comp : ofHom ((pr ψ ι).comp ψ) = ofHom ((ev ψ ι).comp ι) :=
  ofHom_eq_of_homotopic (X := obj ψ ι) (Y := L) ⟨path ψ ι, fun _ _ => rfl⟩ (fun p => p.2.1) (fun p => p.2.2)

end Bost.KK.Factorization
