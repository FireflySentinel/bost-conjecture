module

public import Bost.Amenable.Asymptotic.RhoFamily
public import Bost.Amenable.Asymptotic.EvenKK
public import Bost.Amenable.Asymptotic.RhoPath
public import Bost.Amenable.Asymptotic.EtaModule

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Precomposition

variable {A B D : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [StarRing D]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

def AsymptoticMorphism.precomp (φ : AsymptoticMorphism α β) (f : D →⋆ₙₐ[ℂ] A)
    (γ : IsometricAction ℂ G D) (hf : Continuous f) (he : ∀ g d, f (γ g d) = α g (f d)) :
    AsymptoticMorphism γ β where
  map t d := φ.map t (f d)
  bounded d := φ.bounded (f d)
  continuous_time d := φ.continuous_time (f d)
  equicontinuous_orbit x U hU :=
    ((continuous_id.prodMap hf).tendsto x).eventually
      (φ.equicontinuous_orbit (Prod.map id f x) U hU)
  asymptotic_mul a b := by simpa only [map_mul] using φ.asymptotic_mul (f a) (f b)
  asymptotic_add a b := by simpa only [map_add] using φ.asymptotic_add (f a) (f b)
  asymptotic_smul c a := by simpa only [map_smul] using φ.asymptotic_smul c (f a)
  asymptotic_star a := by simpa only [map_star] using φ.asymptotic_star (f a)
  asymptotic_equivariant g a := by
    simpa only [he] using φ.asymptotic_equivariant g (f a)

end Precomposition

def unitSectionHom :
    C₀(openCube 1, ℂ) →⋆ₙₐ[ℂ] (Obj.unit (G := G) : Obj.{u} ℂ G).susp.alg.carrier where
  toFun h := (⟨⟨fun x => ULift.up (h x), continuous_uliftUp.comp h.continuous⟩,
    (continuous_uliftUp.tendsto (0 : ℂ)).comp h.zero_at_infty'⟩ :
      C₀(openCube 1, ULift.{u} ℂ))
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

theorem continuous_unitSectionHom : Continuous (unitSectionHom.{u} (G := G)) :=
  AddMonoidHomClass.continuous_of_bound (unitSectionHom.{u} (G := G)) 1 fun h => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg h)).mpr fun x =>
      h.toBCF.norm_coe_le_norm x

theorem unitSectionHom_equivariant (g : G) (h : C₀(openCube 1, ℂ)) :
    unitSectionHom.{u} (G := G) ((IsometricAction.trivial : IsometricAction ℂ G _) g h) =
      (Obj.unit (G := G) : Obj.{u} ℂ G).susp.alg.action g (unitSectionHom h) :=
  ZeroAtInftyContinuousMap.ext fun _ => rfl

section Elements

variable {A J : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A]
  [NonUnitalCStarAlgebra J] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G J}

def rhoWeight (x : openCube 1) : ℝ := min 1 (rhoParameter x)

theorem continuous_rhoWeight : Continuous rhoWeight :=
  continuous_const.min continuous_rhoParameter

theorem rhoWeight_nonneg (x : openCube 1) : 0 ≤ rhoWeight x :=
  le_min zero_le_one (rhoParameter_pos x).le

theorem rhoWeight_le_one (x : openCube 1) : rhoWeight x ≤ 1 := min_le_left _ _

theorem norm_rhoWeight_smul_le (x : openCube 1) (j : J) : ‖rhoWeight x • j‖ ≤ ‖j‖ := by
  rw [norm_smul, Real.norm_of_nonneg (rhoWeight_nonneg x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (rhoWeight_le_one x)

def rhoElem (φ : AsymptoticMorphism α β) (a : A) : openCube 1 →ᵇ J :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => rhoWeight x • φ.map (rhoTime x) a)
    (continuous_rhoWeight.smul ((φ.continuous_time a).comp continuous_rhoTime))
    (φ.bounded a).choose fun x =>
      (norm_rhoWeight_smul_le x _).trans ((φ.bounded a).choose_spec _)

theorem rhoElem_apply (φ : AsymptoticMorphism α β) (a : A) (x : openCube 1) :
    rhoElem φ a x = rhoWeight x • φ.map (rhoTime x) a := rfl

theorem tendsto_rhoWeight_linear (Z : Set.Ici (1 : ℝ) → J) (hZ : ∃ M, ∀ t, ‖Z t‖ ≤ M)
    (h : Tendsto Z atTop (𝓝 0)) :
    Tendsto (fun x => rhoWeight x • Z (rhoTime x)) (cocompact (openCube 1)) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hZ
  refine tendsto_rhoDefect _ M (fun x => ?_) _ h fun x hu => ?_
  · change _ ≤ rhoWeight x * M
    rw [norm_smul, Real.norm_of_nonneg (rhoWeight_nonneg x)]
    exact mul_le_mul_of_nonneg_left (hM _) (rhoWeight_nonneg x)
  · have hw : rhoWeight x = 1 := min_eq_left hu
    rw [hw, one_smul]

theorem tendsto_rhoElem_translate (φ : AsymptoticMorphism α β) (a : A)
    (ha : ∀ g : G, α g a = a) (g : G) :
    Tendsto (fun x => β g (rhoElem φ a x) - rhoElem φ a x) (cocompact (openCube 1)) (𝓝 0) := by
  obtain ⟨M, hM⟩ := φ.bounded a
  have h : Tendsto (fun t => β g (φ.map t a) - φ.map t a) atTop (𝓝 0) := by
    have h := (φ.asymptotic_equivariant g a).neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    rw [ha, neg_sub]
  refine (tendsto_rhoWeight_linear (J := J) _ ⟨M + M, fun t => ?_⟩ h).congr fun x => ?_
  · refine (norm_sub_le _ _).trans (add_le_add ?_ (hM t))
    exact (β.norm_toMonoidHom g _).trans_le (hM t)
  · rw [rhoElem_apply, smul_sub]
    rw [← Complex.coe_smul (rhoWeight x) (φ.map (rhoTime x) a), β.smul_toMonoidHom,
      Complex.coe_smul, Complex.coe_smul]

theorem continuous_rhoElem_translate (φ : AsymptoticMorphism α β) (a : A) :
    Continuous fun g : G => BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => β g (rhoElem φ a x))
      ((AddMonoidHomClass.isometry_of_norm (β g) (β.norm_toMonoidHom g)).continuous.comp
        (rhoElem φ a).continuous) ‖rhoElem φ a‖
      (fun x => (β.norm_toMonoidHom g _).trans_le ((rhoElem φ a).norm_coe_le_norm x)) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := Metric.equicontinuousAt_iff_right.mp (φ.equicontinuous_orbit (g₀, a)) (ε / 2)
    (half_pos hε)
  have h' : ∀ᶠ g in 𝓝 g₀, ∀ t, dist (β g₀ (φ.map t a)) (β g (φ.map t a)) < ε / 2 :=
    (show Tendsto (fun g : G => (g, a)) (𝓝 g₀) (𝓝 (g₀, a)) from
      (continuous_id.prodMk continuous_const).tendsto g₀).eventually h
  filter_upwards [h'] with g hg
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x => ?_)
    (half_lt_self hε)
  change dist (β g (rhoWeight x • φ.map (rhoTime x) a))
    (β g₀ (rhoWeight x • φ.map (rhoTime x) a)) ≤ ε / 2
  have hs (k : G) : β k (rhoWeight x • φ.map (rhoTime x) a) =
      rhoWeight x • β k (φ.map (rhoTime x) a) := by
    rw [← Complex.coe_smul (rhoWeight x) (φ.map (rhoTime x) a), β.smul_toMonoidHom,
      Complex.coe_smul]
  rw [hs, hs, dist_eq_norm, ← smul_sub]
  refine (norm_rhoWeight_smul_le x _).trans ?_
  rw [← dist_eq_norm, dist_comm]
  exact (hg (rhoTime x)).le

end Elements

namespace HilbertObj

variable {B : Obj.{u} ℂ G} (E : HilbertObj B)

def inclusionFamily (w : openCube 1 →ᵇ E.compacts.alg.carrier) :
    openCube 1 →ᵇ E.module.hilbert.adjointable :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => E.compactsInclusion (w x))
    (continuous_subtype_val.comp w.continuous) ‖w‖ fun x => w.norm_coe_le_norm x

theorem compactsInclusion_mem (k : E.compacts.alg.carrier) :
    (E.compactsInclusion k).val ∈ E.module.hilbert.compactOperators :=
  (show compact E.module from k).property

theorem inclusionFamily_mem (w : openCube 1 →ᵇ E.compacts.alg.carrier) (x : openCube 1) :
    (E.inclusionFamily w x).val ∈ E.module.hilbert.compactOperators :=
  (show compact E.module from w x).property

theorem tendsto_compactsInclusion {l : Filter (openCube 1)} {w : openCube 1 → E.compacts.alg.carrier}
    (h : Tendsto w l (𝓝 0)) : Tendsto (fun x => E.compactsInclusion (w x)) l (𝓝 0) :=
  (show Tendsto (fun k : E.compacts.alg.carrier => E.compactsInclusion k) (𝓝 0) (𝓝 0) from
    (continuous_subtype_val (p := fun T => T ∈ compact E.module)).tendsto 0).comp h

theorem compactsInclusion_real_smul (r : ℝ) (k : E.compacts.alg.carrier) (y : E.module.hilbert.V) :
    (E.compactsInclusion (r • k)).val y = (r : ℂ) • (E.compactsInclusion k).val y := by
  rw [← Complex.coe_smul r k, map_smul]
  rfl

theorem continuous_translate_inclusionFamily
    {w : G → openCube 1 →ᵇ E.compacts.alg.carrier} (hw : Continuous w) :
    Continuous fun g => E.inclusionFamily (w g) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp (hw.tendsto g₀) (ε / 2) (half_pos hε)] with g hg
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x => ?_)
    (half_lt_self hε)
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans hg.le

end HilbertObj

instance {B : Obj.{u} ℂ G} (E : HilbertObj B) : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

section Perturbation

variable {J D : Type*} [NonUnitalCStarAlgebra J] [Ring D] [StarRing D] [Algebra ℂ D]

theorem star_one_add_mul_self_sub (ι : J →⋆ₙₐ[ℂ] D) (r : J) :
    star (1 + ι r) * (1 + ι r) - 1 = ι (star r + r + star r * r) := by
  rw [map_add, map_add, map_mul, map_star, star_add, star_one]
  noncomm_ring

theorem one_add_mul_star_self_sub (ι : J →⋆ₙₐ[ℂ] D) (r : J) :
    (1 + ι r) * star (1 + ι r) - 1 = ι (star r + r + r * star r) := by
  rw [map_add, map_add, map_mul, map_star, star_add, star_one]
  noncomm_ring

end Perturbation

section One

variable {B : Obj.{u} ℂ G} (c : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp B)

def rhoMorphism : AsymptoticMorphism
    (IsometricAction.trivial : IsometricAction ℂ G C₀(openCube 1, ℂ)) c.target.compacts.alg.action :=
  c.morphism.precomp unitSectionHom IsometricAction.trivial continuous_unitSectionHom
    unitSectionHom_equivariant

def rhoUnitary : openCube 1 →ᵇ c.target.module.hilbert.adjointable :=
  1 + c.target.inclusionFamily (rhoElem (rhoMorphism c) circleGenerator)

theorem rhoUnitary_apply (x : openCube 1) :
    rhoUnitary c x = 1 + c.target.compactsInclusion
      (rhoElem (rhoMorphism c) circleGenerator x) := rfl

theorem rhoUnitary_translate_sub (g : G) (x : openCube 1) :
    c.target.module.translate g (rhoUnitary c x) - rhoUnitary c x =
      c.target.compactsInclusion (c.target.compacts.alg.action g
        (rhoElem (rhoMorphism c) circleGenerator x) -
          rhoElem (rhoMorphism c) circleGenerator x) := by
  have h : c.target.module.translate g (rhoUnitary c x) =
      1 + c.target.compactsInclusion (c.target.compacts.alg.action g
        (rhoElem (rhoMorphism c) circleGenerator x)) := by
    change multiplierAction c.target.module g (rhoUnitary c x) = _
    rw [rhoUnitary_apply, map_add, map_one, c.target.compactsInclusion_equivariant]
  rw [h, rhoUnitary_apply, map_sub, add_sub_add_left_eq_sub]

theorem rhoUnitary_family : UnitaryFamily c.target (rhoUnitary c) := by
  have h1 (x : openCube 1) : star (rhoUnitary c x) * rhoUnitary c x - 1 =
      c.target.compactsInclusion (star (rhoElem (rhoMorphism c) circleGenerator x) +
        rhoElem (rhoMorphism c) circleGenerator x +
        star (rhoElem (rhoMorphism c) circleGenerator x) *
          rhoElem (rhoMorphism c) circleGenerator x) := by
    rw [rhoUnitary_apply]
    exact star_one_add_mul_self_sub c.target.compactsInclusion _
  have h2 (x : openCube 1) : rhoUnitary c x * star (rhoUnitary c x) - 1 =
      c.target.compactsInclusion (star (rhoElem (rhoMorphism c) circleGenerator x) +
        rhoElem (rhoMorphism c) circleGenerator x +
        rhoElem (rhoMorphism c) circleGenerator x *
          star (rhoElem (rhoMorphism c) circleGenerator x)) := by
    rw [rhoUnitary_apply]
    exact one_add_mul_star_self_sub c.target.compactsInclusion _
  have ht := rhoUnitary_translate_sub c
  refine ⟨fun x => ?_, ?_, fun x => ?_, ?_, fun g x => ?_, fun g => ?_, ?_⟩
  · rw [h1]
    exact c.target.compactsInclusion_mem _
  · simp only [h1]
    exact c.target.tendsto_compactsInclusion (tendsto_rhoPath_unitary (rhoMorphism c)).1
  · rw [h2]
    exact c.target.compactsInclusion_mem _
  · simp only [h2]
    exact c.target.tendsto_compactsInclusion (tendsto_rhoPath_unitary (rhoMorphism c)).2
  · rw [ht]
    exact c.target.compactsInclusion_mem _
  · simp only [ht]
    exact c.target.tendsto_compactsInclusion
      (tendsto_rhoElem_translate (rhoMorphism c) circleGenerator (fun _ => rfl) g)
  · have h (g : G) : translateFamily c.target g (rhoUnitary c) =
        1 + c.target.inclusionFamily (BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x => c.target.compacts.alg.action g (rhoElem (rhoMorphism c) circleGenerator x))
          ((AddMonoidHomClass.isometry_of_norm (c.target.compacts.alg.action g)
            (c.target.compacts.alg.action.norm_toMonoidHom g)).continuous.comp
              (rhoElem (rhoMorphism c) circleGenerator).continuous)
          ‖rhoElem (rhoMorphism c) circleGenerator‖
          (fun x => (c.target.compacts.alg.action.norm_toMonoidHom g _).trans_le
            ((rhoElem (rhoMorphism c) circleGenerator).norm_coe_le_norm x))) := by
      refine BoundedContinuousFunction.ext fun x => ?_
      change multiplierAction c.target.module g
        (1 + c.target.compactsInclusion (rhoElem (rhoMorphism c) circleGenerator x)) = _
      rw [map_add, map_one]
      rfl
    simp only [h]
    exact continuous_const.add (c.target.continuous_translate_inclusionFamily
      (continuous_rhoElem_translate (rhoMorphism c) circleGenerator))

def rhoEvenCycle : EvenCycle (Obj.unit (G := G) : Obj.{u} ℂ G) B.susp :=
  (rhoUnitary_family c).cycle

theorem rhoUnitary_intertwines {d : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp B.path}
    {t : I} (f : ModuleFiber d.target t c.target)
    (h : ∀ (s : Set.Ici (1 : ℝ)) (a : (Obj.unit (G := G) : Obj.{u} ℂ G).susp.alg.carrier)
      (y : d.target.module.hilbert.V),
      (show compact c.target.module from c.morphism.map s a).val.val (f.map y) =
        f.map ((show compact d.target.module from d.morphism.map s a).val.val y))
    (x : openCube 1) (y : d.target.module.hilbert.V) :
    (rhoUnitary c x).val (f.map y) = f.map ((rhoUnitary d x).val y) := by
  change f.map y + (c.target.compactsInclusion (rhoWeight x •
      c.morphism.map (rhoTime x) (unitSectionHom circleGenerator))).val (f.map y) =
    f.map (y + (d.target.compactsInclusion (rhoWeight x •
      d.morphism.map (rhoTime x) (unitSectionHom circleGenerator))).val y)
  rw [c.target.compactsInclusion_real_smul, d.target.compactsInclusion_real_smul,
    map_add, map_smul]
  exact congrArg (fun z => f.map y + (rhoWeight x : ℂ) • z) (h _ _ y)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def rhoEven : Classes (Obj.unit (G := G) : Obj.{u} ℂ G).susp B →
    EvenClasses (Obj.unit (G := G) : Obj.{u} ℂ G) B.susp :=
  Quotient.map (rhoEvenCycle (B := B)) fun c d (h : Relation.EqvGen _ c d) => by
    change Relation.EqvGen _ _ _
    induction h with
    | rel x y hxy =>
      obtain ⟨H⟩ := hxy
      exact Relation.EqvGen.rel _ _ ⟨UnitaryFamily.homotopy (rhoUnitary H.path) (rhoUnitary x)
        (rhoUnitary_family H.path) (rhoUnitary_family x) (rhoUnitary_family y)
        (rhoUnitary_intertwines x H.start H.start_map)
        (rhoUnitary_intertwines y H.finish H.finish_map)⟩
    | refl => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

def rhoOne (x : Classes (Obj.unit (G := G) : Obj.{u} ℂ G).susp B) :
    (Obj.unit (G := G) : Obj.{u} ℂ G) ⟶ B.susp :=
  evenClass (rhoEven x)

theorem rhoOne_mk : rhoOne (Quotient.mk _ c) = cls (rhoEvenCycle c).pairCycle := rfl

end One

end Bost.Asymptotic
