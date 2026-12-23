module

public import Bost.Statement.Algebra
public import Bost.LocallyCompact.ReducedCrossedProduct

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure

namespace Bost.Statement

open LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]

def realAlgebra (D : Type u) [NonUnitalNormedRing D] [StarRing D] [CStarRing D]
    [NormedSpace ℝ D] [StarModule ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [CompleteSpace D]
    (α : IsometricAction ℝ G D) : GAlgebra.{u} ℝ G where
  carrier := D
  action := α

theorem realAlgebra_eq (D : GAlgebra.{u} ℝ G) :
    @realAlgebra G _ D.carrier D.normedRing D.starRing D.cstarRing D.normedSpace D.starModule
      D.scalarTower D.smulCommClass D.complete D.action = D := by
  have h : D.realSpace = D.normedSpace := by
    apply NormedSpace.ext
    funext t x
    have ht := D.realTower.smul_assoc t (1 : ℝ) x
    change @SMul.smul ℝ D.carrier D.normedSpace.toModule.toSMul (t * 1) x =
      @SMul.smul ℝ D.carrier D.realSpace.toModule.toSMul t
        (@SMul.smul ℝ D.carrier D.normedSpace.toModule.toSMul 1 x) at ht
    have hone : @SMul.smul ℝ D.carrier D.normedSpace.toModule.toSMul 1 x = x :=
      D.normedSpace.toModule.one_smul x
    rw [mul_one, hone] at ht
    exact ht.symm
  cases D with
  | @mk carrier normedRing starRing cstarRing normedSpace starModule scalarTower smulCommClass complete realSpace realTower realScalarTower realSMulCommClass action =>
    change realSpace = normedSpace at h
    subst realSpace
    rfl

structure RegularRep (B : GAlgebra.{u} 𝕜 G) where
  H : Type u
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace 𝕜 H]
  [real : NormedSpace ℝ H]
  [tower : IsScalarTower ℝ 𝕜 H]
  [complete : CompleteSpace H]
  π : B.carrier →⋆ₙₐ[𝕜] (H →L[𝕜] H)
  le : ∀ b, ‖π b‖ ≤ ‖b‖

attribute [instance] RegularRep.normed RegularRep.inner RegularRep.real RegularRep.tower
  RegularRep.complete

def RegularRep.comap {B C : GAlgebra.{u} 𝕜 G} (φ : B.carrier →⋆ₙₐ[𝕜] C.carrier)
    (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) (r : RegularRep C) : RegularRep B where
  H := r.H
  π := r.π.comp φ
  le b := (r.le (φ b)).trans (hφ b)

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

def RegularFiber {B : GAlgebra.{u} 𝕜 G} (r : RegularRep B) : Type (max u v) :=
  HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ

section Fiber

variable {B : GAlgebra.{u} 𝕜 G} (r : RegularRep B)

instance : NormedRing (RegularFiber μ r) :=
  (inferInstance : NormedRing (HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ))
instance : NormedSpace 𝕜 (RegularFiber μ r) :=
  (inferInstance : NormedSpace 𝕜 (HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ))
instance : StarRing (RegularFiber μ r) :=
  (inferInstance : StarRing (HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ))
instance : NormedStarGroup (RegularFiber μ r) :=
  (inferInstance : NormedStarGroup (HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ))
instance : CStarRing (RegularFiber μ r) :=
  (inferInstance : CStarRing (HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ))
instance : StarModule 𝕜 (RegularFiber μ r) :=
  (inferInstance : StarModule 𝕜 (HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ))
instance : IsScalarTower 𝕜 (RegularFiber μ r) (RegularFiber μ r) where
  smul_assoc _ _ _ := ContinuousLinearMap.ext fun _ => rfl
instance : SMulCommClass 𝕜 (RegularFiber μ r) (RegularFiber μ r) where
  smul_comm c x y := ContinuousLinearMap.ext fun z =>
    (map_smul (show HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ from x) c
      ((show HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ from y) z)).symm
instance : CompleteSpace (RegularFiber μ r) :=
  (inferInstance : CompleteSpace (HaarL2 (H := r.H) μ →L[𝕜] HaarL2 (H := r.H) μ))

end Fiber

abbrev RegularProduct (B : GAlgebra.{u} 𝕜 G) := lp (fun r : RegularRep B => RegularFiber μ r) ∞

section Product

variable (B : GAlgebra.{u} 𝕜 G) [B.action.StronglyContinuous] [B.action.PreservesStar]

omit [InnerRegular μ] [B.action.PreservesStar] in
theorem regular_memℓp (f : HaarCrossedProduct B.action μ) :
    Memℓp (fun r : RegularRep B => ((haarRegularCovariant B.action μ r.π.toNonUnitalAlgHom
      r.le).integratedHaarAlgHom μ f : RegularFiber μ r)) ∞ :=
  memℓp_infty ⟨‖f‖, by
    rintro _ ⟨r, rfl⟩
    exact (haarRegularCovariant B.action μ r.π.toNonUnitalAlgHom r.le).integratedHaarAlgHom_norm_le μ f⟩

def regularProductMap : HaarCrossedProduct B.action μ →⋆ₙₐ[𝕜] RegularProduct μ B where
  toFun f := ⟨fun r => (haarRegularCovariant B.action μ r.π.toNonUnitalAlgHom
    r.le).integratedHaarAlgHom μ f, regular_memℓp μ B f⟩
  map_smul' c f := lp.ext (funext fun r => map_smul ((haarRegularCovariant B.action μ
    r.π.toNonUnitalAlgHom r.le).integratedHaarAlgHom μ) c f)
  map_zero' := lp.ext (funext fun r => map_zero ((haarRegularCovariant B.action μ
    r.π.toNonUnitalAlgHom r.le).integratedHaarAlgHom μ))
  map_add' f g := lp.ext (funext fun r => map_add ((haarRegularCovariant B.action μ
    r.π.toNonUnitalAlgHom r.le).integratedHaarAlgHom μ) f g)
  map_mul' f g := lp.ext (funext fun r => map_mul ((haarRegularCovariant B.action μ
    r.π.toNonUnitalAlgHom r.le).integratedHaarAlgHom μ) f g)
  map_star' f := lp.ext (funext fun r =>
    haarRegularIntegrated_star B.action μ r.π.toNonUnitalAlgHom r.le (map_star r.π) f)

theorem norm_regularProductMap_le (f : HaarCrossedProduct B.action μ) :
    ‖regularProductMap μ B f‖ ≤ ‖f‖ :=
  lp.norm_le_of_forall_le (norm_nonneg f) fun r =>
    (haarRegularCovariant B.action μ r.π.toNonUnitalAlgHom r.le).integratedHaarAlgHom_norm_le μ f

def ReducedEnvelope : NonUnitalStarSubalgebra 𝕜 (RegularProduct μ B) :=
  (regularProductMap μ B).range.topologicalClosure

theorem isClosed_reducedEnvelope : IsClosed (ReducedEnvelope μ B : Set (RegularProduct μ B)) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

def Reduced : Type _ := ↥(ReducedEnvelope μ B)

instance : NonUnitalNormedRing (Reduced μ B) :=
  NonUnitalSubalgebra.nonUnitalNormedRing (ReducedEnvelope μ B).toNonUnitalSubalgebra

instance : NormedSpace 𝕜 (Reduced μ B) :=
  Submodule.normedSpace (ReducedEnvelope μ B).toNonUnitalSubalgebra.toSubmodule

instance : StarRing (Reduced μ B) := StarMemClass.instStarRing (ReducedEnvelope μ B)

instance : CStarRing (Reduced μ B) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (show ReducedEnvelope μ B from x).val

instance : CompleteSpace (Reduced μ B) := (isClosed_reducedEnvelope μ B).completeSpace_coe

instance : IsScalarTower 𝕜 (Reduced μ B) (Reduced μ B) where
  smul_assoc c x y := Subtype.ext (smul_mul_assoc c (show ReducedEnvelope μ B from x).1
    (show ReducedEnvelope μ B from y).1)

instance : SMulCommClass 𝕜 (Reduced μ B) (Reduced μ B) where
  smul_comm c x y := Subtype.ext (mul_smul_comm c (show ReducedEnvelope μ B from x).1
    (show ReducedEnvelope μ B from y).1).symm

theorem regularProductMap_mem (f : HaarCrossedProduct B.action μ) :
    regularProductMap μ B f ∈ ReducedEnvelope μ B :=
  NonUnitalStarSubalgebra.le_topologicalClosure _ ((regularProductMap μ B).mem_range_self f)

def toReduced : HaarCrossedProduct B.action μ →⋆ₙₐ[𝕜] Reduced μ B where
  toFun f := (⟨regularProductMap μ B f, regularProductMap_mem μ B f⟩ : ReducedEnvelope μ B)
  map_smul' c f := Subtype.ext (map_smul (regularProductMap μ B) c f)
  map_zero' := Subtype.ext (map_zero (regularProductMap μ B))
  map_add' f g := Subtype.ext (map_add (regularProductMap μ B) f g)
  map_mul' f g := Subtype.ext (map_mul (regularProductMap μ B) f g)
  map_star' f := Subtype.ext (map_star (regularProductMap μ B) f)

theorem norm_toReduced_le (f : HaarCrossedProduct B.action μ) : ‖toReduced μ B f‖ ≤ ‖f‖ :=
  norm_regularProductMap_le μ B f

theorem continuous_toReduced : Continuous (toReduced μ B).toNonUnitalAlgHom :=
  AddMonoidHomClass.continuous_of_bound (toReduced μ B).toNonUnitalAlgHom 1 fun f => by
    rw [one_mul]
    exact norm_toReduced_le μ B f

theorem denseRange_toReduced : DenseRange (toReduced μ B) := by
  intro y
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hy : (show ReducedEnvelope μ B from y).val ∈ closure (Set.range (regularProductMap μ B)) :=
    (NonUnitalStarAlgHom.coe_range (regularProductMap μ B)) ▸ (show ReducedEnvelope μ B from y).property
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hy ε hε
  exact ⟨toReduced μ B a, ⟨a, rfl⟩, ha⟩

theorem norm_toReduced_le_of_regular (f : HaarCrossedProduct B.action μ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ r : RegularRep B, ‖(haarRegularCovariant B.action μ r.π.toNonUnitalAlgHom r.le).integratedHaarAlgHom μ f‖ ≤ c) :
    ‖toReduced μ B f‖ ≤ c := lp.norm_le_of_forall_le hc h

theorem norm_regular_le_toReduced (f : HaarCrossedProduct B.action μ) (r : RegularRep B) :
    ‖(haarRegularCovariant B.action μ r.π.toNonUnitalAlgHom r.le).integratedHaarAlgHom μ f‖ ≤ ‖toReduced μ B f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (regularProductMap μ B f) r

instance : NormedStarGroup (Reduced μ B) where
  norm_star_le x := (norm_star (show ReducedEnvelope μ B from x).val).le

instance : StarModule 𝕜 (Reduced μ B) where
  star_smul c x := Subtype.ext (star_smul c (show ReducedEnvelope μ B from x).val)

end Product

section Functoriality

variable {B C : GAlgebra.{u} 𝕜 G} [B.action.StronglyContinuous] [B.action.PreservesStar]
  [C.action.StronglyContinuous] [C.action.PreservesStar]
  (φ : B.carrier →⋆ₙₐ[𝕜] C.carrier) (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖)
  (he : ∀ (g : G) b, φ (B.action g b) = C.action g (φ b))

include hφ in
omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [B.action.StronglyContinuous] [B.action.PreservesStar]
  [C.action.StronglyContinuous] [C.action.PreservesStar] in
theorem continuous_of_norm_le : Continuous φ.toNonUnitalAlgHom :=
  AddMonoidHomClass.continuous_of_bound φ.toNonUnitalAlgHom 1 fun b => by
    rw [one_mul]
    exact hφ b

def crossedMap : HaarCrossedProduct B.action μ →ₙₐ[𝕜] HaarCrossedProduct C.action μ :=
  HaarCrossedProduct.mapCoefficients φ.toNonUnitalAlgHom (continuous_of_norm_le φ hφ) he

include he in
omit [InnerRegular μ] [SFinite μ] [LocallyCompactSpace G] [T2Space G]
  [B.action.PreservesStar] [C.action.PreservesStar] in
theorem regularDiagonal_comap (r : RegularRep C) (b : B.carrier) :
    (haarRegularCovariant B.action μ (r.comap φ hφ).π.toNonUnitalAlgHom
      (r.comap φ hφ).le).representation b =
    (haarRegularCovariant C.action μ r.π.toNonUnitalAlgHom r.le).representation (φ b) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [haarRegularDiagonal_ae B.action μ (r.comap φ hφ).π.toNonUnitalAlgHom
      (r.comap φ hφ).le b v,
    haarRegularDiagonal_ae C.action μ r.π.toNonUnitalAlgHom r.le (φ b) v] with g hg hg'
  change (haarRegularDiagonal B.action μ (r.comap φ hφ).π.toNonUnitalAlgHom
      (r.comap φ hφ).le b v) g =
    (haarRegularDiagonal C.action μ r.π.toNonUnitalAlgHom r.le (φ b) v) g
  rw [hg, hg']
  change r.π (φ (B.action g⁻¹ b)) (v g) = r.π (C.action g⁻¹ (φ b)) (v g)
  rw [he]

omit [InnerRegular μ] [B.action.PreservesStar] [C.action.PreservesStar] in
theorem regularIntegrated_comap (r : RegularRep C) (f : HaarCrossedProduct B.action μ) :
    (haarRegularCovariant B.action μ (r.comap φ hφ).π.toNonUnitalAlgHom
      (r.comap φ hφ).le).integratedHaarAlgHom μ f =
    (haarRegularCovariant C.action μ r.π.toNonUnitalAlgHom r.le).integratedHaarAlgHom μ
      (crossedMap μ φ hφ he f) := by
  apply ContinuousLinearMap.ext
  intro v
  change (∫ g, (haarRegularCovariant B.action μ (r.comap φ hφ).π.toNonUnitalAlgHom
      (r.comap φ hφ).le).homogeneous g (f g) v ∂μ) =
    ∫ g, (haarRegularCovariant C.action μ r.π.toNonUnitalAlgHom r.le).homogeneous g
      ((HaarCrossedProduct.mapCoefficients φ.toNonUnitalAlgHom (continuous_of_norm_le φ hφ) he f) g)
        v ∂μ
  apply integral_congr_ae
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients φ.toNonUnitalAlgHom
    (continuous_of_norm_le φ hφ) he f] with g hg
  change (haarRegularCovariant B.action μ (r.comap φ hφ).π.toNonUnitalAlgHom
      (r.comap φ hφ).le).representation (f g)
      ((haarRegularCovariant B.action μ (r.comap φ hφ).π.toNonUnitalAlgHom
        (r.comap φ hφ).le).group g v) =
    (haarRegularCovariant C.action μ r.π.toNonUnitalAlgHom r.le).representation
      ((HaarCrossedProduct.mapCoefficients φ.toNonUnitalAlgHom (continuous_of_norm_le φ hφ) he f) g)
      ((haarRegularCovariant C.action μ r.π.toNonUnitalAlgHom r.le).group g v)
  rw [hg, regularDiagonal_comap μ φ hφ he r]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] [B.action.StronglyContinuous] [B.action.PreservesStar]
  [C.action.StronglyContinuous] [C.action.PreservesStar] in
theorem productComap_memℓp (x : RegularProduct μ B) :
    Memℓp (fun r : RegularRep C => (x (r.comap φ hφ) : RegularFiber μ r)) ∞ :=
  memℓp_infty ⟨‖x‖, by
    rintro _ ⟨r, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x _⟩

def productComap : RegularProduct μ B →L[𝕜] RegularProduct μ C :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun r => (x (r.comap φ hφ) : RegularFiber μ r), productComap_memℓp μ φ hφ x⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1
    fun x => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) fun _ =>
        lp.norm_apply_le_norm ENNReal.top_ne_zero x _

theorem productComap_regular (f : HaarCrossedProduct B.action μ) :
    productComap μ φ hφ (regularProductMap μ B f) = regularProductMap μ C (crossedMap μ φ hφ he f) :=
  lp.ext (funext fun r => regularIntegrated_comap μ φ hφ he r f)

include he in
theorem productComap_mem (x : ReducedEnvelope μ B) :
    productComap μ φ hφ x ∈ ReducedEnvelope μ C := by
  have hx : (x : RegularProduct μ B) ∈ closure (Set.range (regularProductMap μ B)) :=
    (NonUnitalStarAlgHom.coe_range (regularProductMap μ B)) ▸ x.2
  have h := map_mem_closure (productComap μ φ hφ).continuous hx
    (t := Set.range (regularProductMap μ C)) (by
      rintro _ ⟨f, rfl⟩
      exact ⟨crossedMap μ φ hφ he f, (productComap_regular μ φ hφ he f).symm⟩)
  have e : (ReducedEnvelope μ C : Set (RegularProduct μ C)) =
      closure (Set.range (regularProductMap μ C)) := by
    change closure _ = _
    rw [NonUnitalStarAlgHom.coe_range]
  rw [← SetLike.mem_coe, e]
  exact h

def reducedMap : Reduced μ B →⋆ₙₐ[𝕜] Reduced μ C where
  toFun x := (⟨productComap μ φ hφ (show ReducedEnvelope μ B from x).1,
    productComap_mem μ φ hφ he x⟩ : ReducedEnvelope μ C)
  map_smul' c x := Subtype.ext (map_smul (productComap μ φ hφ) c (show ReducedEnvelope μ B from x).1)
  map_zero' := Subtype.ext (map_zero (productComap μ φ hφ))
  map_add' x y := Subtype.ext (map_add (productComap μ φ hφ) (show ReducedEnvelope μ B from x).1
    (show ReducedEnvelope μ B from y).1)
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem norm_reducedMap_le (x : Reduced μ B) : ‖reducedMap μ φ hφ he x‖ ≤ ‖x‖ :=
  (productComap μ φ hφ).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _)
    (show ReducedEnvelope μ B from x).1 |>.trans_eq (one_mul _)

theorem continuous_reducedMap : Continuous (reducedMap μ φ hφ he).toNonUnitalAlgHom :=
  AddMonoidHomClass.continuous_of_bound (reducedMap μ φ hφ he).toNonUnitalAlgHom 1 fun x => by
    rw [one_mul]
    exact norm_reducedMap_le μ φ hφ he x

theorem reducedMap_toReduced (f : HaarCrossedProduct B.action μ) :
    reducedMap μ φ hφ he (toReduced μ B f) = toReduced μ C (crossedMap μ φ hφ he f) :=
  Subtype.ext (productComap_regular μ φ hφ he f)

end Functoriality

end Bost.Statement
