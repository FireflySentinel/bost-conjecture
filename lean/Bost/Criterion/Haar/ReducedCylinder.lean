module

public import Bost.Criterion.Haar.ReducedCylinderCoordinates
public import Bost.LocallyCompact.HaarSuspension

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap Topology
open scoped unitInterval CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK MeyerNest.KKCone Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v

set_option backward.isDefEq.respectTransparency false

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {A B : Obj.{u} ℂ G} (f : EquivHom A B)

local instance reducedCylinderPathCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

local instance reducedCylinderPathRing (X : Obj.{u} ℂ G) : NonUnitalNormedRing (reducedCarrier μ X) :=
  (reducedCylinderPathCStar (μ := μ) (X := X)).toNonUnitalNormedRing

local instance reducedCylinderPathNormedAdd (X : Obj.{u} ℂ G) : NormedAddCommGroup (reducedCarrier μ X) :=
  (reducedCylinderPathRing (μ := μ) (X := X)).toNormedAddCommGroup

local instance reducedCylinderPathAddGroup (X : Obj.{u} ℂ G) : AddCommGroup (reducedCarrier μ X) :=
  (reducedCylinderPathNormedAdd (μ := μ) (X := X)).toAddCommGroup

local instance reducedCylinderPathAddComm (X : Obj.{u} ℂ G) : AddCommMonoid (reducedCarrier μ X) :=
  (reducedCylinderPathAddGroup (μ := μ) (X := X)).toAddCommMonoid

local instance reducedCylinderPathAdd (X : Obj.{u} ℂ G) : AddMonoid (reducedCarrier μ X) :=
  (reducedCylinderPathAddComm (μ := μ) (X := X)).toAddMonoid

local instance reducedCylinderPathSpace (X : Obj.{u} ℂ G) : NormedSpace ℂ (reducedCarrier μ X) :=
  (reducedCylinderPathCStar (μ := μ) (X := X)).toNormedSpace

local instance reducedCylinderPathStar (X : Obj.{u} ℂ G) : StarRing (reducedCarrier μ X) :=
  (reducedCylinderPathCStar (μ := μ) (X := X)).toStarRing

local instance reducedCylinderPathAlgebra (X : Obj.{u} ℂ G) : NonUnitalRing (reducedCarrier μ X) :=
  (reducedCylinderPathRing (μ := μ) (X := X)).toNonUnitalRing

local instance reducedCylinderPathSMul (X : Obj.{u} ℂ G) : SMul ℂ (reducedCarrier μ X) :=
  (reducedCylinderPathSpace (μ := μ) (X := X)).toModule.toSMul

local notation "Cyl" => cylinderObj f
local notation "W" => reducedCarrier μ Cyl
local notation "P" => reducedCarrier μ B
local notation "Q" => reducedCarrier μ B.path
local notation "U" => reducedCarrier μ A
local notation "V" => P × C(I,P) × U
local notation "e" =>
  Bost.Analytic.IsometricStarAlgebraEquiv.toLinearIsometryEquiv (reducedHaarPathEquiv B.alg.action μ)
local notation "J" => cylinderReducedCoordinate μ f

def continuousReducedLinearMap {X Y : Type*}
    [NonUnitalNormedRing X] [NormedSpace ℂ X] [NonUnitalNormedRing Y] [NormedSpace ℂ Y]
    (f : X →ₙₐ[ℂ] Y) (hf : Continuous f) : X →L[ℂ] Y where
  toFun := f
  map_add' := map_add f
  map_smul' := map_smul f
  cont := hf

def cylinderCoordinateCLM {X Y : Obj.{u} ℂ G} (g : EquivHom X Y) :=
  @continuousReducedLinearMap (reducedCarrier μ X) (reducedCarrier μ Y)
    (reducedCylinderPathRing (μ := μ) (X := X)) (reducedCylinderPathSpace (μ := μ) (X := X))
    (reducedCylinderPathRing (μ := μ) (X := Y)) (reducedCylinderPathSpace (μ := μ) (X := Y))
    (reducedCrossed μ g) (continuous_reducedCrossed μ g)

def cylinderCoordinates : W →L[ℂ] V :=
  (cylinderCoordinateCLM μ (quotient f)).prod
    (((e).toLinearIsometry.toContinuousLinearMap.comp (cylinderCoordinateCLM μ (cylinderPath f))).prod
      (cylinderCoordinateCLM μ (project f)))

theorem cylinderCoordinates_closedEmbedding : IsClosedEmbedding (cylinderCoordinates μ f) := by
  let h := (e).toContinuousLinearEquiv.toHomeomorph
  let T := (Homeomorph.refl P).prodCongr (h.prodCongr (Homeomorph.refl U))
  exact T.isClosedEmbedding.comp (cylinderReducedCoordinate_isClosedEmbedding μ f)

theorem reducedCylinderPath_apply (z : Q) (t : I) : e z t = reducedCrossed μ (B.ev t) z := by
  have h := reducedHaarPathEquiv_apply B.alg.action μ z t
  exact h

theorem cylinderCoordinates_eval (x : W) (t : I) :
    (cylinderCoordinates μ f x).2.1 t = reducedCrossed μ (along (EquivHom.id B) f t) x := by
  let p := cylinderPath f
  change e (reducedCrossed μ p x) t = _
  rw [reducedCylinderPath_apply]
  exact (DFunLike.congr_fun (reducedCrossed_comp μ p (B.ev t)) x).symm

theorem cylinderCoordinates_fst (x : W) : (cylinderCoordinates μ f x).1 = reducedCrossed μ (quotient f) x := rfl

theorem cylinderCoordinates_snd (x : W) : (cylinderCoordinates μ f x).2.2 = reducedCrossed μ (project f) x := rfl


private theorem exists_linear_lift_of_closedEmbedding {X Y Z T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [TopologicalSpace T]
    (i : Y →L[ℂ] Z) (hi : IsClosedEmbedding i) (L : X →L[ℂ] Z) (c : T → X) (hc : DenseRange c)
    (h : ∀ a, L (c a) ∈ Set.range i) : ∃ s : X →L[ℂ] Y, ∀ x, i (s x) = L x := by
  have hr : ∀ x, L x ∈ Set.range i :=
    isClosed_property hc (hi.isClosed_range.preimage L.continuous) h
  choose s hs using hr
  have hcomp : i ∘ s = L := funext hs
  refine ⟨{ toFun := s, map_add' := ?_, map_smul' := ?_, cont := ?_ },hs⟩
  · intro x y
    apply hi.injective
    rw [hs,map_add,map_add,hs,hs]
  · intro r x
    apply hi.injective
    rw [hs,map_smul,map_smul,hs]
    rfl
  · apply hi.isEmbedding.continuous_iff.mpr
    rw [hcomp]
    exact L.continuous

private def haarCylinderSection (a : GAlgebra.Crossed μ B.alg) : GAlgebra.Crossed μ (Cyl).alg :=
  (liftSection f).compLpL 1 μ a

omit [T2Space G] [InnerRegular μ] in
private theorem haarCylinderSection_fst (a : GAlgebra.Crossed μ B.alg) :
    crossed μ (quotient f) (haarCylinderSection μ f a) = a := by
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ (quotient f) (haarCylinderSection μ f a),
    (liftSection f).coeFn_compLpL (a : Lp B.alg.carrier 1 μ)] with g hq hs
  exact hq.trans (congrArg (quotient f).toHom hs)

omit [T2Space G] [InnerRegular μ] in
private theorem haarCylinderSection_snd (a : GAlgebra.Crossed μ B.alg) :
    crossed μ (project f) (haarCylinderSection μ f a) = 0 := by
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ (project f) (haarCylinderSection μ f a),
    (liftSection f).coeFn_compLpL (a : Lp B.alg.carrier 1 μ),
    Lp.coeFn_zero A.alg.carrier 1 μ] with g hp hs h0
  exact hp.trans ((congrArg (project f).toHom hs).trans h0.symm)

omit [T2Space G] [InnerRegular μ] in
private theorem haarCylinderSection_eval (a : GAlgebra.Crossed μ B.alg) (t : I) :
    crossed μ (along (EquivHom.id B) f t) (haarCylinderSection μ f a) =
      leftEndpointWeight (𝕜 := ℂ) t • a := by
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ (along (EquivHom.id B) f t) (haarCylinderSection μ f a),
    (liftSection f).coeFn_compLpL (a : Lp B.alg.carrier 1 μ),
    Lp.coeFn_smul (leftEndpointWeight (𝕜 := ℂ) t) (a : Lp B.alg.carrier 1 μ)] with g hp hs hw
  exact hp.trans ((congrArg (along (EquivHom.id B) f t).toHom hs).trans hw.symm)

def reducedCylinderSectionCoords : P →L[ℂ] V :=
  (ContinuousLinearMap.id ℂ P).prod
    ((separatedCoefficient (𝕜 := ℂ) (A := P) leftEndpointWeight).prod (0 : P →L[ℂ] U))

private theorem reducedCylinderSection_coords (a : GAlgebra.Crossed μ B.alg) :
    cylinderCoordinates μ f ((reducedComparison μ Cyl).hom (haarCylinderSection μ f a)) =
      reducedCylinderSectionCoords (B := B) (A := A) μ ((reducedComparison μ B).hom a) := by
  apply Prod.ext
  · exact (cylinderCoordinates_fst μ f _).trans
      ((reducedComparison_apply μ (quotient f) _).trans
        (congrArg (reducedComparison μ B).hom (haarCylinderSection_fst μ f a)))
  · apply Prod.ext
    · apply ContinuousMap.ext
      intro t
      exact (cylinderCoordinates_eval μ f _ t).trans
        ((reducedComparison_apply μ (along (EquivHom.id B) f t) _).trans
          ((congrArg (reducedComparison μ B).hom (haarCylinderSection_eval μ f a t)).trans
            (map_smul (reducedComparison μ B).hom _ _)))
    · exact (cylinderCoordinates_snd μ f _).trans
        ((reducedComparison_apply μ (project f) _).trans
          ((congrArg (reducedComparison μ A).hom (haarCylinderSection_snd μ f a)).trans
            (map_zero (reducedComparison μ A).hom)))

theorem exists_reducedCylinderSection :
    ∃ s : P →L[ℂ] W, ∀ z, cylinderCoordinates μ f (s z) =
      reducedCylinderSectionCoords (B := B) (A := A) μ z := by
  apply exists_linear_lift_of_closedEmbedding (cylinderCoordinates μ f)
    (cylinderCoordinates_closedEmbedding μ f) (reducedCylinderSectionCoords (B := B) (A := A) μ)
    (reducedComparison μ B).hom (denseRange_reducedComparison μ B)
  exact fun a => ⟨_,reducedCylinderSection_coords μ f a⟩

def reducedCylinderSection : P →L[ℂ] W := (exists_reducedCylinderSection μ f).choose

theorem reducedCylinderSection_apply (z : P) :
    reducedCrossed μ (quotient f) (reducedCylinderSection μ f z) = z :=
  congrArg Prod.fst ((exists_reducedCylinderSection μ f).choose_spec z)

private theorem reducedCylinderSection_compare (a : GAlgebra.Crossed μ B.alg) :
    reducedCylinderSection μ f ((reducedComparison μ B).hom a) =
      (reducedComparison μ Cyl).hom (haarCylinderSection μ f a) :=
  (cylinderCoordinates_closedEmbedding μ f).injective
    (((exists_reducedCylinderSection μ f).choose_spec _).trans (reducedCylinderSection_coords μ f a).symm)

local notation "inc" => (includeCone f)
local notation "quo" => (quotient f)
local notation "Iᵣ" => reducedCrossed μ (includeCone f)
local notation "Qᵣ" => reducedCrossed μ (quotient f)
local notation "sect" => reducedCylinderSection μ f

theorem reducedCylinderInclusion_isometry : Isometry (Iᵣ) := by
  let : PartialOrder (Cyl).alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Cyl).alg.carrier := CStarAlgebra.spectralOrderedRing _
  let : PartialOrder (obj f).alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (obj f).alg.carrier := CStarAlgebra.spectralOrderedRing _
  let : (Cyl).alg.action.StronglyContinuous := (Cyl).continuous
  let : (obj f).alg.action.StronglyContinuous := (obj f).continuous
  let : (Cyl).alg.action.PreservesStar := (Cyl).admissible.1
  let : (obj f).alg.action.PreservesStar := (obj f).admissible.1
  have h := AddMonoidHomClass.isometry_of_norm
    (universalReducedHaarMap (α := (obj f).alg.action) (β := (Cyl).alg.action) μ (inc).toHom (inc).equivariant)
    (norm_universalReducedHaarMap_of_injective (α := (obj f).alg.action) (β := (Cyl).alg.action)
      μ (inc).toHom (inc).equivariant (includeCone_injective f))
  exact h

theorem reducedCylinder_zero (x : reducedCarrier μ (obj f)) : (Qᵣ) ((Iᵣ) x) = 0 := by
  have h : (inc).comp (quo) = EquivHom.zero (obj f) B := EquivHom.ext fun _ => rfl
  have h' := (reducedCrossed_comp μ (inc) (quo)).symm.trans
    ((congrArg (reducedCrossed μ) h).trans (reducedCrossed_zero μ (obj f) B))
  exact DFunLike.congr_fun h' x

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
private theorem exists_haarCylinder_lift (a : GAlgebra.Crossed μ (Cyl).alg)
    (ha : crossed μ (quo) a = 0) :
    ∃ b : GAlgebra.Crossed μ (obj f).alg, crossed μ (inc) b = a := by
  let h := KK.RealCStar.norm_map_eq_of_injective (obj f).admissible.2.1 (Cyl).admissible.2.1
    (inc).toHom (includeCone_injective f)
  obtain ⟨b,hb⟩ := exists_mapCoefficients_preimage_of_split (μ := μ)
    (inc).toHom.toNonUnitalAlgHom (quo).toHom.toNonUnitalAlgHom h (continuous (quo)) (inc).equivariant (quo).equivariant
    (liftSection f) (fun _ => rfl) (fun _ => rfl) (fun a => (quotient_kernel f a).mp) a ha
  exact ⟨b,hb⟩

theorem reducedCylinder_kernel (x : W) (hx : (Qᵣ) x = 0) :
    ∃ y, (Iᵣ) y = x := by
  have hc : Continuous fun x : W => x - (sect) ((Qᵣ) x) :=
    continuous_id.sub ((sect).continuous.comp (continuous_reducedCrossed μ (quo)))
  have hd : ∀ x : W, x - (sect) ((Qᵣ) x) ∈ Set.range (Iᵣ) := by
    apply isClosed_property (denseRange_reducedComparison μ Cyl)
      ((reducedCylinderInclusion_isometry μ f).isClosedEmbedding.isClosed_range.preimage hc)
    intro a
    change GAlgebra.Crossed μ (Cyl).alg at a
    let b := a - haarCylinderSection μ f (crossed μ (quo) a)
    have hb : crossed μ (quo) b = 0 := by
      change crossed μ (quo) (a - haarCylinderSection μ f (crossed μ (quo) a)) = 0
      rw [map_sub,haarCylinderSection_fst,sub_self]
    obtain ⟨c,hc⟩ := exists_haarCylinder_lift μ f b hb
    refine ⟨(reducedComparison μ (obj f)).hom c,?_⟩
    have h₁ := (reducedComparison_apply μ (inc) c).trans (congrArg (reducedComparison μ Cyl).hom hc)
    have h₂ := (congrArg (sect) (reducedComparison_apply μ (quo) a)).trans
      (reducedCylinderSection_compare μ f (crossed μ (quo) a))
    have hx' := map_sub (reducedComparison μ Cyl).hom a (haarCylinderSection μ f (crossed μ (quo) a))
    have hh := h₁.trans (hx'.trans (congrArg₂ (· - ·) rfl h₂.symm))
    exact hh
  have h := hd x
  rw [hx, (sect).map_zero, sub_zero] at h
  exact h

end Bost.Criterion.Haar
