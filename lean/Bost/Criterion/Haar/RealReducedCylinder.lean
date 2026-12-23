module

public import Bost.Criterion.Haar.RealReducedCylinderCoordinates
public import Bost.LocallyCompact.HaarSuspension

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap Topology
open scoped unitInterval CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK MeyerNest.KKCone Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule
  GAlgebra.scalarTower GAlgebra.smulCommClass

set_option backward.isDefEq.respectTransparency false

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {A B : Obj.{u} ℝ G} (f : EquivHom A B)

local notation "Cyl" => cylinderObj f
local notation "W" => Reduced μ (Obj.alg Cyl)
local notation "P" => Reduced μ (Obj.alg B)
local notation "U" => Reduced μ (Obj.alg A)
local notation "V" => P × C(I,P) × U
local notation "e" => realReducedPathEvaluation μ B

def realCylinderCoordinateCLM {X Y : Obj.{u} ℝ G} (g : EquivHom X Y) :
    Reduced μ X.alg →L[ℝ] Reduced μ Y.alg where
  toFun := regularReducedCrossed μ g
  map_add' := map_add (regularReducedCrossed μ g)
  map_smul' := map_smul (regularReducedCrossed μ g)
  cont := continuous_regularReducedCrossed μ g

def realCylinderCoordinates : W →L[ℝ] V :=
  (realCylinderCoordinateCLM μ (quotient f)).prod
    (((e).comp (realCylinderCoordinateCLM μ (realCylinderPath f))).prod
      (realCylinderCoordinateCLM μ (project f)))

theorem realCylinderCoordinates_closedEmbedding : IsClosedEmbedding (realCylinderCoordinates μ f) := by
  have h := (isometry_realReducedPathEvaluation μ B).isClosedEmbedding
  exact (((Homeomorph.refl P).isClosedEmbedding).prodMap (h.prodMap (Homeomorph.refl U).isClosedEmbedding)).comp
    (realCylinderReducedCoordinate_isClosedEmbedding μ f)

theorem realCylinderCoordinates_eval (x : W) (t : I) :
    (realCylinderCoordinates μ f x).2.1 t = regularReducedCrossed μ (along (EquivHom.id B) f t) x := by
  let p := realCylinderPath f
  change e (regularReducedCrossed μ p x) t = _
  rw [realReducedPathEvaluation_apply]
  exact (DFunLike.congr_fun (regularReducedCrossed_comp μ p (B.ev t)) x).symm

theorem realCylinderCoordinates_fst (x : W) : (realCylinderCoordinates μ f x).1 = regularReducedCrossed μ (quotient f) x := rfl

theorem realCylinderCoordinates_snd (x : W) : (realCylinderCoordinates μ f x).2.2 = regularReducedCrossed μ (project f) x := rfl


private theorem exists_linear_lift_of_closedEmbedding {X Y Z T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace T]
    (i : Y →L[ℝ] Z) (hi : IsClosedEmbedding i) (L : X →L[ℝ] Z) (c : T → X) (hc : DenseRange c)
    (h : ∀ a, L (c a) ∈ Set.range i) : ∃ s : X →L[ℝ] Y, ∀ x, i (s x) = L x := by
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
      leftEndpointWeight (𝕜 := ℝ) t • a := by
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ (along (EquivHom.id B) f t) (haarCylinderSection μ f a),
    (liftSection f).coeFn_compLpL (a : Lp B.alg.carrier 1 μ),
    Lp.coeFn_smul (leftEndpointWeight (𝕜 := ℝ) t) (a : Lp B.alg.carrier 1 μ)] with g hp hs hw
  exact hp.trans ((congrArg (along (EquivHom.id B) f t).toHom hs).trans hw.symm)

def realReducedCylinderSectionCoords : P →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ P).prod
    ((separatedCoefficient (𝕜 := ℝ) (A := P) leftEndpointWeight).prod (0 : P →L[ℝ] U))

private theorem realReducedCylinderSection_coords (a : GAlgebra.Crossed μ B.alg) :
    realCylinderCoordinates μ f ((toReduced μ (Cyl).alg) (haarCylinderSection μ f a)) =
      realReducedCylinderSectionCoords (B := B) (A := A) μ ((toReduced μ (B).alg) a) := by
  apply Prod.ext
  · exact (realCylinderCoordinates_fst μ f _).trans
      ((regularReducedCrossed_apply μ (quotient f) _).trans
        (congrArg (toReduced μ (B).alg) (haarCylinderSection_fst μ f a)))
  · apply Prod.ext
    · apply ContinuousMap.ext
      intro t
      exact (realCylinderCoordinates_eval μ f _ t).trans
        ((regularReducedCrossed_apply μ (along (EquivHom.id B) f t) _).trans
          ((congrArg (toReduced μ (B).alg) (haarCylinderSection_eval μ f a t)).trans
            (map_smul (toReduced μ (B).alg) _ _)))
    · exact (realCylinderCoordinates_snd μ f _).trans
        ((regularReducedCrossed_apply μ (project f) _).trans
          ((congrArg (toReduced μ (A).alg) (haarCylinderSection_snd μ f a)).trans
            (map_zero (toReduced μ (A).alg))))

theorem exists_realReducedCylinderSection :
    ∃ s : P →L[ℝ] W, ∀ z, realCylinderCoordinates μ f (s z) =
      realReducedCylinderSectionCoords (B := B) (A := A) μ z := by
  apply exists_linear_lift_of_closedEmbedding (realCylinderCoordinates μ f)
    (realCylinderCoordinates_closedEmbedding μ f) (realReducedCylinderSectionCoords (B := B) (A := A) μ)
    (toReduced μ (B).alg) (denseRange_toReduced μ (B).alg)
  exact fun a => ⟨_,realReducedCylinderSection_coords μ f a⟩

def realReducedCylinderSection : P →L[ℝ] W := (exists_realReducedCylinderSection μ f).choose

theorem realReducedCylinderSection_apply (z : P) :
    regularReducedCrossed μ (quotient f) (realReducedCylinderSection μ f z) = z :=
  congrArg Prod.fst ((exists_realReducedCylinderSection μ f).choose_spec z)

private theorem realReducedCylinderSection_compare (a : GAlgebra.Crossed μ B.alg) :
    realReducedCylinderSection μ f ((toReduced μ (B).alg) a) =
      (toReduced μ (Cyl).alg) (haarCylinderSection μ f a) :=
  (realCylinderCoordinates_closedEmbedding μ f).injective
    (((exists_realReducedCylinderSection μ f).choose_spec _).trans (realReducedCylinderSection_coords μ f a).symm)

local notation "inc" => (includeCone f)
local notation "quo" => (quotient f)
local notation "Iᵣ" => regularReducedCrossed μ (includeCone f)
local notation "Qᵣ" => regularReducedCrossed μ (quotient f)
local notation "sect" => realReducedCylinderSection μ f

theorem realReducedCylinderInclusion_isometry : Isometry (Iᵣ) := by
  exact isometry_regularReducedCrossed μ (includeCone f) (includeCone_injective f)

theorem realReducedCylinder_zero (x : Reduced μ ((obj f)).alg) : (Qᵣ) ((Iᵣ) x) = 0 := by
  have h : (inc).comp (quo) = EquivHom.zero (obj f) B := EquivHom.ext fun _ => rfl
  have h' := (regularReducedCrossed_comp μ (inc) (quo)).symm.trans
    ((congrArg (regularReducedCrossed μ) h).trans (regularReducedCrossed_zero μ (obj f) B))
  exact DFunLike.congr_fun h' x

omit [T2Space G] [InnerRegular μ] in
private theorem exists_haarCylinder_lift (a : GAlgebra.Crossed μ (Cyl).alg)
    (ha : crossed μ (quo) a = 0) :
    ∃ b : GAlgebra.Crossed μ (obj f).alg, crossed μ (inc) b = a := by
  let h := real_equivHom_norm_of_injective (includeCone f) (includeCone_injective f)
  let r := splitCoefficientRetraction
    (i := (inc).toHom.toNonUnitalAlgHom) (q := (quo).toHom.toNonUnitalAlgHom)
    (s := liftSection f) (hi := h) (hq := continuous (quo))
    (hSplit := fun _ => rfl) (hZero := fun _ => rfl) (hLift := fun x => (quotient_kernel f x).mp)
  let b : GAlgebra.Crossed μ (obj f).alg := r.compLpL 1 μ (a : Lp (Cyl).alg.carrier 1 μ)
  refine ⟨b, HaarCrossedProduct.ext ?_⟩
  have hq : (fun g => (quo).toHom (a g)) =ᵐ[μ] (0 : G → B.alg.carrier) :=
    (crossed_ae μ (quo) a).symm.trans (ha.symm ▸ Lp.coeFn_zero B.alg.carrier 1 μ)
  filter_upwards [crossed_ae μ (inc) b,r.coeFn_compLpL (a : Lp (Cyl).alg.carrier 1 μ),hq]
    with g hg hb hqg
  have hr := splitCoefficientRetraction_apply
    (i := (inc).toHom.toNonUnitalAlgHom) (q := (quo).toHom.toNonUnitalAlgHom)
    (s := liftSection f) (hi := h) (hq := continuous (quo))
    (hSplit := fun _ => rfl) (hZero := fun _ => rfl) (hLift := fun x => (quotient_kernel f x).mp) (a g)
  have hz : liftSection f ((quo).toHom (a g)) = 0 :=
    (congrArg (liftSection f) hqg).trans (map_zero (liftSection f))
  exact hg.trans ((congrArg (inc).toHom (show b g = r (a g) from hb)).trans
    (hr.trans ((congrArg ((a g) - ·) hz).trans (sub_zero _))))

theorem realReducedCylinder_kernel (x : W) (hx : (Qᵣ) x = 0) :
    ∃ y, (Iᵣ) y = x := by
  have hc : Continuous fun x : W => x - (sect) ((Qᵣ) x) :=
    continuous_id.sub ((sect).continuous.comp (continuous_regularReducedCrossed μ (quo)))
  have hd : ∀ x : W, x - (sect) ((Qᵣ) x) ∈ Set.range (Iᵣ) := by
    apply isClosed_property (denseRange_toReduced μ (Cyl).alg)
      ((realReducedCylinderInclusion_isometry μ f).isClosedEmbedding.isClosed_range.preimage hc)
    intro a
    change GAlgebra.Crossed μ (Cyl).alg at a
    let b := a - haarCylinderSection μ f (crossed μ (quo) a)
    have hb : crossed μ (quo) b = 0 := by
      change crossed μ (quo) (a - haarCylinderSection μ f (crossed μ (quo) a)) = 0
      rw [map_sub,haarCylinderSection_fst,sub_self]
    obtain ⟨c,hc⟩ := exists_haarCylinder_lift μ f b hb
    refine ⟨(toReduced μ ((obj f)).alg) c,?_⟩
    have h₁ := (regularReducedCrossed_apply μ (inc) c).trans (congrArg (toReduced μ (Cyl).alg) hc)
    have h₂ := (congrArg (sect) (regularReducedCrossed_apply μ (quo) a)).trans
      (realReducedCylinderSection_compare μ f (crossed μ (quo) a))
    exact h₁.trans ((map_sub (toReduced μ (Cyl).alg) _ _).trans (congrArg₂ (· - ·) rfl h₂.symm))
  have h := hd x
  rwa [hx,map_zero,sub_zero] at h

end Bost.Criterion.Haar
