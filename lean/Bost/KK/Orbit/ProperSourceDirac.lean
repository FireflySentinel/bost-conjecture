module

public import Bost.KK.External
public import Bost.KK.Orbit.InductionWeakMap
public import Bost.KK.Proper.TensorCone
public import Bost.KK.SuspensionIteration
public import Bost.Amenable.ProperTensorVanishing
public import Bost.Criterion.Haar.CompactInducedObjects
public import Bost.Criterion.Haar.Detection
public import Bost.MeyerNest.StableLocalizing
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MeasureTheory MeasureTheory.Measure Set Topology TopologicalSpace
open scoped ZeroAtInfty ZeroObject

namespace Bost.KK.Orbit

open External MeyerNest OAI.WeakPureInfiniteness

universe u v

section TensorDirac

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {A B D E P W : Obj.{u} ℂ G}

theorem tensorRight_map_hom (D : Obj.{u} ℂ G) (f : EquivHom A B) :
    (tensorRight D).map (ofHom f) = ofHom (Obj.tensorRightHom D f) :=
  tensorClassMap_ofHom D f

def tensorLeftHom (A : Obj.{u} ℂ G) (g : EquivHom D E) :
    EquivHom (A.tensor D) (A.tensor E) :=
  ⟨tensorMap (NonUnitalStarAlgHom.id ℂ _) g.toHom,
    tensorMap_equivariant A.alg.action D.alg.action A.alg.action E.alg.action
      (NonUnitalStarAlgHom.id ℂ _) g.toHom (fun _ _ => rfl) g.equivariant⟩

theorem tensorSquare (g : EquivHom D E) (f : A ⟶ B) :
    (tensorRight D).map f ≫ ofHom (tensorLeftHom B g) =
      ofHom (tensorLeftHom A g) ≫ (tensorRight E).map f := by
  apply KK_natural_ofHom (U := tensorRight D) (V := tensorRight E)
    (fun X => ofHom (tensorLeftHom X g)) _ f
  intro X Y h
  rw [tensorRight_map_hom, tensorRight_map_hom, ← ofHom_comp, ← ofHom_comp]
  apply congrArg ofHom
  apply EquivHom.ext
  intro z
  change ((tensorMap (NonUnitalStarAlgHom.id ℂ _) g.toHom).comp
      (tensorMap h.toHom (NonUnitalStarAlgHom.id ℂ _))) z =
    ((tensorMap h.toHom (NonUnitalStarAlgHom.id ℂ _)).comp
      (tensorMap (NonUnitalStarAlgHom.id ℂ _) g.toHom)) z
  simp only [← tensorMap_comp, NonUnitalStarAlgHom.comp_id, NonUnitalStarAlgHom.id_comp]

theorem tensorFlipSquare (A : Obj.{u} ℂ G) (g : EquivHom D E) :
    ofHom (Obj.tensorRightHom A g) ≫ (tensorFlipIso E A).hom =
      (tensorFlipIso D A).hom ≫ ofHom (tensorLeftHom A g) := by
  change ofHom (Obj.tensorRightHom A g) ≫ ofHom (tensorFlipHom E A) =
    ofHom (tensorFlipHom D A) ≫ ofHom (tensorLeftHom A g)
  rw [← ofHom_comp, ← ofHom_comp]
  apply congrArg ofHom
  apply EquivHom.ext
  intro z
  let i := NonUnitalStarAlgHom.id ℂ A.alg.carrier
  change shrinkEquiv.symm (flipMinimal (shrinkEquiv (shrinkEquiv.symm
      (minimalMapBoth g.toHom i (shrinkEquiv z))))) =
    shrinkEquiv.symm (minimalMapBoth i g.toHom (shrinkEquiv (shrinkEquiv.symm
      (flipMinimal (shrinkEquiv z)))))
  simpa only [Equiv.apply_symm_apply] using
    congrArg shrinkEquiv.symm (flipMinimal_natural g.toHom i (shrinkEquiv z))

private theorem tensorUnitSquare (g : EquivHom D E) :
    ofHom (tensorLeftHom Obj.unit g) ≫ (tensorRightUnitIso E).hom =
      (tensorRightUnitIso D).hom ≫ ofHom g := by
  have h : (tensorRightUnitIso D).inv ≫ ofHom (tensorLeftHom Obj.unit g) =
      ofHom g ≫ (tensorRightUnitIso E).inv := by
    change ofHom (Obj.unitTensorIn D) ≫ ofHom (tensorLeftHom Obj.unit g) =
      ofHom g ≫ ofHom (Obj.unitTensorIn E)
    rw [← ofHom_comp, ← ofHom_comp]
    apply congrArg ofHom
    apply EquivHom.ext
    intro z
    change tensorMap (NonUnitalStarAlgHom.id ℂ _) g.toHom
      (shrinkUp (minimalElementary (1 : CUnit.{u}) z)) =
      shrinkUp (minimalElementary (1 : CUnit.{u}) (g.toHom z))
    simp only [tensorMap_elem, NonUnitalStarAlgHom.coe_id, id_eq]
  apply (cancel_epi (tensorRightUnitIso D).inv).mp
  rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

def tensorDirac (d : P ⟶ Obj.unit) (W : Obj.{u} ℂ G) :
    W.tensor P ⟶ W :=
  (tensorFlipIso W P).hom ≫ (tensorRight W).map d ≫ (tensorRightUnitIso W).hom

theorem tensorDirac_naturality (d : P ⟶ Obj.unit) (f : D ⟶ E) :
    (tensorRight P).map f ≫ tensorDirac d E = tensorDirac d D ≫ f := by
  apply KK_natural_ofHom (U := tensorRight P) (V := 𝟭 (Obj.{u} ℂ G)) (tensorDirac d) _ f
  intro X Y g
  change (tensorRight P).map (ofHom g) ≫
      ((tensorFlipIso Y P).hom ≫ (tensorRight Y).map d ≫ (tensorRightUnitIso Y).hom) =
    ((tensorFlipIso X P).hom ≫ (tensorRight X).map d ≫ (tensorRightUnitIso X).hom) ≫ ofHom g
  rw [tensorRight_map_hom, ← Category.assoc (ofHom (Obj.tensorRightHom P g)), tensorFlipSquare,
    Category.assoc, ← Category.assoc (ofHom (tensorLeftHom P g)), ← tensorSquare g d,
    Category.assoc ((tensorRight X).map d), tensorUnitSquare]
  simp only [Category.assoc]

theorem orthogonal_of_dirac_tensor (d : P ⟶ Obj.unit) (hd : WeakMap d)
    (hW : ∀ N : Obj.{u} ℂ G, WeaklyContractible N → IsZero (W.tensor N))
    (hP : ∀ N : Obj.{u} ℂ G, WeaklyContractible N → IsZero (P.tensor N)) : Orthogonal W := by
  have : IsIso ((tensorRight W).map d) := map_weak_of_hom (tensorRight W) (fun g hg => by
    rw [tensorRight_map_hom]
    exact isIso_of_cone_zero _ ((hW _ hg.cone).of_iso
      ((Proper.tensorConeIso g W).symm.trans (tensorFlipIso _ _)))) hd
  have : IsIso (tensorDirac d W) := by
    unfold tensorDirac
    infer_instance
  intro N hN f
  have hz : IsZero ((tensorRight P).obj N) := (hP N hN).of_iso (tensorFlipIso N P)
  have hf : (tensorRight P).map f = 0 := hz.eq_of_tgt _ _
  apply (cancel_epi (tensorDirac d W)).mp
  rw [comp_zero, ← tensorDirac_naturality d f, hf, zero_comp]

end TensorDirac

section CompactInduction

open Criterion.Haar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option hygiene false in
local notation "𝒦" => Obj.{max u v} ℂ G
local notation "S" => (KK.suspension : 𝒦 ⥤ 𝒦)
set_option hygiene false in
local notation "Γ" => KKCone.coneClass.{max u v,v} (𝕜 := ℂ) (G := G)

local instance : Pretriangulated (Stable.Stab S) := (Γ).pretriangulated

private def tensorNull (N : 𝒦) : ObjectProperty 𝒦 := fun X => IsZero (X.tensor N)

private theorem tensorNull_iso (N : 𝒦) {X Y : 𝒦} (e : X ≅ Y) (h : tensorNull N X) :
    tensorNull N Y := h.of_iso ((tensorRight N).mapIso e).symm

private theorem tensorNull_susp (N X : 𝒦) : tensorNull N X.susp ↔ tensorNull N X := by
  let f := EquivHom.id X
  refine ⟨Proper.isZero_of_tensorSusp f N, fun h => ?_⟩
  exact ((S).map_isZero h).of_iso (Proper.tensorSuspIso f N)

private theorem tensorNull_coproduct (N : 𝒦) (I : Type) [Countable I]
    (X : I → 𝒦) (h : ∀ i, tensorNull N (X i)) : tensorNull N (∐ X) := by
  let e : Coproduct.obj X ≅ ∐ X :=
    (Coproduct.isColimit X).coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor X))
  exact tensorNull_iso N e (Proper.tensorSum_isZero X N h)

private theorem tensorNull_cone (N : 𝒦) (d : Stable.CTri S) (hd : d ∈ (Γ).mem)
    (hB : tensorNull N ((S).obj d.B)) (hC : tensorNull N d.C) : tensorNull N d.A := by
  obtain ⟨t, ⟨A,B,f,rfl⟩, ⟨e⟩⟩ := hd
  have hB' : IsZero (B.tensor N) := (tensorNull_susp N B).mp (tensorNull_iso N ((S).mapIso e.β) hB)
  have hC' : IsZero (KKCone.obj (Obj.tensorRightHom N f)) :=
    (tensorNull_iso N e.γ hC).of_iso (Proper.tensorConeIso f N).symm
  have := isIso_of_cone_zero _ hC'
  exact tensorNull_iso N e.α.symm (hB'.of_iso (asIso (ofHom (Obj.tensorRightHom N f))))

private theorem tensorNull_localizing (N : 𝒦) :
    IsLocalizing (Stable.liftProperty S (tensorNull N)) := by
  let : (tensorNull N).IsClosedUnderIsomorphisms := ⟨fun e h => tensorNull_iso N e h⟩
  exact Stable.isLocalizing_liftProperty S (tensorNull N) (tensorNull_susp N) Γ
    (tensorObj_isZero_left N (0 : 𝒦) (isZero_zero 𝒦)) (tensorNull_coproduct N) (tensorNull_cone N)

theorem compactInducedLocalizing_tensor_isZero (P N : 𝒦) (hN : WeaklyContractible N)
    (hP : localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0)) : IsZero (P.tensor N) := by
  let : (tensorNull N).IsClosedUnderIsomorphisms := ⟨fun e h => tensorNull_iso N e h⟩
  refine (Stable.liftProperty_mk S (tensorNull N) (tensorNull_susp N) P 0).mp ?_
  apply localizingClosure_le (tensorNull_localizing N) _ _ hP
  rintro T ⟨K,hK,B,⟨e⟩⟩
  let : IsClosed (K : Set G) := hK.isClosed
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : PositiveCompacts K)
  have : IsHaarMeasure μ := inferInstanceAs (IsHaarMeasure (Measure.haarMeasure (⊤ : PositiveCompacts K)))
  have hz := inducedTensor_isZero.{u,v} K N B hK μ (hN.isZero K hK)
  exact ⟨B.ind K, 0, ⟨e⟩, hz.of_iso (tensorFlipIso (B.ind K) N)⟩

open Amenable.HigsonKasparov Criterion.Haar Statement

variable (X : Type (max u v)) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]

private def stageProperSupported (Z : CocompactSubspace G X) : ProperSupportedObject G where
  obj := spaceObj ℂ Z
  space := Z
  centerHom := NonUnitalStarAlgHom.id ℂ C₀(Z, ℂ)
  central f a := by
    change f * (show C₀(Z, ℂ) from a) = (show C₀(Z, ℂ) from a) * f
    exact mul_comm _ _
  nondegenerate := by
    change Dense {a : C₀(Z, ℂ) | ∃ f b : C₀(Z, ℂ), f * b = a}
    intro a
    rw [Metric.mem_closure_iff]
    intro ε hε
    let : PartialOrder C₀(Z, ℂ) := CStarAlgebra.spectralOrder _
    let : StarOrderedRing C₀(Z, ℂ) := CStarAlgebra.spectralOrderedRing _
    let e := CStarAlgebra.increasingApproximateUnit C₀(Z, ℂ)
    obtain ⟨f,hf⟩ := ((e.tendsto_mul_right a).eventually (Metric.ball_mem_nhds a hε)).exists
    exact ⟨f * a, ⟨f,a,rfl⟩, (dist_comm a (f * a)).trans_lt hf⟩
  equivariant g f f' hf := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change f (g⁻¹ • x) = f' x
    exact (hf x).symm

theorem top_map_bijective_of_compactInduced_dirac {A B P : 𝒦} {f : A ⟶ B}
    (hf : WeakMap f) (d : P ⟶ Obj.unit) (hd : WeakMap d)
    (hP : localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0)) :
    Function.Bijective (Top.map X f) := by
  have hP' (N : 𝒦) (hN : WeaklyContractible N) : IsZero (P.tensor N) :=
    compactInducedLocalizing_tensor_isZero.{u,v} P N hN hP
  have hW (Z : CocompactSubspace G X) (N : 𝒦) (hN : WeaklyContractible N) :
      IsZero ((spaceObj ℂ Z).tensor N) :=
    ProperSupportedObject.properTensor_isZero.{u,v} (stageProperSupported X Z) N hN
  exact Top.map_bijective_of_weak X hf
    (fun Z => orthogonal_of_dirac_tensor d hd (hW Z) hP')
    (fun Z => orthogonal_of_dirac_tensor d hd (fun N hN =>
      (tensorNull_susp N (spaceObj ℂ Z)).mpr (hW Z N hN)) hP')

end CompactInduction

end Bost.KK.Orbit
