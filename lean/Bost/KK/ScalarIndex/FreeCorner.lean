module

public import Bost.KK.ScalarIndex.Object
public import Bost.KK.ScalarIndex.ProjectionCycle
public import Bost.KK.ScalarIndex.FreeModule
public import Bost.Criterion.Universal.Morita
public import Bost.Criterion.Haar.Pullback

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap

namespace Bost.KK.ScalarIndex

open Analytic Statement Criterion.Universal Factorization _root_.Bost.KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B] (ι : Type) [Fintype ι]

local notation "H" => freeModule (𝕜 := 𝕜) B ι
local notation "E" => trivialModule (𝕜 := 𝕜) B ι G
local notation "X" => trivialCoeffObj (𝕜 := 𝕜) (G := G) B
local notation "D" => HilbertModule.adjointable H

local instance freeCornerSeparable : SeparableSpace (H).V :=
  (H).separableSpace_of_generalCountablyGenerated (freeModule_countablyGenerated (𝕜 := 𝕜) B ι)

def freeCorner (i : ι) : CornerData X where
  «E» := E
  countablyGenerated := freeModule_countablyGenerated (𝕜 := 𝕜) B ι
  create := Coproduct.inj (copies (𝕜 := 𝕜) B ι) i
  annihilate := Coproduct.proj (copies (𝕜 := 𝕜) B ι) i
  adjoint b x := Coproduct.inner_inj (copies (𝕜 := 𝕜) B ι) i b x
  annihilate_create := Coproduct.proj_inj (copies (𝕜 := 𝕜) B ι) i
  create_equivariant _ _ := rfl
  annihilate_equivariant _ _ := rfl

abbrev freeCompactObj : Obj.{u} 𝕜 G := compactObj («X» := trivialCoeffObj (𝕜 := 𝕜) (G := G) B) (E)

variable (P : HilbertModule.adjointable (freeModule (𝕜 := 𝕜) B ι)) (hP : P*P=P) (hPs : star P=P)
  (hPc : P.val ∈ (freeModule (𝕜 := 𝕜) B ι).compactOperators)

def freeProjectionHom : EquivHom (scalarObj.{u,v} 𝕜 G) (freeCompactObj (𝕜 := 𝕜) (G := G) B ι) where
  toHom :=
    { toFun := fun a => ⟨Criterion.Haar.greenProjectionRep E P hP hPs (scalarDown.{u,v} 𝕜 G a),
        (H).compactOperators.smul_mem _ hPc⟩
      map_zero' := Subtype.ext (map_zero ((Criterion.Haar.greenProjectionRep E P hP hPs).comp (scalarDown.{u,v} 𝕜 G)))
      map_add' a b := Subtype.ext (map_add ((Criterion.Haar.greenProjectionRep E P hP hPs).comp (scalarDown.{u,v} 𝕜 G)) a b)
      map_mul' a b := Subtype.ext (map_mul ((Criterion.Haar.greenProjectionRep E P hP hPs).comp (scalarDown.{u,v} 𝕜 G)) a b)
      map_smul' r a := Subtype.ext (map_smul ((Criterion.Haar.greenProjectionRep E P hP hPs).comp (scalarDown.{u,v} 𝕜 G)) r a)
      map_star' a := Subtype.ext (map_star ((Criterion.Haar.greenProjectionRep E P hP hPs).comp (scalarDown.{u,v} 𝕜 G)) a) }
  equivariant g _ := Subtype.ext ((trivialModule_translate B ι G g _).symm)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

variable (Q : HilbertModule.adjointable (freeModule (𝕜 := 𝕜) B ι)) (hQ : Q*Q=Q) (hQs : star Q=Q)
  (hQc : Q.val ∈ (freeModule (𝕜 := 𝕜) B ι).compactOperators)

def freeProjectionPairCycle : (scalarObj.{u,v} 𝕜 G).Cycle X :=
  (Criterion.Haar.greenRelativeProjectionCycle E (freeModule_countablyGenerated (𝕜 := 𝕜) B ι)
    P Q hP hQ hPs hQs (fun g => trivialModule_translate B ι G g P)
    (fun g => trivialModule_translate B ι G g Q) ((H).compactOperators.sub_mem hPc hQc)).homPullback
      (scalarDown 𝕜 G) (fun _ => le_rfl) (fun _ _ => rfl)

theorem freeProjectionPair_class (i : ι) :
    cls (freeProjectionPairCycle (𝕜 := 𝕜) (G := G) B ι P hP hPs hPc Q hQ hQs hQc) =
      (ofHom (freeProjectionHom (𝕜 := 𝕜) (G := G) B ι P hP hPs hPc) -
        ofHom (freeProjectionHom (𝕜 := 𝕜) (G := G) B ι Q hQ hQs hQc)) ≫
      cls (freeCorner (𝕜 := 𝕜) (G := G) B ι i).moritaCycle := by
  let f := freeProjectionHom (𝕜 := 𝕜) (G := G) B ι P hP hPs hPc
  let g := freeProjectionHom (𝕜 := 𝕜) (G := G) B ι Q hQ hQs hQc
  let c := freeCorner (𝕜 := 𝕜) (G := G) B ι i
  let φ := (Criterion.Haar.greenProjectionRep E P hP hPs).comp (scalarDown.{u,v} 𝕜 G)
  let ψ := (Criterion.Haar.greenProjectionRep E Q hQ hQs).comp (scalarDown.{u,v} 𝕜 G)
  let hE := freeModule_countablyGenerated (𝕜 := 𝕜) B ι
  have hφ (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) : ‖φ a‖≤‖a‖ :=
    Criterion.Haar.greenProjectionRep_bound E P hP hPs (scalarDown 𝕜 G a)
  have hψ (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) : ‖ψ a‖≤‖a‖ :=
    Criterion.Haar.greenProjectionRep_bound E Q hQ hQs (scalarDown 𝕜 G a)
  have heφ (t : G) (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) : (E).translate t (φ a)=φ ((scalarObj 𝕜 G).alg.action t a) :=
    trivialModule_translate B ι G t _
  have heψ (t : G) (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) : (E).translate t (ψ a)=ψ ((scalarObj 𝕜 G).alg.action t a) :=
    trivialModule_translate B ι G t _
  have hcφ (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) : (φ a).val ∈ (H).compactOperators :=
    (H).compactOperators.smul_mem _ hPc
  have hcψ (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) : (ψ a).val ∈ (H).compactOperators :=
    (H).compactOperators.smul_mem _ hQc
  have hcp (a : (scalarObj.{u,v} 𝕜 G).alg.carrier) : (φ a).val-(ψ a).val ∈ (H).compactOperators :=
    (H).compactOperators.sub_mem (hcφ a) (hcψ a)
  have h₁ := Criterion.Haar.pullback_class f c.moritaCycle
  have h₂ := Criterion.Haar.pullback_class g c.moritaCycle
  rw [Preadditive.sub_comp,h₁,h₂,sub_eq_add_neg]
  let a : (scalarObj.{u,v} 𝕜 G).Cycle X := compactRepContinuous E hE φ hφ heφ hcφ
  let b : (scalarObj.{u,v} 𝕜 G).Cycle X := compactRepContinuous E hE ψ hψ heψ hcψ
  change cls (freeProjectionPairCycle B ι P hP hPs hPc Q hQ hQs hQc)=cls a+-cls b
  rw [show -cls b=cls b.opposite from rfl,cls_add_cls]
  exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨compactQuasihomHomotopy E hE φ ψ
    hφ hψ heφ heψ hcp hcφ hcψ⟩)).symm


end Bost.KK.ScalarIndex
