module

public import Bost.KK.ScalarIndex.MatrixReindex
public import Bost.KK.ScalarIndex.ProjectionEquiv
public import Bost.KK.ScalarIndex.ProjectionSum
public import Bost.KK.ScalarIndex.MatrixPath
public import Bost.KK.Group.AddCommGroup

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Classical unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar Uniqueness _root_.Bost.KK.Group Factorization

universe u v

variable {𝕜 : Type} [RCLike 𝕜] (B : Type u) [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SeparableSpace B]
  (ι κ : Type) [Fintype ι] [Fintype κ] (G : Type v) [Group G] [TopologicalSpace G]

local notation "H" => freeModule (𝕜 := 𝕜) B ι
local notation "K" => freeModule (𝕜 := 𝕜) B κ
local notation "L" => freeModule (𝕜 := 𝕜) B (ι ⊕ κ)
local notation "W" => sumModule (H) (K)
local notation "U" => Unitization 𝕜 B
local notation "E" => trivialModule (𝕜 := 𝕜) B ι G
local notation "F" => trivialModule (𝕜 := 𝕜) B κ G
local notation "E'" => trivialModule (𝕜 := 𝕜) B (ι⊕κ) G
local notation "τ" => (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜)
local notation "β" => (IsometricAction.trivial : IsometricAction 𝕜 G B)

local instance scalarClassesAddCommGroup : AddCommGroup (ContinuousKasparovHomotopyClasses.{0,v,0,u,u} τ β) :=
  _root_.Bost.KK.Group.instAddCommGroup τ β

abbrev projectionClass (p q : Matrix ι ι U) (hp : p*p=p) (hq : q*q=q)
    (he : ∀ i j,(p i j).fst=(q i j).fst) : ContinuousKasparovHomotopyClasses.{0,v,0,u,u} τ β :=
  Quotient.mk _ (relativeProjectionCycle B ι G p q hp hq he)

omit [Fintype κ] in
theorem projectionClass_self (p : Matrix ι ι U) (hp : p*p=p) :
    projectionClass B ι G p p hp hp (fun _ _ => rfl)=0 := by
  let c := relativeProjectionCycle B ι G p p hp hp (fun _ _ => rfl)
  have h : c.toKasparovCycle.Degenerate := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a
      apply ContinuousLinearMap.ext
      intro x
      exact SumSpace.ext rfl rfl
    · intro a
      have hs := swapAdj_square (H)
      change (((swapAdj H).val*(swapAdj H).val-1)*(show (sumModule H H).V →L[𝕜] (sumModule H H).V from c.representation a))=0
      rw [show (swapAdj H).val*(swapAdj H).val=1 from congrArg Subtype.val hs,sub_self,zero_mul]
    · intro a
      change ((swapAdj H).val-(star (swapAdj H)).val)*(show (sumModule H H).V →L[𝕜] (sumModule H H).V from c.representation a)=0
      rw [swapAdj_star,sub_self,zero_mul]
    · intro g a
      change ((sumEquivariant E E).translateMap g (swapAdj H).val-(swapAdj H).val)*(show (sumModule H H).V →L[𝕜] (sumModule H H).V from c.representation a)=0
      rw [pairSwitch_fixed E,sub_self,zero_mul]
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨degenerateHomotopy c h⟩)

omit [Fintype κ] in
theorem projectionClass_path (p q : I → Matrix ι ι U) (hp : ∀ t, p t*p t=p t) (hq : ∀ t, q t*q t=q t)
    (he : ∀ t i j,(p t i j).fst=(q t i j).fst)
    (pc : Continuous (fun t => matrixProjection B ι (p t))) (qc : Continuous (fun t => matrixProjection B ι (q t))) :
    projectionClass B ι G (p 0) (q 0) (hp 0) (hq 0) (he 0) =
      projectionClass B ι G (p 1) (q 1) (hp 1) (hq 1) (he 1) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨relativeProjectionHomotopy B ι G p q hp hq he pc qc⟩)

theorem projectionClass_reindex (e : ι ≃ κ) (p q : Matrix ι ι U) (hp : p*p=p) (hq : q*q=q)
    (he : ∀ i j,(p i j).fst=(q i j).fst) :
    projectionClass B ι G p q hp hq he =
      projectionClass B κ G (matrixReindex B ι κ e p) (matrixReindex B ι κ e q)
        (matrixReindex_idem B ι κ e p hp) (matrixReindex_idem B ι κ e q hq)
        (fun i j => he (e.symm i) (e.symm j)) := by
  exact CycleEquiv.mk_eq (projectionPairEquiv E F
    (freeModule_countablyGenerated (𝕜 := 𝕜) B ι) (freeModule_countablyGenerated (𝕜 := 𝕜) B κ)
    (freeReindex (𝕜 := 𝕜) B ι κ e) (freeReindex_inner B ι κ e) (fun _ _ => rfl)
    (matrixProjection B ι p) (matrixProjection B ι q) (matrixProjection B κ (matrixReindex B ι κ e p))
    (matrixProjection B κ (matrixReindex B ι κ e q))
    (matrixProjection_idem B ι p hp) (matrixProjection_idem B ι q hq)
    (matrixProjection_idem B κ _ (matrixReindex_idem B ι κ e p hp))
    (matrixProjection_idem B κ _ (matrixReindex_idem B ι κ e q hq))
    (matrixProjection_star B ι p hp) (matrixProjection_star B ι q hq)
    (matrixProjection_star B κ _ (matrixReindex_idem B ι κ e p hp))
    (matrixProjection_star B κ _ (matrixReindex_idem B ι κ e q hq))
    (fun g => trivialModule_translate B ι G g _) (fun g => trivialModule_translate B ι G g _)
    (fun g => trivialModule_translate B κ G g _) (fun g => trivialModule_translate B κ G g _)
    (matrixProjection_compact B ι p q hp hq he)
    (matrixProjection_compact B κ _ _ (matrixReindex_idem B ι κ e p hp) (matrixReindex_idem B ι κ e q hq)
      (fun i j => he (e.symm i) (e.symm j)))
    (matrixReindex_projection B ι κ e p hp) (matrixReindex_projection B ι κ e q hq))

omit [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SeparableSpace B]
  [Fintype ι] [Fintype κ] in
theorem scalarBlock_same (p q : Matrix ι ι U) (r s : Matrix κ κ U)
    (h : ∀ i j,(p i j).fst=(q i j).fst) (h' : ∀ i j,(r i j).fst=(s i j).fst) :
    ∀ i j,(matrixBlock B ι κ p r i j).fst=(matrixBlock B ι κ q s i j).fst := by
  rintro (i|i) (j|j)
  · exact h i j
  · rfl
  · rfl
  · exact h' i j

theorem projectionClass_block (p q : Matrix ι ι U) (r s : Matrix κ κ U)
    (hp : p*p=p) (hq : q*q=q) (hr : r*r=r) (hs : s*s=s)
    (he : ∀ i j,(p i j).fst=(q i j).fst) (he' : ∀ i j,(r i j).fst=(s i j).fst) :
    projectionClass B (ι⊕κ) G (matrixBlock B ι κ p r) (matrixBlock B ι κ q s)
      (matrixBlock_idem B ι κ p r hp hr) (matrixBlock_idem B ι κ q s hq hs)
      (scalarBlock_same B ι κ p q r s he he') = projectionClass B ι G p q hp hq he + projectionClass B κ G r s hr hs he' := by
  let E₀ := sumEquivariant E F
  let : E₀.StronglyContinuous := ⟨fun x => (continuous_const : Continuous (fun _ : G => x)).congr fun _ => rfl⟩
  let a := matrixProjection B ι p
  let b := matrixProjection B ι q
  let c := matrixProjection B κ r
  let d := matrixProjection B κ s
  have ha := matrixProjection_idem B ι p hp
  have hb := matrixProjection_idem B ι q hq
  have hc := matrixProjection_idem B κ r hr
  have hd := matrixProjection_idem B κ s hs
  have has := matrixProjection_star B ι p hp
  have hbs := matrixProjection_star B ι q hq
  have hcs := matrixProjection_star B κ r hr
  have hds := matrixProjection_star B κ s hs
  let h₁ := freeModule_countablyGenerated (𝕜 := 𝕜) B ι
  let h₂ := freeModule_countablyGenerated (𝕜 := 𝕜) B κ
  let h₃ := freeModule_countablyGenerated (𝕜 := 𝕜) B (ι⊕κ)
  have hag : ∀ g, (E).translate g a=a := fun g => trivialModule_translate B ι G g _
  have hbg : ∀ g, (E).translate g b=b := fun g => trivialModule_translate B ι G g _
  have hcg : ∀ g, (F).translate g c=c := fun g => trivialModule_translate B κ G g _
  have hdg : ∀ g, (F).translate g d=d := fun g => trivialModule_translate B κ G g _
  have hab := matrixProjection_compact B ι p q hp hq he
  have hcd := matrixProjection_compact B κ r s hr hs he'
  let e := freeSplitIso (𝕜 := 𝕜) B ι κ
  let hP := matrixBlock_idem B ι κ p r hp hr
  let hQ := matrixBlock_idem B ι κ q s hq hs
  let hPQ := scalarBlock_same B ι κ p q r s he he'
  let ev := projectionPairEquiv E' E₀ h₃ (sum_countablyGenerated h₁ h₂) e
    (freeSplit_inner B ι κ) (fun _ _ => rfl)
    (matrixProjection B (ι⊕κ) (matrixBlock B ι κ p r))
    (matrixProjection B (ι⊕κ) (matrixBlock B ι κ q s))
    (diagAdj H K (a,c)) (diagAdj H K (b,d))
    (matrixProjection_idem B (ι⊕κ) _ hP) (matrixProjection_idem B (ι⊕κ) _ hQ)
    (diagProjection_idem E F a c ha hc) (diagProjection_idem E F b d hb hd)
    (matrixProjection_star B (ι⊕κ) _ hP) (matrixProjection_star B (ι⊕κ) _ hQ)
    (diagProjection_star E F a c has hcs) (diagProjection_star E F b d hbs hds)
    (fun g => trivialModule_translate B (ι⊕κ) G g _) (fun g => trivialModule_translate B (ι⊕κ) G g _)
    (diagProjection_equivariant E F a c hag hcg) (diagProjection_equivariant E F b d hbg hdg)
    (matrixProjection_compact B (ι⊕κ) _ _ hP hQ hPQ) (diagProjection_compact E F a b c d hab hcd)
    (blockProjection_adj B ι κ p r hp hr) (blockProjection_adj B ι κ q s hq hs)
  exact (CycleEquiv.mk_eq ev).trans (CycleEquiv.mk_eq
    (diagProjectionCycleEquiv E F h₁ h₂ a b c d ha hb hc hd has hbs hcs hds hag hbg hcg hdg hab hcd))

end Bost.KK.ScalarIndex
