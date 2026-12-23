module

public import Bost.Graph.PairEvaluation
public import Bost.Graph.Ambient
public import Bost.Analytic.RelativeIdealK

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy Matrix.Norms.Operator
open Bost.TopK Bost.Spec Bost.Analytic Bost.KTheory Bost.Finite
open MeasureTheory MeasureTheory.Measure

namespace Bost.Graph


section Matrix

variable {Y κ : Type} [Fintype Y] [Fintype κ] [DecidableEq κ]
    {R S : Type*} [NormedRing R] [NormedRing S] [NormedAlgebra ℂ R] [NormedAlgebra ℂ S]

def matrixValAt (D : Subalgebra ℂ (Matrix κ κ C(Y → I, R))) (y : Y → I) :
    D →A[ℂ] Matrix κ κ R where
  toFun F := valAt y F.val
  map_one' := by
    change valAt y (1 : Matrix κ κ C(Y → I, R)) = 1
    simpa only [map_one] using
      (valAt_algebraMap (S := R) (κ := κ) y (1 : ℂ))
  map_mul' F F' := valAt_mul y F.val F'.val
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := valAt_algebraMap y c
  cont := continuous_matrix fun i j =>
    (continuous_eval_const y).comp (continuous_subtype_val.matrix_elem i j)

def matrixMapHom (κ : Type) [Fintype κ] [DecidableEq κ] (f : R →A[ℂ] S) :
    Matrix κ κ R →A[ℂ] Matrix κ κ S where
  toAlgHom := f.toAlgHom.mapMatrix
  cont := continuous_id.matrix_map f.continuous

theorem continuous_matrixValAt (D : Subalgebra ℂ (Matrix κ κ C(Y → I, R))) :
    Continuous fun z : (Y → I) × D => matrixValAt D z.1 z.2 :=
  continuous_matrix fun i j => continuous_eval.comp
    (((continuous_subtype_val.matrix_elem i j).comp continuous_snd).prodMk continuous_fst)

end Matrix

section Family

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {Y κ : Type} [Fintype Y] [Fintype κ] [DecidableEq κ]
  {n : ℕ} (z : κ → EFin X) (τ : Fin n → Y) (θ : ℝ)

local notation "𝔏" => LocallyCompact.HaarCrossedProduct α μ
local notation "𝔅" => Analytic.BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

def ambientEvaluation : Evaluation (E := ↥(ambient α μ z τ θ)) (QE := ↥(scalarAmbient G z τ θ))
    (F := Matrix κ κ 𝔅) (QF := Matrix κ κ ℂ) (ambientQuotient α μ z τ θ)
    (matrixMapHom κ (scalarQuotient ℂ («I» := 𝔏))) Y where
  ev := matrixValAt (ambient α μ z τ θ)
  cont := continuous_matrixValAt _
  quot y := ⟨matrixValAt (scalarAmbient G z τ θ) y, by ext F i j; rfl⟩
  bdry y hy := by
    refine ⟨(matrixValAt (ambient α μ z τ θ) y).comp (ambientSection α μ z τ θ), ?_⟩
    apply ContinuousAlgHom.ext
    intro F
    exact ((F.property y).2 (Or.inl hy)).symm

theorem transferSubsingleton {D F : Type*} {f : D → F} (hf : Function.Bijective f) :
    Subsingleton D → Subsingleton F := fun _ => hf.2.subsingleton

private structure SplitRelativeSquare {F E Q : Type*}
    [NormedRing F] [NormedRing E] [NormedRing Q]
    [NormedAlgebra ℂ F] [NormedAlgebra ℂ E] [NormedAlgebra ℂ Q]
    (p : F →A[ℂ] ℂ) (q : E →A[ℂ] Q) where
  f : F →A[ℂ] E
  k : ℂ →A[ℂ] Q
  commutes : q.comp f = k.comp p
  embedding : Topology.IsEmbedding f
  liftZero : ∀ e, q e = 0 → ∃ a, p a = 0 ∧ f a = e
  s : Q →A[ℂ] E
  hs : q.comp s = ContinuousAlgHom.id ℂ Q
  t : ℂ →A[ℂ] F
  ht : p.comp t = ContinuousAlgHom.id ℂ ℂ

private def SplitRelativeSquare.equiv {F E Q : Type*}
    [NormedRing F] [NormedRing E] [NormedRing Q]
    [NormedAlgebra ℂ F] [NormedAlgebra ℂ E] [NormedAlgebra ℂ Q]
    {p : F →A[ℂ] ℂ} {q : E →A[ℂ] Q} (d : SplitRelativeSquare p q) (j : ℤ) :=
  relativeIdealKEquiv p q d.f d.k d.commutes d.embedding d.liftZero d.s d.hs d.t d.ht j

private def ambientSquare (i₀ : κ) :
    SplitRelativeSquare (F := BanachUnitization ℂ (SupportIdeal α μ z τ θ))
      (E := ↥(ambient α μ z τ θ)) (Q := ↥(scalarAmbient G z τ θ))
      (scalarQuotient ℂ («I» := SupportIdeal α μ z τ θ))
      (ambientQuotient α μ z τ θ) where
  f := idealAmbient α μ z τ θ
  k := scalarUnit z τ θ
  commutes := idealAmbient_square α μ z τ θ
  embedding := isEmbedding_idealAmbient α μ z τ θ i₀
  liftZero := idealAmbient_liftZero α μ z τ θ
  s := ambientSection α μ z τ θ
  hs := ambientQuotient_section α μ z τ θ
  t := scalarSection ℂ
  ht := scalarQuotient_section ℂ

attribute [local irreducible] HomotopyGroup.commGroup in
omit [Fintype Y] in
theorem ambient_vanishing (i₀ : κ) (hv : Subsingleton (NonUnitalK ℂ
    («I» := SupportIdeal α μ z τ θ) 0)) :
    Subsingleton (RelativeK (𝕜 := ℂ) (E := ↥(ambient α μ z τ θ))
      (Q := ↥(scalarAmbient G z τ θ)) (ambientQuotient α μ z τ θ) 0) := by
  let e := ((ambientSquare α μ z τ θ i₀).equiv 0).toEquiv
  refine ⟨fun x y => e.symm.injective (Subtype.ext ?_)⟩
  let a : NonUnitalK ℂ («I» := SupportIdeal α μ z τ θ) 0 :=
    ⟨(e.symm x).val, (e.symm x).property⟩
  let b : NonUnitalK ℂ («I» := SupportIdeal α μ z τ θ) 0 :=
    ⟨(e.symm y).val, (e.symm y).property⟩
  exact congrArg Subtype.val (hv.elim a b)


def familyElement (P : C(Y → I, Idempotent 𝔅 κ))
    (hP : ∀ x ∈ Outside τ θ, scalarFamily P x = P x)
    (hA : ∀ x, Allowed α μ z τ θ x (P x).val) : ambient α μ z τ θ :=
  ⟨Matrix.of fun i j => ⟨fun x => (P x).val i j, P.continuous.subtype_val.matrix_elem i j⟩,
    fun x => ⟨hA x, fun hx => congrArg Subtype.val (hP x hx)⟩⟩

omit [Fintype Y] in
theorem familyElement_idem (P : C(Y → I, Idempotent 𝔅 κ))
    (hP : ∀ x ∈ Outside τ θ, scalarFamily P x = P x)
    (hA : ∀ x, Allowed α μ z τ θ x (P x).val) :
    familyElement α μ z τ θ P hP hA * familyElement α μ z τ θ P hP hA =
      familyElement α μ z τ θ P hP hA := by
  let a := familyElement α μ z τ θ P hP hA
  apply Subtype.ext
  refine Matrix.ext fun i j => ContinuousMap.ext fun x => ?_
  have he : valAt x (a.val * a.val) = valAt x a.val :=
    (valAt_mul x a.val a.val).trans (P x).property
  exact congrFun (congrFun he i) j

end Family

section Vanishing

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {κ : Type} {b : ℕ} [Fintype κ] [DecidableEq κ]
  {n : ℕ} (z : κ → EFin X) (τ : Fin n → axis ℂ 0 (b + 1)) (θ : ℝ)

local notation "𝔏" => LocallyCompact.HaarCrossedProduct α μ
local notation "𝔅" => Analytic.BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

theorem pairVanishing (P : C(axis ℂ 0 (b + 1) → I, Idempotent 𝔅 κ))
    (hP : ∀ x ∈ Outside τ θ, scalarFamily P x = P x)
    (hA : ∀ x, Allowed α μ z τ θ x (P x).val)
    (hv : Subsingleton (NonUnitalK ℂ («I» := SupportIdeal α μ z τ θ) 0)) :
    classAt (𝕜 := ℂ) (j := 0) b (pairDifferenceCube P (scalarFamily P)
      fun x hx => (hP x (Or.inl hx)).symm) = 0 := by
  cases isEmpty_or_nonempty κ with
  | inl h =>
    have he : pairDifferenceCube P (scalarFamily P) (fun x hx => (hP x (Or.inl hx)).symm) =
        GenLoop.const := GenLoop.ext _ _ fun _ => Subtype.ext (Matrix.ext fun i => isEmptyElim i)
    rw [he, classAt_const]
  | inr h =>
    exact pairVanishing_of_eval (ambientEvaluation α μ z τ θ) (ambientSection α μ z τ θ)
      (ambientQuotient_section α μ z τ θ) (ambient_vanishing α μ z τ θ h.some hv)
      (familyElement α μ z τ θ P hP hA) (familyElement_idem α μ z τ θ P hP hA)
      P (scalarFamily P) (fun x hx => (hP x (Or.inl hx)).symm) (fun _ => rfl) (fun _ => rfl)

end Vanishing

end Bost.Graph
