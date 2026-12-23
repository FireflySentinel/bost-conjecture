module

public import Bost.Criterion.Haar.StageTop
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public noncomputable section

open scoped Classical

namespace Bost.Analytic.KasparovCycle.PushWitness

open KK.Group Statement ContinuousLinearMap

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {A B C : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {a b : KasparovCycle.{u} α β} {p q : KasparovCycle.{u} α γ}
  {η : B →⋆ₙₐ[𝕜] C} (w : PushWitness a η p) (z : PushWitness b η q)

local notation "M" => a.E.hilbert
local notation "N" => b.E.hilbert
local notation "P" => p.E.hilbert
local notation "Q" => q.E.hilbert

def sumCreation : SumSpace (M) (N) →L[𝕜] (C →L[𝕜] SumSpace (P) (Q)) :=
  let L := (prodToSum (P) (Q)).comp (ContinuousLinearMap.inl 𝕜 (P).V (Q).V)
  let R := (prodToSum (P) (Q)).comp (ContinuousLinearMap.inr 𝕜 (P).V (Q).V)
  let l := w.T.comp ((ContinuousLinearMap.fst 𝕜 (M).V (N).V).comp (sumToProd (M) (N)))
  let r := z.T.comp ((ContinuousLinearMap.snd 𝕜 (M).V (N).V).comp (sumToProd (M) (N)))
  ((ContinuousLinearMap.compL 𝕜 C (P).V (SumSpace (P) (Q))) L).comp l +
    ((ContinuousLinearMap.compL 𝕜 C (Q).V (SumSpace (P) (Q))) R).comp r

omit [CStarRing A] in
theorem sumCreation_apply (x : SumSpace (M) (N)) (c : C) :
    sumCreation w z x c = sumMk (P) (Q) (w.T x.1 c) (z.T x.2 c) :=
  SumSpace.ext (add_zero _) (zero_add _)

omit [CStarRing A] in
theorem sumCreation_dense : Dense (Submodule.span 𝕜 (Set.range fun p : SumSpace (M) (N) × C =>
    sumCreation w z p.1 p.2) : Set (SumSpace (P) (Q))) := by
  let S := Submodule.span 𝕜 (Set.range fun p : SumSpace (M) (N) × C => sumCreation w z p.1 p.2)
  let L := (prodToSum (P) (Q)).comp (ContinuousLinearMap.inl 𝕜 (P).V (Q).V)
  let R := (prodToSum (P) (Q)).comp (ContinuousLinearMap.inr 𝕜 (P).V (Q).V)
  have hl : Submodule.span 𝕜 (Set.range fun p : (M).V × C => w.T p.1 p.2) ≤ S.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨e,c⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨(sumMk (M) (N) e 0,c),?_⟩
    change sumCreation w z (sumMk (M) (N) e 0) c = L (w.T e c)
    rw [sumCreation_apply]
    exact SumSpace.ext rfl (congrArg (fun f : C →L[𝕜] (Q).V => f c) z.T.map_zero)
  have hr : Submodule.span 𝕜 (Set.range fun p : (N).V × C => z.T p.1 p.2) ≤ S.comap R.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨e,c⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨(sumMk (M) (N) 0 e,c),?_⟩
    change sumCreation w z (sumMk (M) (N) 0 e) c = R (z.T e c)
    rw [sumCreation_apply]
    exact SumSpace.ext (congrArg (fun f : C →L[𝕜] (P).V => f c) w.T.map_zero) rfl
  intro u
  have h₁ : L u.1 ∈ S.topologicalClosure :=
    closure_minimal (fun x hx => show L x ∈ S.topologicalClosure from subset_closure (show L x ∈ S from hl hx))
      (S.isClosed_topologicalClosure.preimage L.continuous) (w.dense u.1)
  have h₂ : R u.2 ∈ S.topologicalClosure :=
    closure_minimal (fun x hx => show R x ∈ S.topologicalClosure from subset_closure (show R x ∈ S from hr hx))
      (S.isClosed_topologicalClosure.preimage R.continuous) (z.dense u.2)
  have hu : u = L u.1 + R u.2 := SumSpace.ext (add_zero _).symm (zero_add _).symm
  rw [hu]
  exact S.topologicalClosure.add_mem h₁ h₂

def sum : PushWitness (sumCycle a b) η (sumCycle p q) where
  T := sumCreation w z
  inner x y c d := by
    let x' : SumSpace (M) (N) := x
    let y' : SumSpace (M) (N) := y
    change sumInner (P) (Q) (sumCreation w z x' c) (sumCreation w z y' d) =
      star c * (η (sumInner (M) (N) x' y') * d)
    rw [sumCreation_apply,sumCreation_apply]
    change (P).inner (w.T x'.1 c) (w.T y'.1 d) + (Q).inner (z.T x'.2 c) (z.T y'.2 d) =
      star c * (η ((M).inner x'.1 y'.1 + (N).inner x'.2 y'.2) * d)
    rw [w.inner,z.inner,map_add,add_mul,mul_add]
  right x c d := by
    let x' : SumSpace (M) (N) := x
    change sumCreation w z x' (c*d) = sumRight (P) (Q) d (sumCreation w z x' c)
    rw [sumCreation_apply,sumCreation_apply]
    exact SumSpace.ext (w.right x'.1 c d) (z.right x'.2 c d)
  dense := sumCreation_dense w z
  rep d x c := by
    let x' : SumSpace (M) (N) := x
    change diagOp (P) (Q) (p.representation d) (q.representation d) (sumCreation w z x' c) =
      sumCreation w z (diagOp (M) (N) (a.representation d) (b.representation d) x') c
    rw [sumCreation_apply,sumCreation_apply]
    exact SumSpace.ext (w.rep d x'.1 c) (z.rep d x'.2 c)
  grading x c := by
    let x' : SumSpace (M) (N) := x
    change diagOp (P) (Q) p.grading.val q.grading.val (sumCreation w z x' c) =
      sumCreation w z (diagOp (M) (N) a.grading.val b.grading.val x') c
    rw [sumCreation_apply,sumCreation_apply]
    exact SumSpace.ext (w.grading x'.1 c) (z.grading x'.2 c)
  act g x c := by
    let x' : SumSpace (M) (N) := x
    change (sumEquivariant p.E q.E).act g (sumCreation w z x' c) =
      sumCreation w z (sumMk (M) (N) (a.E.act g x'.1) (b.E.act g x'.2)) (γ g c)
    rw [sumCreation_apply,sumCreation_apply]
    exact SumSpace.ext (w.act g x'.1 c) (z.act g x'.2 c)
  operator x c := by
    let x' : SumSpace (M) (N) := x
    change diagOp (P) (Q) p.operator.val q.operator.val (sumCreation w z x' c) =
      sumCreation w z (diagOp (M) (N) a.operator.val b.operator.val x') c
    rw [sumCreation_apply,sumCreation_apply]
    exact SumSpace.ext (w.operator x'.1 c) (z.operator x'.2 c)

end Bost.Analytic.KasparovCycle.PushWitness
