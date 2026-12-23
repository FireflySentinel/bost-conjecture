module

public import Bost.Almost.GradedExteriorCycle
public import Bost.KK.External.StandardTensor
public import Bost.KK.External.GeneralCycle
public import Bost.KK.External.SpanningMap
public import Bost.Analytic.HilbertModuleApproximateUnit

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness
open Bost.KK.External.TensorModel
open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.GradedExterior

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type*} [Group G] [TopologicalSpace G] {N B : Type}
  [NonUnitalCStarAlgebra N] [SeparableSpace N] [NonUnitalCStarAlgebra B] [SeparableSpace B]
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {β : IsometricAction ℂ G B} [β.PreservesStar] {κ : CoefficientGrading β}
  (η : GradedKasparovCycle.{0} (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ G ℂ)) κ)
  (D : GradedKasparovCycle.{0} κ (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ G ℂ)))
  (sec : η.E.hilbert.V →L[ℂ] B) (hsurj : Function.Surjective sec)
  (hinner : ∀ x y, star (sec x) * sec y = η.E.hilbert.inner x y)
  {L₀ : Type} [NonUnitalCStarAlgebra L₀]
  {e₀ : ModuleEmbedding (N := N) (L₀ := L₀) η.E.hilbert} (o₀ : OperatorEmbedding e₀)
  {δ₀ : IsometricAction ℂ G L₀} [δ₀.PreservesStar] (a₀ : EquivariantEmbedding (E := η.E) e₀ δ₀)
  {γ₀ : IsometricAction ℂ GradingGroup L₀} [γ₀.PreservesStar]
  (gr₀ : EquivariantEmbedding (E := η.moduleGrading.groupModule) e₀ γ₀)
  {L₁ : Type} [NonUnitalCStarAlgebra L₁]
  {e : ModuleEmbedding (N := N) (L₀ := L₁) D.E.hilbert} (o : OperatorEmbedding e)
  {δ₁ : IsometricAction ℂ G L₁} [δ₁.PreservesStar] (a₁ : EquivariantEmbedding (E := D.E) e δ₁)
  {γ₁ : IsometricAction ℂ GradingGroup L₁} [γ₁.PreservesStar]
  (gr₁ : EquivariantEmbedding (E := D.moduleGrading.groupModule) e γ₁)

local instance : TopologicalSpace GradingGroup := ⊥
local instance : (IsometricAction.trivial : IsometricAction ℂ G ℂ).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "lift" => standardTensorIso e₀ sec hsurj hinner
local notation "ρD" => Embedded.exteriorRep D o (N := N)
local notation "ρη" => Embedded.exteriorRep η o₀ (N := N)

def creationOn : (hilb e₀).V →L[ℂ] ((hilb e).V →L[ℂ] (hilb e).V) :=
  (Embedded.exteriorRepCLM D o (N := N)).comp
    (standardTensorIso e₀ sec hsurj hinner).toLinearIsometry.toContinuousLinearMap

local notation "J" => creationOn η D sec hsurj hinner o

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_apply (x : (hilb e₀).V) (y : (hilb e).V) :
    creationOn η D sec hsurj hinner o x y = ρD ((lift) x) y := rfl

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_tmul (b : η.E.hilbert.V) (n : N) (y : (hilb e).V) :
    creationOn η D sec hsurj hinner o (tmul e₀ b n) y =
      ρD (minimalElementary (sec b) n) y := by
  exact (creationOn_apply η D sec hsurj hinner o _ y).trans
    (congrArg (fun z => ρD z y) (standardTensorIso_tmul e₀ sec hsurj hinner b n))

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_inner (x x' : (hilb e₀).V) (y y' : (hilb e).V) :
    (hilb e).inner (J x y) (J x' y') =
      (hilb e).inner y (ρD ((hilb e₀).inner x x') y') :=
  (congrArg₂ (hilb e).inner (creationOn_apply η D sec hsurj hinner o x y)
      (creationOn_apply η D sec hsurj hinner o x' y')).trans
    ((Embedded.exteriorRep_star D o ((lift) x) y
      (ρD ((lift) x') y')).trans
    ((congrArg ((hilb e).inner y)
      (DFunLike.congr_fun (map_mul (ρD) (star ((lift) x)) ((lift) x')) y').symm).trans
    (congrArg (fun z => (hilb e).inner y (ρD z y'))
      (standardTensorIso_inner e₀ sec hsurj hinner x x'))))

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_dense
    (hDense : Dense (Submodule.span ℂ (Set.range fun p : B × D.E.hilbert.V => D.representation p.1 p.2) :
      Set D.E.hilbert.V)) :
    Dense (Submodule.span ℂ (Set.range fun p : (hilb e₀).V × (hilb e).V => J p.1 p.2) :
      Set (hilb e).V) := by
  let R := Submodule.span ℂ (Set.range fun p : (hilb e₀).V × (hilb e).V => J p.1 p.2)
  let L := R.topologicalClosure
  have hL : IsClosed (L : Set (hilb e).V) := Submodule.isClosed_topologicalClosure _
  have hR (b : B) (u : D.E.hilbert.V) (n : N) : tmul e (D.representation b u) n ∈ L := by
    let : PartialOrder N := CStarAlgebra.spectralOrder N
    let : StarOrderedRing N := CStarAlgebra.spectralOrderedRing N
    have hn : n ∈ closure (Set.range fun a : N => n*a) :=
      (selfHilbertModule (𝕜 := ℂ) (B := N)).mem_closure_right_range n
    let F := tmulCLM e (D.representation b u)
    apply closure_minimal _ (hL.preimage F.continuous) hn
    rintro _ ⟨a,rfl⟩
    change tmul e (D.representation b u) (n*a) ∈ L
    obtain ⟨b',hb'⟩ := hsurj b
    have he : J (tmul e₀ b' n) (tmul e u a) = tmul e (D.representation b u) (n*a) :=
      (creationOn_tmul η D sec hsurj hinner o b' n (tmul e u a)).trans
        ((congrArg (fun z => ρD (minimalElementary z n) (tmul e u a)) hb').trans
          (Embedded.exteriorRep_tmul D o b n a u))
    have hm : J (tmul e₀ b' n) (tmul e u a) ∈ L :=
      subset_closure (Submodule.subset_span ⟨(tmul e₀ b' n,tmul e u a),rfl⟩)
    exact Eq.subst (motive := fun z => z ∈ L) he hm
  have hV (u : D.E.hilbert.V) (n : N) : tmul e u n ∈ L := by
    let F : D.E.hilbert.V →L[ℂ] (hilb e).V := (tmulCLM e).flip n
    have hspan : Submodule.span ℂ (Set.range fun p : B × D.E.hilbert.V => D.representation p.1 p.2) ≤
        L.comap F.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨b,v⟩,rfl⟩
      exact hR b v n
    exact closure_minimal hspan (hL.preimage F.continuous) (hDense u)
  have hT : Submodule.span ℂ (Set.range fun p : D.E.hilbert.V × N => (tmul e p.1 p.2 : (hilb e).V)) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,n⟩,rfl⟩
    exact hV u n
  intro x
  exact closure_minimal hT hL (dense_tmul_span e x)

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_standardGrade (hgrade : ∀ x, sec (η.grading x) = κ.grade (sec x)) (x : (hilb e₀).V) :
    (lift) (vectorGradingOn η.moduleGrading gr₀ x) = leftTensorGrade (N := N) (κ := κ) ((lift) x) := by
  let eL := (lift).toLinearIsometry.toContinuousLinearMap
  let grade := leftTensorGrade (N := N) (κ := κ)
  let T : MinimalTensor B N →L[ℂ] MinimalTensor B N :=
    { toFun := grade
      map_add' := grade.toNonUnitalAlgHom.map_add'
      map_smul' := grade.toNonUnitalAlgHom.map_smul'
      cont := nonUnitalStarHom_continuous grade }
  have h : eL.comp (vectorGradingOn η.moduleGrading gr₀).toContinuousLinearMap = T.comp eL := ext_tmul e₀ fun b n => by
    change (lift) (vectorGradingOn η.moduleGrading gr₀ (tmul e₀ b n)) =
      leftTensorGrade (N := N) (κ := κ) ((lift) (tmul e₀ b n))
    rw [vectorGradingOn_tmul η.moduleGrading gr₀,standardTensorIso_tmul,standardTensorIso_tmul,leftTensorGrade_elementary]
    exact congrArg (fun z => minimalElementary z n) (hgrade b)
  exact DFunLike.congr_fun h x

omit [SeparableSpace N] [SeparableSpace B] [ν.StronglyContinuous] in
theorem creationOn_standardAction (hact : ∀ g x, sec (η.E.act g x) = β g (sec x)) (g : G) (x : (hilb e₀).V) :
    (lift) (act ν a₀ g x) = minimalAction β ν g ((lift) x) := by
  let eL := (lift).toLinearIsometry.toContinuousLinearMap
  have h : eL.comp (act ν a₀ g).toLinearIsometry.toContinuousLinearMap =
      ((minimalAction β ν).toContinuousLinearMap g).comp eL := ext_tmul e₀ fun b n => by
    change (lift) (act ν a₀ g (tmul e₀ b n)) = minimalAction β ν g ((lift) (tmul e₀ b n))
    rw [act_tmul,standardTensorIso_tmul,standardTensorIso_tmul,minimalAction_elementary]
    exact congrArg (fun z => minimalElementary z (ν g n)) (hact g b)
  exact DFunLike.congr_fun h x

omit [SeparableSpace N] [SeparableSpace B] [ν.StronglyContinuous] in
theorem creationOn_action (hact : ∀ g x, sec (η.E.act g x) = β g (sec x)) (g : G)
    (x : (hilb e₀).V) (y : (hilb e).V) :
    act ν a₁ g (J x y) = J (act ν a₀ g x) (act ν a₁ g y) :=
  have hy : (equivariantModule ν a₁).act g⁻¹ (act ν a₁ g y) = y :=
    ((equivariantModule ν a₁).act_mul g⁻¹ g y).symm.trans
      ((congrArg (fun k => (equivariantModule ν a₁).act k y) (inv_mul_cancel g)).trans
        ((equivariantModule ν a₁).act_one y))
  have h := DFunLike.congr_fun (Embedded.exteriorRep_equivariant D o ν a₁ g ((lift) x)) (act ν a₁ g y)
  ((congrArg (fun z => act ν a₁ g (ρD ((lift) x) z)) hy).symm.trans h).trans
    (congrArg (fun z => ρD z (act ν a₁ g y))
      (creationOn_standardAction ν η sec hsurj hinner a₀ hact g x).symm)

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_grade (hgrade : ∀ x, sec (η.grading x) = κ.grade (sec x))
    (x : (hilb e₀).V) (y : (hilb e).V) :
    vectorGradingOn D.moduleGrading gr₁ (J x y) =
      J (vectorGradingOn η.moduleGrading gr₀ x) (vectorGradingOn D.moduleGrading gr₁ y) :=
  (Embedded.exteriorRep_grade D o gr₁ ((lift) x) y).trans
    (congrArg (fun z => ρD z (vectorGradingOn D.moduleGrading gr₁ y))
      (creationOn_standardGrade η sec hsurj hinner gr₀ hgrade x).symm)

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_rep_elementary (hrep : ∀ (a : ℂ) x, sec (η.representation a x) = a • sec x)
    (T : (hilb e).V →L[ℂ] (hilb e).V) (a : ℂ) (n : N)
    (hT : ∀ (u : D.E.hilbert.V) (k : N), T (tmul e u k) = tmul e (a • u) (n*k))
    (x : (hilb e₀).V) (y : (hilb e).V) :
    T (J x y) = J (ρη (minimalElementary a n) x) y := by
  let CL := (ContinuousLinearMap.compL ℂ (hilb e).V (hilb e).V (hilb e).V) T
  have h : CL.comp J = (J).comp (ρη (minimalElementary a n)) := by
    apply ext_tmul e₀
    intro b m
    apply ext_tmul e
    intro u k
    have hd : ρD (minimalElementary (sec b) m) (tmul e u k) =
        tmul e (D.representation (sec b) u) (m*k) := Embedded.exteriorRep_tmul D o (sec b) m k u
    have hη : ρη (minimalElementary a n) (tmul e₀ b m) =
        tmul e₀ (η.representation a b) (n*m) := Embedded.exteriorRep_tmul η o₀ a n m b
    have he : ρD (minimalElementary (a • sec b) (n*m)) (tmul e u k) =
        tmul e (D.representation (a • sec b) u) ((n*m)*k) := Embedded.exteriorRep_tmul D o (a • sec b) (n*m) k u
    have hf : tmul e (D.representation (a • sec b) u) ((n*m)*k) =
        tmul e (a • D.representation (sec b) u) (n*(m*k)) := by
      rw [mul_assoc,map_smul]
      rfl
    exact ((congrArg T ((creationOn_tmul η D sec hsurj hinner o b m (tmul e u k)).trans hd)).trans (hT _ _)).trans
      (((congrArg (fun z => J z (tmul e u k)) hη).trans
        ((creationOn_tmul η D sec hsurj hinner o _ _ (tmul e u k)).trans
          ((congrArg (fun z => ρD (minimalElementary z (n*m)) (tmul e u k)) (hrep a b)).trans
            (he.trans hf)))).symm)
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_rep (hrep : ∀ (a : ℂ) x, sec (η.representation a x) = a • sec x)
    (T : MinimalTensor ℂ N →L[ℂ] ((hilb e).V →L[ℂ] (hilb e).V))
    (hT : ∀ (a : ℂ) (n : N) (u : D.E.hilbert.V) (k : N),
      T (minimalElementary a n) (tmul e u k) = tmul e (a • u) (n*k))
    (a : MinimalTensor ℂ N) (x : (hilb e₀).V) (y : (hilb e).V) :
    T a (J x y) = J (ρη a x) y := by
  let F := (ContinuousLinearMap.apply ℂ (hilb e).V (J x y)).comp T
  let H := ((ContinuousLinearMap.apply ℂ (hilb e).V y).comp J).comp
    ((ContinuousLinearMap.apply ℂ (hilb e₀).V x).comp (Embedded.exteriorRepCLM η o₀ (N := N)))
  have h : F = H := ext_denseSpan (fun p : ℂ × N => minimalElementary p.1 p.2)
    dense_minimalElementary fun ⟨b,n⟩ =>
      creationOn_rep_elementary η D sec hsurj hinner o₀ o hrep (T (minimalElementary b n)) b n (hT b n) x y
  exact DFunLike.congr_fun h a

theorem mixedCompactOperators_self {A : Type*} [NonUnitalCStarAlgebra A] (M : HilbertModule ℂ A) :
    M.mixedCompactOperators M = M.compactOperators := by
  have h (p : M.V × M.V) : M.mixedRankOne M p.1 p.2 = M.rankOne p.1 p.2 :=
    ContinuousLinearMap.ext fun _ => rfl
  simp only [HilbertModule.mixedCompactOperators,HilbertModule.compactOperators,h]

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_connection (hgrade : ∀ x, sec (η.grading x) = κ.grade (sec x))
    (F₀ : D.E.hilbert.adjointable)
    (hconn : ∀ b : B, (Embedded.repAdjHom D b * D.operator - F₀ * Embedded.repAdjHom D (κ.grade b)).val ∈
      D.E.hilbert.compactOperators)
    (x : (hilb e₀).V) :
    (J x).comp (amp o D.operator).val - (amp o F₀).val.comp (J (vectorGradingOn η.moduleGrading gr₀ x)) ∈
      (hilb e).mixedCompactOperators (hilb e) := by
  let L := (hilb e).compactOperators
  let gr : (hilb e₀).V →L[ℂ] (hilb e₀).V := (vectorGradingOn η.moduleGrading gr₀).toContinuousLinearMap
  let F : (hilb e₀).V →L[ℂ] ((hilb e).V →L[ℂ] (hilb e).V) :=
    ((ContinuousLinearMap.compL ℂ (hilb e).V (hilb e).V (hilb e).V).flip (amp o D.operator).val).comp J -
      (ContinuousLinearMap.compL ℂ (hilb e).V (hilb e).V (hilb e).V (amp o F₀).val).comp ((J).comp gr)
  have hmem (b : η.E.hilbert.V) (n : N) : F (tmul e₀ b n) ∈ L := by
    let Δ := Embedded.repAdjHom D (sec b) * D.operator - F₀ * Embedded.repAdjHom D (κ.grade (sec b))
    have hΔ : Δ.val ∈ D.E.hilbert.compactOperators := hconn (sec b)
    have hF : F (tmul e₀ b n) = (amp o Δ).val*(lmul e n).val := by
      apply ext_tmul e
      intro u k
      have h₁ : J (tmul e₀ b n) ((amp o D.operator).val (tmul e u k)) =
          tmul e (D.representation (sec b) (D.operator.val u)) (n*k) :=
        (congrArg (J (tmul e₀ b n)) (amp_tmul o D.operator u k)).trans
          ((creationOn_tmul η D sec hsurj hinner o b n (tmul e (D.operator.val u) k)).trans
            (Embedded.exteriorRep_tmul D o (sec b) n k (D.operator.val u)))
      have hg : gr (tmul e₀ b n) = tmul e₀ (η.moduleGrading.grading b) n :=
        vectorGradingOn_tmul η.moduleGrading gr₀ b n
      have h₂ : J (gr (tmul e₀ b n)) (tmul e u k) = tmul e (D.representation (κ.grade (sec b)) u) (n*k) :=
        (congrArg (fun z => J z (tmul e u k)) hg).trans
          ((creationOn_tmul η D sec hsurj hinner o _ n (tmul e u k)).trans
            ((congrArg (fun z => ρD (minimalElementary z n) (tmul e u k)) (hgrade b)).trans
              (Embedded.exteriorRep_tmul D o (κ.grade (sec b)) n k u)))
      have h₃ : (amp o Δ).val ((lmul e n).val (tmul e u k)) = tmul e (Δ.val u) (n*k) :=
        (congrArg (amp o Δ).val (lmul_tmul e n u k)).trans (amp_tmul o Δ u (n*k))
      have h₄ : tmul e (D.representation (sec b) (D.operator.val u)) (n*k) -
          tmul e (F₀.val (D.representation (κ.grade (sec b)) u)) (n*k) = tmul e (Δ.val u) (n*k) :=
        DFunLike.congr_fun (map_sub (tmulCLM e) _ _) (n*k) |>.symm
      exact (congrArg₂ (· - ·) h₁ ((congrArg (amp o F₀).val h₂).trans (amp_tmul o F₀ _ (n*k)))).trans
        (h₄.trans h₃.symm)
    rw [hF]
    exact amp_mul_lmul_mem_compact o hΔ n
  have hspan : Submodule.span ℂ (Set.range fun p : η.E.hilbert.V × N => tmul e₀ p.1 p.2) ≤
      L.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,n⟩,rfl⟩
    exact hmem b n
  change F x ∈ (hilb e).mixedCompactOperators (hilb e)
  rw [mixedCompactOperators_self]
  exact closure_minimal hspan ((hilb e).isClosed_compactOperators.preimage F.continuous)
    (dense_tmul_span e₀ x)

omit [SeparableSpace N] [SeparableSpace B] [β.PreservesStar] in
theorem creationOn_radial (R : D.E.hilbert.adjointable)
    (hrad : ∀ (b : η.E.hilbert.V) (u : D.E.hilbert.V),
      R.val (D.representation (sec b) u) = D.representation (sec (η.operator.val b)) u)
    (x : (hilb e₀).V) (y : (hilb e).V) :
    (amp o R).val (J x y) = J ((amp o₀ η.operator).val x) y := by
  let T := (ContinuousLinearMap.compL ℂ (hilb e).V (hilb e).V (hilb e).V) (amp o R).val
  have h : T.comp J = (J).comp (amp o₀ η.operator).val := by
    apply ext_tmul e₀
    intro b n
    apply ext_tmul e
    intro u k
    have he (b' : B) : ρD (minimalElementary b' n) (tmul e u k) =
        tmul e (D.representation b' u) (n*k) := Embedded.exteriorRep_tmul D o b' n k u
    have h₁ : (amp o R).val (J (tmul e₀ b n) (tmul e u k)) =
        tmul e (R.val (D.representation (sec b) u)) (n*k) :=
      (congrArg (amp o R).val ((creationOn_tmul η D sec hsurj hinner o b n (tmul e u k)).trans (he _))).trans
        (amp_tmul o R _ (n*k))
    have h₂ : J ((amp o₀ η.operator).val (tmul e₀ b n)) (tmul e u k) =
        tmul e (D.representation (sec (η.operator.val b)) u) (n*k) :=
      (congrArg (fun z => J z (tmul e u k)) (amp_tmul o₀ η.operator b n)).trans
        ((creationOn_tmul η D sec hsurj hinner o _ n (tmul e u k)).trans (he _))
    exact h₁.trans ((congrArg (fun v => tmul e v (n*k)) (hrad b u)).trans h₂.symm)
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y
end Bost.KK.External.GradedExterior
