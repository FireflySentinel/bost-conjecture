module

public import Bost.KK.Group.DirectSum
public import Bost.KK.Group.CycleEquiv

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.KK.Group

open Bost.Analytic Bost.Statement


universe w

instance factIsCStarContinuousMap {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B]
    [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
    [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {J : Type*} [TopologicalSpace J]
    [CompactSpace J] : Fact (IsCStar 𝕜 C(J, B)) :=
  ⟨RealCStar.isCStar_continuousMap J (Fact.out : IsCStar 𝕜 B)⟩

section Generation

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {M N : HilbertModule 𝕜 B}

theorem sum_countablyGenerated (hM : M.CountablyGenerated) (hN : N.CountablyGenerated) :
    (sumModule M N).CountablyGenerated := by
  obtain ⟨x, hx⟩ := hM
  obtain ⟨y, hy⟩ := hN
  let gen : ℕ ⊕ ℕ → (sumModule M N).V :=
    Sum.elim (fun n => sumMk M N (x n) 0) (fun n => sumMk M N 0 (y n))
  refine ⟨fun k => gen (Equiv.natSumNatEquivNat.symm k), ?_⟩
  let S := Submodule.span 𝕜 {z : (sumModule M N).V | ∃ (k : ℕ) (b : B),
    (sumModule M N).right b (gen (Equiv.natSumNatEquivNat.symm k)) = z}
  change Dense (S : Set (sumModule M N).V)
  let L₁ : M.V →ₗ[𝕜] (sumModule M N).V :=
    (prodToSum M N).toLinearMap.comp (LinearMap.inl 𝕜 M.V N.V)
  let L₂ : N.V →ₗ[𝕜] (sumModule M N).V :=
    (prodToSum M N).toLinearMap.comp (LinearMap.inr 𝕜 M.V N.V)
  have h₁ : Submodule.span 𝕜 {z | ∃ (n : ℕ) (b : B), M.right b (x n) = z} ≤ S.comap L₁ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, b, rfl⟩
    apply Submodule.subset_span
    refine ⟨Equiv.natSumNatEquivNat (Sum.inl n), b, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact SumSpace.ext rfl (map_zero (N.right b))
  have h₂ : Submodule.span 𝕜 {z | ∃ (n : ℕ) (b : B), N.right b (y n) = z} ≤ S.comap L₂ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, b, rfl⟩
    apply Submodule.subset_span
    refine ⟨Equiv.natSumNatEquivNat (Sum.inr n), b, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact SumSpace.ext (map_zero (M.right b)) rfl
  have hsub : (sumCoordL M N).symm ''
      ((Submodule.span 𝕜 {z | ∃ (n : ℕ) (b : B), M.right b (x n) = z} : Set M.V) ×ˢ
        (Submodule.span 𝕜 {z | ∃ (n : ℕ) (b : B), N.right b (y n) = z} : Set N.V)) ⊆
        (S : Set (sumModule M N).V) := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have e : (sumCoordL M N).symm (u, v) = L₁ u + L₂ v :=
      SumSpace.ext (add_zero u).symm (zero_add v).symm
    rw [e]
    exact S.add_mem (h₁ hu) (h₂ hv)
  exact ((sumCoordL M N).symm.surjective.denseRange.dense_image
    (sumCoordL M N).symm.continuous (hx.prod hy)).mono hsub

theorem mem_compact_of_eq_diagOp {X : SumSpace M N →L[𝕜] SumSpace M N} {S : M.V →L[𝕜] M.V}
    {T : N.V →L[𝕜] N.V} (hS : S ∈ M.compactOperators) (hT : T ∈ N.compactOperators)
    (h : ∀ z, X z = sumMk M N (S z.1) (T z.2)) : X ∈ (sumModule M N).compactOperators := by
  have e : X = diagOp M N S T := ContinuousLinearMap.ext h
  exact e ▸ diagOp_mem_compact M N hS hT

private theorem diagAdj_star_val (S : M.adjointable) (T : N.adjointable) :
    (star (diagAdj M N (S, T))).val = diagOp M N (star S).val (star T).val :=
  ((sumModule M N).isAdjoint_star (diagAdj M N (S, T))).unique
    (diagOp_isAdjoint M N (M.isAdjoint_star S) (N.isAdjoint_star T))

theorem diagAdj_defect_compact (S : M.adjointable) (T : N.adjointable)
    (P : M.V →L[𝕜] M.V) (Q : N.V →L[𝕜] N.V)
    (hS : (S.val - (star S).val) * P ∈ M.compactOperators)
    (hT : (T.val - (star T).val) * Q ∈ N.compactOperators) :
    ((diagAdj M N (S, T)).val - (star (diagAdj M N (S, T))).val) *
      (show (sumModule M N).V →L[𝕜] (sumModule M N).V from diagOp M N P Q) ∈
      (sumModule M N).compactOperators := by
  rw [diagAdj_star_val,diagAdj_val]
  exact mem_compact_of_eq_diagOp hS hT fun _ => SumSpace.ext rfl rfl

end Generation

section Cycle

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

def pairAdj (c d : KasparovCycle α β) (a : A) : c.E.hilbert.adjointable × d.E.hilbert.adjointable :=
  (⟨c.representation a, c.representation (star a), c.representation_star a⟩,
    ⟨d.representation a, d.representation (star a), d.representation_star a⟩)

variable (c d : KasparovCycle α β)

theorem diagOp_translate_defect_compact (E F : EquivariantHilbertModule β) (g : G)
    (S P : E.hilbert.V →L[𝕜] E.hilbert.V) (T Q : F.hilbert.V →L[𝕜] F.hilbert.V)
    (hS : (E.translateMap g S - S) * P ∈ E.hilbert.compactOperators)
    (hT : (F.translateMap g T - T) * Q ∈ F.hilbert.compactOperators) :
    let W := (sumEquivariant E F).hilbert.V
    let U : W →L[𝕜] W := diagOp E.hilbert F.hilbert S T
    let V : W →L[𝕜] W := diagOp E.hilbert F.hilbert P Q
    ((sumEquivariant E F).translateMap g U - U) * V ∈ (sumModule E.hilbert F.hilbert).compactOperators := by
  dsimp only
  rw [sumEquivariant_translateMap_diagOp]
  exact mem_compact_of_eq_diagOp hS hT fun _ => SumSpace.ext rfl rfl

local notation "Σ" => diagAlgHom c.E.hilbert d.E.hilbert
local notation "S" => diagAdj c.E.hilbert d.E.hilbert

def sumCycle : KasparovCycle α β where
  E := sumEquivariant c.E d.E
  countablyGenerated := sum_countablyGenerated c.countablyGenerated d.countablyGenerated
  grading := S (c.grading, d.grading)
  grading_star := by
    apply Subtype.ext
    rw [diagAdj_star_val, diagAdj_val, c.grading_star, d.grading_star]
  grading_square := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    exact SumSpace.ext
      (congrArg (fun T : c.E.hilbert.adjointable => T.val z.1) c.grading_square)
      (congrArg (fun T : d.E.hilbert.adjointable => T.val z.2) d.grading_square)
  grading_equivariant g := by
    apply Subtype.ext
    change (sumEquivariant c.E d.E).translateMap g
      (diagOp c.E.hilbert d.E.hilbert c.grading.val d.grading.val) =
        diagOp c.E.hilbert d.E.hilbert c.grading.val d.grading.val
    rw [sumEquivariant_translateMap_diagOp,
      show c.E.translateMap g c.grading.val = _ from congrArg Subtype.val (c.grading_equivariant g),
      show d.E.translateMap g d.grading.val = _ from congrArg Subtype.val (d.grading_equivariant g)]
  representation := (Σ).toNonUnitalAlgHom.comp (c.representation.prod d.representation)
  representation_star a :=
    diagOp_isAdjoint c.E.hilbert d.E.hilbert (c.representation_star a) (d.representation_star a)
  representation_bound a := by
    have h := norm_diagAdj_le c.E.hilbert d.E.hilbert (pairAdj c d a) (c.representation_bound a)
      (d.representation_bound a)
    exact h
  representation_even a := by
    change (Σ) (c.grading.val, d.grading.val) * (Σ) (c.representation a, d.representation a) =
      (Σ) (c.representation a, d.representation a) * (Σ) (c.grading.val, d.grading.val)
    rw [← map_mul, ← map_mul]
    exact congrArg (Σ) (Prod.ext (c.representation_even a) (d.representation_even a))
  representation_equivariant g a := by
    change (sumEquivariant c.E d.E).translateMap g
      (diagOp c.E.hilbert d.E.hilbert (c.representation a) (d.representation a)) =
        diagOp c.E.hilbert d.E.hilbert (c.representation (α g a)) (d.representation (α g a))
    rw [sumEquivariant_translateMap_diagOp, c.representation_equivariant,
      d.representation_equivariant]
  operator := S (c.operator, d.operator)
  operator_odd := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    exact SumSpace.ext
      (congrArg (fun T : c.E.hilbert.adjointable => T.val z.1) c.operator_odd)
      (congrArg (fun T : d.E.hilbert.adjointable => T.val z.2) d.operator_odd)
  compact_commutator a := by
    change ((Σ) (c.operator.val, d.operator.val) * (Σ) (c.representation a, d.representation a) -
      (Σ) (c.representation a, d.representation a) * (Σ) (c.operator.val, d.operator.val)) ∈
        (sumModule c.E.hilbert d.E.hilbert).compactOperators
    rw [← map_mul, ← map_mul, ← map_sub]
    exact diagOp_mem_compact c.E.hilbert d.E.hilbert (c.compact_commutator a)
      (d.compact_commutator a)
  compact_square a := by
    exact mem_compact_of_eq_diagOp (c.compact_square a) (d.compact_square a)
      fun _ => SumSpace.ext rfl rfl
  compact_adjoint a :=
    diagAdj_defect_compact (M := c.E.hilbert) (N := d.E.hilbert)
      c.operator d.operator (c.representation a) (d.representation a)
      (c.compact_adjoint a) (d.compact_adjoint a)
  compact_equivariance g a :=
    diagOp_translate_defect_compact c.E d.E g c.operator.val (c.representation a)
      d.operator.val (d.representation a) (c.compact_equivariance g a) (d.compact_equivariance g a)

omit [CStarRing A] in
theorem sumCycle_grading_val (x : SumSpace c.E.hilbert d.E.hilbert) :
    (sumCycle c d).grading.val x = sumMk c.E.hilbert d.E.hilbert (c.grading.val x.1)
      (d.grading.val x.2) := rfl

end Cycle

section Continuous

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

def sumCycleC (c d : ContinuousKasparovCycle α β) : ContinuousKasparovCycle α β where
  toKasparovCycle := sumCycle c.toKasparovCycle d.toKasparovCycle
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := ⟨fun z =>
    (prodToSum c.E.hilbert d.E.hilbert).continuous.comp
      ((c.continuous_module.continuous_orbit z.1).prodMk (d.continuous_module.continuous_orbit z.2))⟩
  continuous_equivariance_defect a := by
    have h := (diagOpCLM c.E.hilbert d.E.hilbert).continuous.comp
      ((c.continuous_equivariance_defect a).prodMk (d.continuous_equivariance_defect a))
    exact h.congr fun g => ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl

end Continuous

section Evaluation

open scoped unitInterval

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {t : I}
  {P Q : KasparovCycle α (sectionAction (J := I) β)} {c d : KasparovCycle α β}
  (e : KasparovFiberEvaluation P t c) (f : KasparovFiberEvaluation Q t d)

def sumEvalMap : SumSpace P.E.hilbert Q.E.hilbert →L[𝕜] SumSpace c.E.hilbert d.E.hilbert :=
  (prodToSum c.E.hilbert d.E.hilbert).comp
    ((e.map.prodMap f.map).comp (sumToProd P.E.hilbert Q.E.hilbert))

def sumEvaluation : KasparovFiberEvaluation (sumCycle P Q) t (sumCycle c d) where
  map := sumEvalMap e f
  dense := by
    have h : DenseRange (Prod.map e.map f.map) := e.dense.prodMap f.dense
    have h' := h.comp (sumCoordL P.E.hilbert Q.E.hilbert).surjective.denseRange
      (e.map.prodMap f.map).continuous
    exact (sumCoordL c.E.hilbert d.E.hilbert).symm.surjective.denseRange.comp h'
      (sumCoordL c.E.hilbert d.E.hilbert).symm.continuous
  right x b := SumSpace.ext (e.right x.1 b) (f.right x.2 b)
  inner x y := by
    change c.E.hilbert.inner (e.map x.1) (e.map y.1) + d.E.hilbert.inner (f.map x.2) (f.map y.2) =
      P.E.hilbert.inner x.1 y.1 t + Q.E.hilbert.inner x.2 y.2 t
    rw [e.inner, f.inner]
  action g x := SumSpace.ext (e.action g x.1) (f.action g x.2)
  grading x := SumSpace.ext (e.grading x.1) (f.grading x.2)
  representation a x := SumSpace.ext (e.representation a x.1) (f.representation a x.2)
  operator x := SumSpace.ext (e.operator x.1) (f.operator x.2)

end Evaluation

section Homotopy

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

def sumHomotopy {c c' d d' : ContinuousKasparovCycle α β} (h : ContinuousKasparovHomotopy c c')
    (k : ContinuousKasparovHomotopy d d') :
    ContinuousKasparovHomotopy (sumCycleC c d) (sumCycleC c' d') where
  pathCycle := sumCycleC h.pathCycle k.pathCycle
  start := sumEvaluation h.start k.start
  finish := sumEvaluation h.finish k.finish

end Homotopy

section Equivs

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

def swapEquiv (c d : KasparovCycle α β) : CycleEquiv (sumCycle c d) (sumCycle d c) where
  map := ((sumCoordL c.E.hilbert d.E.hilbert).trans
    (ContinuousLinearEquiv.prodComm 𝕜 c.E.hilbert.V d.E.hilbert.V)).trans
      (sumCoordL d.E.hilbert c.E.hilbert).symm
  right _ _ := SumSpace.ext rfl rfl
  inner x y := add_comm (d.E.hilbert.inner x.2 y.2) (c.E.hilbert.inner x.1 y.1)
  action _ _ := SumSpace.ext rfl rfl
  grading _ := SumSpace.ext rfl rfl
  representation _ _ := SumSpace.ext rfl rfl
  operator _ := SumSpace.ext rfl rfl

def assocEquiv (c d e : KasparovCycle α β) :
    CycleEquiv (sumCycle (sumCycle c d) e) (sumCycle c (sumCycle d e)) where
  map :=
    ((((sumCoordL (sumCycle c d).E.hilbert e.E.hilbert).trans
      ((sumCoordL c.E.hilbert d.E.hilbert).prodCongr
        (ContinuousLinearEquiv.refl 𝕜 e.E.hilbert.V))).trans
      (ContinuousLinearEquiv.prodAssoc 𝕜 c.E.hilbert.V d.E.hilbert.V e.E.hilbert.V)).trans
      ((ContinuousLinearEquiv.refl 𝕜 c.E.hilbert.V).prodCongr
        (sumCoordL d.E.hilbert e.E.hilbert).symm)).trans
      (sumCoordL c.E.hilbert (sumCycle d e).E.hilbert).symm
  right _ _ := SumSpace.ext rfl (SumSpace.ext rfl rfl)
  inner x y := (add_assoc (c.E.hilbert.inner x.1.1 y.1.1) (d.E.hilbert.inner x.1.2 y.1.2)
    (e.E.hilbert.inner x.2 y.2)).symm
  action _ _ := SumSpace.ext rfl (SumSpace.ext rfl rfl)
  grading _ := SumSpace.ext rfl (SumSpace.ext rfl rfl)
  representation _ _ := SumSpace.ext rfl (SumSpace.ext rfl rfl)
  operator _ := SumSpace.ext rfl (SumSpace.ext rfl rfl)

end Equivs

section Zero

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)

local instance zeroSpace : NormedSpace 𝕜 PUnit.{w + 1} where
  norm_smul_le _ _ := by simp

def zeroModule : HilbertModule.{_, _, w} 𝕜 B where
  V := PUnit
  complete := inferInstance
  right := 0
  right_mul _ _ _ := Subsingleton.elim _ _
  right_bound b x := by simp
  inner := 0
  inner_add _ _ _ := by simp
  inner_smul _ _ _ := by simp
  inner_right _ _ _ := by simp
  inner_star _ _ := by simp
  inner_positive _ := ⟨0, by simp⟩
  inner_norm _ := by simp
  inner_bound _ _ := by simp

def zeroEquivariant : EquivariantHilbertModule.{w} β where
  hilbert := zeroModule
  act _ := LinearIsometryEquiv.refl 𝕜 PUnit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_right _ _ _ := @Subsingleton.elim PUnit.{w + 1} inferInstance _ _
  act_inner g _ _ := (map_zero (β g)).symm

def zeroCycle : KasparovCycle.{w} α β where
  E := zeroEquivariant β
  countablyGenerated := by
    refine ⟨fun _ => 0, fun x => ?_⟩
    have hx : x = 0 := @Subsingleton.elim PUnit.{w + 1} inferInstance _ _
    exact hx.symm ▸ subset_closure (Submodule.zero_mem _)
  grading := 1
  grading_star := star_one _
  grading_square := one_mul _
  grading_equivariant _ := Subtype.ext
    (ContinuousLinearMap.ext fun _ => @Subsingleton.elim PUnit.{w + 1} inferInstance _ _)
  representation := 0
  representation_star _ _ _ := rfl
  representation_bound _ := by simp
  representation_even _ := by simp
  representation_equivariant g _ := ((zeroEquivariant β).translateMap g).map_zero
  operator := 0
  operator_odd := by simp
  compact_commutator _ := by simp
  compact_square _ := by simp
  compact_adjoint _ := by simp
  compact_equivariance _ _ := by simp

def zeroCycleC [TopologicalSpace G] [α.StronglyContinuous] [β.StronglyContinuous] :
    ContinuousKasparovCycle α β where
  toKasparovCycle := (zeroCycle α β : KasparovCycle.{w} α β)
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := ⟨fun _ => continuous_const⟩
  continuous_equivariance_defect _ := by
    let E₀ := zeroEquivariant.{w} β
    change Continuous fun g : G => (E₀.translateMap g 0 - 0) * 0
    simp only [map_zero, sub_zero, mul_zero]
    exact continuous_const

variable {α β} [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

def zeroEquiv (c : KasparovCycle.{w} α β) : CycleEquiv (sumCycle c (zeroCycle α β)) c where
  map :=
    let projection : (c.E.hilbert.V × PUnit.{w + 1}) ≃L[𝕜] c.E.hilbert.V :=
      { toFun := Prod.fst
        invFun := fun x => (x, PUnit.unit)
        left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := continuous_fst
        continuous_invFun := continuous_id.prodMk continuous_const }
    (sumCoordL c.E.hilbert (zeroCycle.{w} α β).E.hilbert).trans projection
  right _ _ := rfl
  inner _ _ := (add_zero _).symm
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

end Zero

end Bost.KK.Group
