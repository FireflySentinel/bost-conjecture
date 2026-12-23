module

public import Bost.KK.Graded.ProductWeightsBase

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Graded Bost.KK.Uniqueness Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C]
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  [β.PreservesStar] [γ.PreservesStar]
  (d : GradedKasparovCycle (CoefficientGrading.trivial α) κB)
  (c : GradedKasparovCycle κB κC)

local notation "M" => d.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "E" => c.correspondence.tensorEquivariant d.E
local notation "D" => HilbertModule.adjointable (M)
local notation "L" => HilbertModule.adjointable (H)
local notation "amp" => c.correspondence.tensorAmpHom (M)
local notation "J" => HilbertModule.compactClosedStarIdeal (H)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "gradingConjugation" => GradedModuleData.gradeConjHom (d.tensorModuleGrading c)
local notation "σ" => d.moduleGrading.gradeConjHom
local notation "P" => amp d.operator
local notation "π" => fun a : A => amp (d.correspondence.repAdj a)

attribute [local instance] productSourceReal productTargetReal productSourceTower productTargetTower
  productQuotientReal productQuotientTower productTargetOrder productTargetStarOrder

local notation "φ" => productAmpReal d c
local notation "Γ" => productSourceGradeReal d

variable [SeparableSpace A] [SeparableSpace d.E.hilbert.V] [SeparableSpace (c.correspondence.tensorHilbert d.E.hilbert).V]
  (μ : Measure G) [IsHaarMeasure μ]

omit [T2Space G] [β.PreservesStar] [γ.PreservesStar] in
include μ in
theorem exists_gradedFamilyProductWeights {I : Type*} [Finite I] [Nonempty I] (Q : I → L)
    (hd : star d.operator=d.operator) (hc : star c.operator=c.operator)
    (hP : Continuous fun g : G => d.E.translate g d.operator)
    (hQ : ∀ i, star (Q i)=Q i) (hQC : ∀ i, Continuous fun g : G => (E).translate g (Q i))
    (hConn : ∀ i, c.GeneralTensorConnection d (Q i)) :
    ∃ m n : L, 0≤ m ∧ 0≤ n ∧ m+n=1 ∧
      Continuous (fun g : G => (E).translate g m) ∧ Continuous (fun g : G => (E).translate g n) ∧
      (∀ g, (E).translate g m-m ∈ (H).compactIdeal ∧ (E).translate g n-n ∈ (H).compactIdeal) ∧
      (∀ S : D, S.val ∈ (M).compactOperators → m*amp S ∈ (H).compactIdeal) ∧
      (∀ i z, z ∈ productDefects (E) (φ) (Q i) d.operator d.correspondence.repAdj → n*z ∈ (H).compactIdeal) ∧
      (∀ i j, n*(Q i-Q j) ∈ (H).compactIdeal) ∧
      (n*P-P*n ∈ (H).compactIdeal) ∧ (∀ i, n*Q i-Q i*n ∈ (H).compactIdeal) ∧
      (∀ a, n*(π) a-(π) a*n ∈ (H).compactIdeal) := by
  let : d.E.StronglyContinuous := d.continuous_module
  let : c.E.StronglyContinuous := c.continuous_module
  let F := {S : D | S.val ∈ (M).compactOperators}
  let V := ({d.operator} : Set D) ∪ Set.range d.correspondence.repAdj
  let S := (⋃ i,productDefects (E) (φ) (Q i) d.operator d.correspondence.repAdj) ∪
    Set.range (fun z : I × I => Q z.1-Q z.2)
  have hF : IsSeparable F := (M).compacts_isSeparable
  have hV : IsSeparable V := (Set.finite_singleton d.operator).isSeparable.union
    (isSeparable_range (productRep_continuous d))
  have hS : IsSeparable S := by
    unfold S
    apply IsSeparable.union
    · apply isSeparable_iUnion.mpr
      intro i
      unfold productDefects
      exact ((Set.finite_singleton _).insert _).isSeparable.union
        (isSeparable_range ((hQC i).sub continuous_const)) |>.union
          (isSeparable_range ((continuous_const.mul ((productAmp_continuous d c).comp (productRep_continuous d))).sub
            (((productAmp_continuous d c).comp (productRep_continuous d)).mul continuous_const)))
    · exact (Set.finite_range _).isSeparable
  have hFn : F.Nonempty := ⟨0,(M).compactOperators.zero_mem⟩
  let i₀ : I := Classical.choice inferInstance
  have hSn : S.Nonempty := ⟨Q i₀-Q i₀,Or.inr (Set.mem_range_self (i₀,i₀))⟩
  have hFC (U : D) (hU : U ∈ F) : (φ) U ∈ (E).normContinuousEndomorphisms :=
    productAmp_orbit d c U (d.E.mem_normContinuousEndomorphisms_of_compact hU)
  have hVC (U : D) (hU : U ∈ V) : (φ) U ∈ (E).normContinuousEndomorphisms := by
    rcases hU with h|h
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact productAmp_orbit d c _ hP
    · obtain ⟨a,rfl⟩ := h
      exact productRep_orbit d c a
  have hI (U : D) (hU : U ∈ F) :
      familyConnectionMap (E) (φ) U ∈
        (familyCalkinIdeal (E) (φ) (Γ) Q).submodule := by
    change (q) ((φ) U) ∈ (familyCalkinIdeal (E) (φ) (Γ) Q).submodule
    apply mem_familyCalkinIdeal_of_generalDefects (E) (φ) (Γ) Q U
    · intro g i R
      exact c.tensorConnection_square_compact d hc _
        (c.tensorConnection_translated d hc (Q i) (hConn i) g) _ ((M).adjointable_mul_mem_compact R hU)
    · intro g h i j R
      exact c.tensorConnection_difference_compact d _ _
        (c.tensorConnection_translated d hc (Q i) (hConn i) g)
        (c.tensorConnection_translated d hc (Q j) (hConn j) h) _ ((M).adjointable_mul_mem_compact R hU)
    · intro g i o T R hT
      have he := c.tensorConnection_translated d hc (Q i) (hConn i) g
      cases o
      · have hg : d.moduleGrading.gradeConj T=T := hT
        have h := c.tensorConnection_commutator_compact d _ he T 1
          (d.moduleGrading.grade_action_of_eigen T 1 (by rw [one_smul]; exact hg)) (R*U)
          ((M).adjointable_mul_mem_compact R hU)
        rw [one_smul] at h
        exact h
      · have hg : d.moduleGrading.gradeConj T= -T := hT
        have h := c.tensorConnection_commutator_compact d _ he T (-1)
          (d.moduleGrading.grade_action_of_eigen T (-1) (by rw [neg_smul,one_smul]; exact hg)) (R*U)
          ((M).adjointable_mul_mem_compact R hU)
        rw [neg_smul,one_smul] at h
        exact h
  have hSI (z : L) (hz : z ∈ S) (x : (J).Quotient)
      (hx : x ∈ (familyCalkinIdeal (E) (φ) (Γ) Q).submodule) : (q) (star z)*x=0 := by
    rcases hz with hz|hz
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      exact productDefect_annihilator_family (E) (φ) (Γ) d.operator d.correspondence.repAdj Q i (hQ i) hd
        (d.gradeConj_operator) (fun a => d.gradeConj_repAdj a)
        (fun a => ⟨star a,d.correspondence.repAdj_star a⟩) z hi x hx
    · obtain ⟨⟨i,j⟩,rfl⟩ := hz
      have h := connectionAnn_defects (familyConnectionMap (E) (φ)) (Γ) (familyConnection (E) Q) x hx
      rw [star_sub,hQ i,hQ j,map_sub]
      have hAt (k : I) : familyConnection (E) Q (1,k)=(q) (Q k) :=
        congrArg (q) ((E).adjointableTranslate_one (Q k))
      simpa only [hAt] using h.2.1 (1,i) (1,j)
  have hSC (z : L) (hz : z ∈ S) : z ∈ (E).normContinuousEndomorphisms := by
    let N := (E).normContinuousEndomorphisms
    have hPc : (P) ∈ N := productAmp_orbit d c _ hP
    have hQc (i : I) : Q i ∈ N := hQC i
    rcases hz with hz|hz
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      rcases hi with (hi|hi)|hi
      · rcases Set.mem_insert_iff.mp hi with rfl|hi
        · exact N.sub_mem (N.mul_mem (hQc i) (hQc i)) N.one_mem
        · obtain rfl := Set.mem_singleton_iff.mp hi
          exact N.add_mem (N.mul_mem hPc (hQc i)) (N.mul_mem (hQc i) hPc)
      · obtain ⟨g,rfl⟩ := hi
        apply N.sub_mem _ (hQc i)
        show Continuous fun h : G => (E).translate h ((E).translate g (Q i))
        have h₁ : Continuous fun h : G => (E).translate (h*g) (Q i) :=
          (hQC i).comp (continuous_id.mul continuous_const)
        exact h₁.congr fun h => (E).adjointableTranslate_assoc h g (Q i)
      · obtain ⟨a,rfl⟩ := hi
        exact N.sub_mem (N.mul_mem (hQc i) (productRep_orbit d c a))
          (N.mul_mem (productRep_orbit d c a) (hQc i))
    · obtain ⟨⟨i,j⟩,rfl⟩ := hz
      exact N.sub_mem (hQc i) (hQc j)
  obtain ⟨m,n,hm,hn,hOne,hmC,hnC,hEq,hA,hB,hV',hQ'⟩ :=
    exists_haarFamilyWeights (E) μ (φ) (Γ) Q (productFamilyAction d c)
      d.moduleGrading.gradeConj_square hQ hQC (productAmp_continuous d c)
      F V S hF hV hS hFn hSn hFC hVC
      (fun U hU => ⟨hI U hU,hI (star U) (star_val_mem_compact (M) hU)⟩) hSI hSC
  exact ⟨m,n,hm,hn,hOne,hmC,hnC,hEq,hA,
    fun i z hz => hB z (Or.inl (Set.mem_iUnion.mpr ⟨i,hz⟩)),
    fun i j => hB _ (Or.inr (Set.mem_range_self (i,j))),
    hV' d.operator (Or.inl rfl),hQ',fun a => hV' _ (Or.inr (Set.mem_range_self a))⟩

omit [T2Space G] [β.PreservesStar] [γ.PreservesStar] in
include μ in
theorem exists_gradedProductWeights (Q : L)
    (hd : star d.operator=d.operator) (hc : star c.operator=c.operator)
    (hP : Continuous fun g : G => d.E.translate g d.operator)
    (hQ : star Q=Q) (hQC : Continuous fun g : G => (E).translate g Q)
    (hConn : c.GeneralTensorConnection d Q) :
    ∃ m n : L, 0≤ m ∧ 0≤ n ∧ m+n=1 ∧
      Continuous (fun g : G => (E).translate g m) ∧ Continuous (fun g : G => (E).translate g n) ∧
      (∀ g, (E).translate g m-m ∈ (H).compactIdeal ∧ (E).translate g n-n ∈ (H).compactIdeal) ∧
      (∀ S : D, S.val ∈ (M).compactOperators → m*amp S ∈ (H).compactIdeal) ∧
      (∀ z ∈ productDefects (E) (φ) Q d.operator d.correspondence.repAdj, n*z ∈ (H).compactIdeal) ∧
      (n*P-P*n ∈ (H).compactIdeal) ∧ (n*Q-Q*n ∈ (H).compactIdeal) ∧
      (∀ a, n*(π) a-(π) a*n ∈ (H).compactIdeal) := by
  obtain ⟨m,n,hm,hn,hOne,hmC,hnC,hEq,hA,hB,_,hCP,hCQ,hCπ⟩ :=
    exists_gradedFamilyProductWeights d c μ (fun _ : Unit => Q) hd hc hP
      (fun _ => hQ) (fun _ => hQC) (fun _ => hConn)
  exact ⟨m,n,hm,hn,hOne,hmC,hnC,hEq,hA,hB (),hCP,hCQ (),hCπ⟩

end Bost.Analytic.GradedKasparovCycle
