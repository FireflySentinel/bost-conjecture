module

public import Bost.Amenable.Asymptotic.FamilyHomotopy
public import Bost.Amenable.Asymptotic.CompositeData
public import Bost.Amenable.Asymptotic.CompositeAgree
public import Bost.Amenable.Asymptotic.EndpointContinuity
public import Bost.Amenable.Asymptotic.Composition
public import Bost.Amenable.Asymptotic.CompHom
public import Bost.Amenable.Asymptotic.Extension
public import Bost.Amenable.Asymptotic.Reparametrization

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Real
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal OAI.Pureness

universe u v

local notation "T" => Set.Ici (1 : ℝ)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {J M A : Type*} [NonUnitalCStarAlgebra J] [SeparableSpace J] [CStarAlgebra M]
  [NonUnitalCStarAlgebra A] [SeparableSpace A]

def pathPointEvaluation (J : Type*) [NonUnitalCStarAlgebra J] (ρ : I) : C(I, J) →⋆ₙₐ[ℂ] J where
  toFun x := x ρ
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem exists_composite_families (αJ : IsometricAction ℂ G J) [αJ.StronglyContinuous]
    [αJ.PreservesStar] (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)
    (hι : Function.Injective ι) (hideal : ∀ (x : M) (k : J), ∃ k' : J, ι k' = x * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) (αA : IsometricAction ℂ G A) [αA.StronglyContinuous]
    [αA.PreservesStar] (rep : A →⋆ₙₐ[ℂ] M) (hrepg : ∀ g a, αM g (rep a) = rep (αA g a)) {m n P Q : M}
    (hQ : Q ∈ contElems αM) (hP : P ∈ contElems αM) (u : QuasicentralUnit αA rep {P})
    (hPr : ∀ a, rep a * P ∈ range rep) (hP2 : P * P - P ∈ range rep) (hPs : star P - P ∈ range rep)
    (hPg : ∀ g, αM g P - P ∈ range rep) (hQc : ∀ a, rep a * Q - Q * rep a ∈ range ι)
    (hQ2 : ∀ a, rep a * (Q * Q - Q) ∈ range ι) (hQs : ∀ a, rep a * (star Q - Q) ∈ range ι)
    (hQg : ∀ g a, rep a * (αM g Q - Q) ∈ range ι)
    (hsc : ∀ a, Continuous fun g : G => αM g (rep a * Q))
    (hsm : ∀ a b, rep (a * b) * Q - rep a * Q * (rep b * Q) ∈ range ι)
    (hsa : ∀ a b, rep (a + b) * Q - (rep a * Q + rep b * Q) ∈ range ι)
    (hss : ∀ (c : ℂ) a, rep (c • a) * Q - c • (rep a * Q) ∈ range ι)
    (hst : ∀ a, rep (star a) * Q - star (rep a * Q) ∈ range ι)
    (hsg : ∀ g a, αM g (rep a * Q) - rep (αA g a) * Q ∈ range ι)
    (φ₀ : AsymptoticMorphism (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) αA)
    (hφ₀ : ∀ x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier, Tendsto (fun t =>
      rep (φ₀.map t x) - cfc (extendZero cubeCoordinate (unitSymbol x)) (rep (u.unit t)) * P)
      atTop (𝓝 0))
    (sφ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) (suspensionAction αA 1))
    (hsφ : ∀ (f : Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)),
      ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, ‖sφ.map t f x - φ₀.map t (f x)‖ < ε)
    (hMN : ProductData αM (fun x => x ∈ range ι) m n P Q)
    (S₁ : Set M) (hS₁ : IsSeparable S₁) (hS₁c : ∀ x ∈ S₁, x ∈ contElems αM) :
    ∃ (v : QuasicentralUnit αJ ι (S₁ ∪ range (endpointSymbol (G := G) m P Q :
          Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → M)))
      (ψ : AsymptoticMorphism (suspensionAction αA 1) αJ)
      (d : ℕ → Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)) (r₀ : T → ℝ),
      (∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
        ι (ψ.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (ι (v.unit t)) * (rep a * Q)) atTop (𝓝 0)) ∧
      DenseRange d ∧ HasContinuousBound r₀ ∧
      ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) → Tendsto r atTop atTop ∧
        ∃ (χ : AsymptoticMorphism (suspensionAction (suspensionAction
            (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) αJ)
          (Φ₁ : AsymptoticMorphism (suspensionAction (suspensionAction
            (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1)
            αJ),
          (∀ x : StarExpr, Tendsto (fun t =>
            χ.map t (x.eval d) - ψ.map (r t) (sφ.map t (x.eval d))) atTop (𝓝 0)) ∧
          Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ Φ₁ ∧
          ∃ w : QuasicentralUnit αJ ι (S₁ ∪ range (endpointSymbol (G := G) m P Q :
              Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → M)),
          ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
            Tendsto (fun t => ι (Φ₁.map t (scalarCoefficientSection f x)) -
              cfc (extendZero cubeCoordinate f) (ι (w.unit t)) * endpointSymbol m P Q x)
              atTop (𝓝 0) := by
  let U₁ : Obj.{u} ℂ G := Obj.unit
  have : U₁.alg.action.StronglyContinuous := U₁.continuous
  have : U₁.alg.action.PreservesStar := U₁.admissible.1
  have : SeparableSpace U₁.alg.carrier := U₁.admissible.2.2
  let : PartialOrder M := CStarAlgebra.spectralOrder _
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing _
  obtain ⟨K, hK⟩ := exists_rangeIdeal ι hι hideal
  obtain ⟨W, hW, FD⟩ := exists_familyData (ι := ι) rep hrepg K hK hMN u hPr hP2 hPs hPg
    (fun a => (hK _).mpr (hQc a)) (fun a => (hK _).mpr (hQ2 a)) (fun a => (hK _).mpr (hQs a))
    (fun g a => (hK _).mpr (hQg g a))
  have hm0 : 0 ≤ m := by
    obtain ⟨b, hb⟩ := hMN.positive_left
    rw [hb]
    exact star_mul_self_nonneg _
  have msa : IsSelfAdjoint m := .of_nonneg hm0
  have hW' : IsSelfAdjoint (1 - m) := (IsSelfAdjoint.one _).sub msa
  have hWc : 1 - m ∈ contElems αM := sub_mem (one_mem _) hMN.continuous_left
  have hPQ : P * Q ∈ contElems αM := mul_mem hP hQ
  let sz : Susp 1 U₁.alg.carrier → M := endpointSymbol m P Q
  have hszc : Continuous sz := continuous_endpointSymbol m P Q hW'
  have hrepc : Continuous rep := AddMonoidHomClass.continuous_of_bound rep 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le rep x).trans_eq (one_mul _).symm
  let S₀ : Set M := (S₁ ∪ range fun a => rep a * Q) ∪ range sz
  have hS₀ : IsSeparable S₀ :=
    (hS₁.union (isSeparable_range (hrepc.mul continuous_const))).union (isSeparable_range hszc)
  have hS₀c : ∀ x ∈ S₀, x ∈ contElems αM := by
    rintro x ((hx | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact hS₁c x hx
    · exact hsc a
    · exact endpointSymbol_mem_contElems m P Q αM hW' hWc hPQ a
  obtain ⟨v, r₁, hb₁, hfam⟩ := exists_familyHomotopy αJ αM ι hι hideal hιg
    (suspensionAction U₁.alg.action 1) unitSymbol
    (fun g a => ZeroAtInftyContinuousMap.ext fun _ => rfl) W FD hP hQ S₀ hS₀ hS₀c
  obtain ⟨ψ, hψ⟩ := exists_centralAsymptoticMorphism αJ αM ι hι hideal hιg (fun a => rep a * Q) hsc
    hsm hsa hss hst αA hsg (v.restrict (subset_union_right.trans subset_union_left))
  obtain ⟨d, r₂, hd, hb₂, hagree⟩ := exists_composite_agreement (R := Susp 1 U₁.alg.carrier)
    (αR := suspensionAction U₁.alg.action 1) hι rep P Q v u.unit unitSymbol ψ hψ φ₀ hφ₀ sφ hsφ
  obtain ⟨r₃, hb₃, hcomp⟩ := exists_composition_bounded sφ ψ d hd
  refine ⟨v.restrict (union_subset_union_left _ subset_union_left), ψ, d,
    fun t => max (max (r₁ t) (r₂ t)) (max (r₃ t) t), hψ, hd,
    (hb₁.max hb₂).max (hb₃.max hasContinuousBound_val), fun r hr hrt => ?_⟩
  have hr1 (t) : r₁ t ≤ r t := ((le_max_left _ _).trans (le_max_left _ _)).trans (hrt t)
  have hr2 (t) : r₂ t ≤ r t := ((le_max_right _ _).trans (le_max_left _ _)).trans (hrt t)
  have hr3 (t) : r₃ t ≤ r t := ((le_max_left _ _).trans (le_max_right _ _)).trans (hrt t)
  have hrtop : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun t => Subtype.coe_le_coe.mp
      (((le_max_right _ _).trans (le_max_right _ _)).trans (hrt t))) tendsto_id
  obtain ⟨χ, hχ⟩ := hcomp r hr hr3
  obtain ⟨Φ, hΦ⟩ := hfam r hr hr1
  let Φ₀ := Φ.compHom (pathPointEvaluation J 0) (γ := αJ) (fun _ _ => rfl)
  let Φ₁ := Φ.compHom (pathPointEvaluation J 1) (γ := αJ) (fun _ _ => rfl)
  have h0 : AsymptoticEquivalent χ Φ₀ := by
    refine hagree r hr2 χ hχ Φ₀ fun f a => ?_
    refine (hΦ f a 0).congr fun t => ?_
    have e : segmentWeight (1 - m) W.val t 0 = rep (u.unit t) := by
      change (((0 : I) : ℝ) : ℂ) • (1 - m) + ((1 - ((0 : I) : ℝ) : ℝ) : ℂ) • W.val t = _
      rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul, zero_add, sub_zero,
        Complex.ofReal_one, one_smul, hW]
    rw [e]
    rfl
  refine ⟨hrtop, χ, Φ₁, hχ, ?_,
    (v.restrict (union_subset_union_left _ subset_union_left)).reparam r hr hrtop, fun f x => ?_⟩
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel χ Φ₀ h0.nonempty_homotopy)
      (Relation.EqvGen.rel Φ₀ Φ₁ ⟨{ path := Φ, start := fun _ _ => rfl, finish := fun _ _ => rfl }⟩)
  · refine (hΦ f x 1).congr fun t => ?_
    have e : segmentWeight (1 - m) W.val t 1 = 1 - m := by
      change (((1 : I) : ℝ) : ℂ) • (1 - m) + ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) • W.val t = _
      rw [Set.Icc.coe_one, Complex.ofReal_one, one_smul, sub_self, Complex.ofReal_zero, zero_smul,
        add_zero]
    rw [e]
    rfl

end Bost.Asymptotic
