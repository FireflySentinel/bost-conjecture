module

public import Bost.Amenable.ProperSliceInductionData
public import Bost.Amenable.ProperSliceCentralFunctions

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.SliceData

open Bost.KK Bost.Statement Bost.Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {P : ProperSupportedObject.{max u v,v} G} {K : Subgroup G}
  [IsClosed (K : Set G)] (D : SliceData P K)

local notation "A" => P.obj.alg.carrier
local notation "α₀" => P.obj.alg.action
local notation "X" => P.space
local notation "Y" => G ⧸ K
local notation "q" => D.ideal.fiberHom
local notation "B" => D.ideal.Fiber
local notation "β₀" => D.fiberAction
local notation "Ind" => Induced K β₀

def sectionValue (a : A) (g : G) : B := q (α₀ g⁻¹ a)

omit [IsTopologicalGroup G] [T2Space G] [IsClosed (K : Set G)] in
theorem sectionValue_norm_le (a : A) (g : G) : ‖D.sectionValue a g‖≤‖a‖ :=
  (D.ideal.fiberHom_norm_le _).trans ((α₀).norm_apply _ _).le

omit [T2Space G] [IsClosed (K : Set G)] in
theorem sectionValue_continuous (a : A) : Continuous (D.sectionValue a) :=
  ((q : A →ₗ[ℂ] B).mkContinuous 1
    (fun z => (D.ideal.fiberHom_norm_le z).trans_eq (one_mul _).symm)).continuous.comp
    ((IsometricAction.StronglyContinuous.continuous_orbit (α:=α₀) a).comp continuous_inv)

omit [IsTopologicalGroup G] [T2Space G] [IsClosed (K : Set G)] in
theorem sectionValue_mul (a : A) (g : G) (k : K) :
    D.sectionValue a (g*k)=β₀ k⁻¹ (D.sectionValue a g) := by
  unfold sectionValue
  rw [mul_inv_rev,(α₀).mul_apply,D.fiberAction_mk]
  rfl

omit [IsTopologicalGroup G] [T2Space G] [IsClosed (K : Set G)] in
theorem sectionValue_central (f : C₀(X,ℂ)) (a : A) (g : G) :
    D.sectionValue (P.centerHom f*a) g =
    q (P.centerHom (P.centerTranslate g⁻¹ f))*D.sectionValue a g := by
  unfold sectionValue
  rw [map_mul,P.centerHom_translate,map_mul]

theorem sectionValue_vanishes (a : A) : VanishesModulo K fun g => ‖D.sectionValue a g‖ := by
  intro ε hε
  obtain ⟨b,hb,hab⟩ := Metric.mem_closure_iff.mp (P.nondegenerate a) (ε/2) (half_pos hε)
  obtain ⟨f,b,rfl⟩ := hb
  have hab' : ‖a-P.centerHom f*b‖<ε/2 := by simpa only [dist_eq_norm,norm_sub_rev] using hab
  let δ := ε/(4*(‖b‖+1))
  have hδ : 0<δ := div_pos hε (by positivity)
  let C := D.map '' {x : X | δ≤‖f x‖}
  have hC : IsCompact C := (Bost.Analytic.isCompact_c0_superlevel f hδ).image D.continuous_map
  refine ⟨C,hC,fun g hg => ?_⟩
  have hf (x : X) (hx : x∈D.baseFiber) : ‖P.centerTranslate g⁻¹ f x‖<δ := by
    rw [P.centerTranslate_apply,inv_inv]
    apply lt_of_not_ge
    intro hh
    apply hg
    exact ⟨g•x,hh,D.smul_baseFiber g hx⟩
  have hh := P.fiber_center_norm_le D.baseFiber (D.fiberAt_isClosed _) _ hδ hf
  have hdiff : ‖D.sectionValue a g-D.sectionValue (P.centerHom f*b) g‖<ε/2 := by
    rw [← show D.sectionValue (a-P.centerHom f*b) g = D.sectionValue a g-D.sectionValue (P.centerHom f*b) g by
      unfold sectionValue; rw [map_sub,map_sub]]
    exact (D.sectionValue_norm_le _ _).trans_lt hab'
  have hloc : ‖D.sectionValue (P.centerHom f*b) g‖≤δ*‖b‖ := by
    rw [D.sectionValue_central]
    exact (norm_mul_le _ _).trans (mul_le_mul hh (D.sectionValue_norm_le _ _) (norm_nonneg _) hδ.le)
  have hδb : δ*‖b‖ ≤ ε/4 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  exact (norm_le_norm_sub_add _ _).trans_lt (by linarith [hdiff,hloc,hδb])

def sectionBCF (a : A) : G →ᵇ B :=
  BoundedContinuousFunction.ofNormedAddCommGroup (D.sectionValue a) (D.sectionValue_continuous a)
    ‖a‖ (D.sectionValue_norm_le a)

def sectionFun (a : A) : Ind :=
  ⟨D.sectionBCF a, D.sectionValue_mul a, D.sectionValue_vanishes a⟩

theorem sectionFun_apply (a : A) (g : G) :
    (D.sectionFun a : G →ᵇ B) g=D.sectionValue a g :=
  congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup (D.sectionValue a)
    (D.sectionValue_continuous a) ‖a‖ (D.sectionValue_norm_le a)) g

def sectionHom : A →⋆ₙₐ[ℂ] Ind where
  toFun := D.sectionFun
  map_zero' := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change (D.sectionFun 0 : G →ᵇ B) g=0
    rw [D.sectionFun_apply]
    unfold sectionValue
    rw [map_zero,map_zero]
  map_add' a b := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change (D.sectionFun (a+b) : G →ᵇ B) g=
      (D.sectionFun a : G →ᵇ B) g+(D.sectionFun b : G →ᵇ B) g
    rw [D.sectionFun_apply,D.sectionFun_apply,D.sectionFun_apply]
    unfold sectionValue
    rw [map_add,map_add]
  map_mul' a b := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change (D.sectionFun (a*b) : G →ᵇ B) g=
      (D.sectionFun a : G →ᵇ B) g*(D.sectionFun b : G →ᵇ B) g
    rw [D.sectionFun_apply,D.sectionFun_apply,D.sectionFun_apply]
    unfold sectionValue
    rw [map_mul,map_mul]
  map_smul' r a := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change (D.sectionFun (r • a) : G →ᵇ B) g=r • (D.sectionFun a : G →ᵇ B) g
    rw [D.sectionFun_apply,D.sectionFun_apply]
    unfold sectionValue
    rw [(α₀).map_smul,map_smul]
  map_star' a := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change (D.sectionFun (star a) : G →ᵇ B) g=star ((D.sectionFun a : G →ᵇ B) g)
    rw [D.sectionFun_apply,D.sectionFun_apply]
    unfold sectionValue
    rw [IsometricAction.PreservesStar.map_star (α:=α₀),map_star]

theorem sectionHom_apply (a : A) (g : G) :
    (D.sectionHom a : G →ᵇ B) g=D.sectionValue a g := D.sectionFun_apply a g

theorem sectionHom_equivariant (g : G) (a : A) :
    D.sectionHom (α₀ g a) = inducedAction K β₀ g (D.sectionHom a) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro h
  rw [inducedAction_apply,D.sectionHom_apply,D.sectionHom_apply]
  change q (α₀ h⁻¹ (α₀ g a))=q (α₀ (g⁻¹*h)⁻¹ a)
  rw [← (α₀).mul_apply,mul_inv_rev,inv_inv]

end Bost.Amenable.HigsonKasparov.SliceData
