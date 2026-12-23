module

public import Bost.LocallyCompact.HaarMappingCylinderAction
public import Bost.LocallyCompact.HaarKHomotopy
public import Bost.LocallyCompact.HaarSplitK
public import Bost.LocallyCompact.HaarCoefficientComposition

@[expose] public section

noncomputable section
open scoped unitInterval
open Filter MeasureTheory MeasureTheory.Measure Topology

namespace Bost.Analytic.MappingCylinder

open LocallyCompact HaarCrossedProduct

variable {𝕜 : Type} {G A B : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace A] [CompleteSpace B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
    [α.StronglyContinuous] [β.StronglyContinuous]
    (f : A →ₙₐ[𝕜] B) [Fact (Continuous f)]
    (hCov : ∀ g a, f (α g a)=β g (f a))
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

abbrev cylinderType := ↥(mappingCylinder f)
abbrev coneType := ↥(cone f)

local notation "Z" => cylinderType f
local notation "W" => coneType f
local notation "δ" => action f α β hCov
local notation "ε" => coneAction f α β hCov

local instance cylinderCompleteSpace : CompleteSpace Z :=
  (mappingCylinder_closed f (Fact.out : Continuous f)).completeSpace_coe
local instance coneCompleteSpace : CompleteSpace W := (cone_closed f).completeSpace_coe

local instance cylinderNormedSpaceReal : NormedSpace ℝ Z where
  norm_smul_le r x := norm_smul_le r x.val
local instance coneNormedSpaceReal : NormedSpace ℝ W where
  norm_smul_le r x := norm_smul_le r x.val
local instance cylinderScalarTower : IsScalarTower ℝ Z Z where
  smul_assoc r x y := Subtype.ext (smul_mul_assoc r x.val y.val)
local instance coneScalarTower : IsScalarTower ℝ W W where
  smul_assoc r x y := Subtype.ext (smul_mul_assoc r x.val y.val)
local instance cylinderScalarComm : SMulCommClass ℝ Z Z where
  smul_comm r x y := Subtype.ext (smul_comm r x.val y.val)
local instance coneScalarComm : SMulCommClass ℝ W W where
  smul_comm r x y := Subtype.ext (smul_comm r x.val y.val)

theorem head_continuous : Continuous (head f) :=
  (continuous_eval_const (0 : I)).comp (continuous_snd.comp continuous_subtype_val)

theorem project_continuous : Continuous (project f) :=
  continuous_fst.comp continuous_subtype_val

theorem const_continuous : Continuous (const f) := by
  have h : Continuous (fun a : A => ContinuousMap.const I (f a)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (Fact.out : Continuous f).comp continuous_fst
  exact (continuous_id.prodMk h).subtype_mk _

local notation "lz" => mapCoefficients (α := α) (β := (δ)) (μ := μ)
  (const f) (const_continuous f) (const_equivariant f α β hCov)
local notation "rz" => mapCoefficients (α := (δ)) (β := α) (μ := μ)
  (project f) (project_continuous f) (project_equivariant f α β hCov)
local notation "hz" => mapCoefficients (α := (δ)) (β := β) (μ := μ)
  (head f) (head_continuous f) (head_equivariant f α β hCov)
local notation "iz" => mapCoefficients (α := (ε)) (β := (δ)) (μ := μ)
  (coneInclusion f) (Isometry.continuous (coneInclusion_isometry f)) (coneInclusion_equivariant f α β hCov)
local notation "fz" => mapCoefficients (α := α) (β := β) (μ := μ)
  f (Fact.out : Continuous f) hCov
local notation "HcA" => HaarCrossedProduct α μ
local notation "HcB" => HaarCrossedProduct β μ
local notation "HcZ" => HaarCrossedProduct (δ) μ
local notation "HcW" => HaarCrossedProduct (ε) μ
local notation "KAB" => nonUnitalKComparisonMap (𝕜 := 𝕜) (E := HcA) (R := HcB)
local notation "KAZ" => nonUnitalKComparisonMap (𝕜 := 𝕜) (E := HcA) (R := HcZ)
local notation "KZA" => nonUnitalKComparisonMap (𝕜 := 𝕜) (E := HcZ) (R := HcA)
local notation "KZB" => nonUnitalKComparisonMap (𝕜 := 𝕜) (E := HcZ) (R := HcB)
local notation "KWA" => nonUnitalKComparisonMap (𝕜 := 𝕜) (E := HcW) (R := HcA)
local notation "KWB" => nonUnitalKComparisonMap (𝕜 := 𝕜) (E := HcW) (R := HcB)
local notation "Kmap" => nonUnitalKComparisonMap (𝕜 := 𝕜)
local notation "clz" => continuous_mapCoefficients (α := α) (β := (δ)) (μ := μ)
  (const f) (const_continuous f) (const_equivariant f α β hCov)
local notation "crz" => continuous_mapCoefficients (α := (δ)) (β := α) (μ := μ)
  (project f) (project_continuous f) (project_equivariant f α β hCov)
local notation "chz" => continuous_mapCoefficients (α := (δ)) (β := β) (μ := μ)
  (head f) (head_continuous f) (head_equivariant f α β hCov)
local notation "ciz" => continuous_mapCoefficients (α := (ε)) (β := (δ)) (μ := μ)
  (coneInclusion f) (Isometry.continuous (coneInclusion_isometry f)) (coneInclusion_equivariant f α β hCov)
local notation "cfz" => continuous_mapCoefficients (α := α) (β := β) (μ := μ)
  f (Fact.out : Continuous f) hCov

set_option backward.isDefEq.respectTransparency false

def haarConeToSource : HaarCrossedProduct (ε) μ →ₙₐ[𝕜] HaarCrossedProduct α μ := (rz).comp (iz)

theorem haarConeToSource_continuous : Continuous (haarConeToSource f hCov μ) :=
  (crz).comp (ciz)

theorem haarProject_comp_const : (rz).comp (lz)=NonUnitalAlgHom.id 𝕜 (HaarCrossedProduct α μ) := by
  let q := (project f).comp (const f)
  have hq : q=NonUnitalAlgHom.id 𝕜 A := NonUnitalAlgHom.ext (project_const f)
  let hQ := (project_continuous f).comp (const_continuous f)
  have hEquiv (g : G) (a : A) : q (α g a)=α g (q a) := by
    change project f (const f (α g a))=α g (project f (const f a))
    rw [project_const,project_const]
  calc
    _ = mapCoefficients (α := α) (β := α) (μ := μ) q hQ hEquiv :=
      (mapCoefficients_comp (α := α) (β := (δ)) (γ := α) (μ := μ)
        (const f) (project f) (const_continuous f) (project_continuous f)
        (const_equivariant f α β hCov) (project_equivariant f α β hCov)).symm
    _ = _ := (mapCoefficients_congr (α := α) (β := α) (μ := μ) hq hQ continuous_id hEquiv
      (fun _ _ => rfl)).trans (mapCoefficients_id (α := α) (μ := μ))

theorem haarHead_comp_const : (hz).comp (lz)=(fz) := by
  let q := (head f).comp (const f)
  have hq : q=f := NonUnitalAlgHom.ext (head_const f)
  let hQ := (head_continuous f).comp (const_continuous f)
  have hEquiv (g : G) (a : A) : q (α g a)=β g (q a) := by
    change head f (const f (α g a))=β g (head f (const f a))
    rw [head_const,head_const,hCov]
  calc
    _ = mapCoefficients (α := α) (β := β) (μ := μ) q hQ hEquiv :=
      (mapCoefficients_comp (α := α) (β := (δ)) (γ := β) (μ := μ)
        (const f) (head f) (const_continuous f) (head_continuous f)
        (const_equivariant f α β hCov) (head_equivariant f α β hCov)).symm
    _ = _ := mapCoefficients_congr (α := α) (β := β) (μ := μ) hq hQ (Fact.out : Continuous f) hEquiv hCov

theorem exists_haarConeK_preimage (j : ℤ) (x : NonUnitalK 𝕜 («I» := HcA) j)
    (hx : (KAB) (fz) (cfz) j x=0) :
    ∃ y : NonUnitalK 𝕜 («I» := HcW) j,
      (KWA) (haarConeToSource f hCov μ) (haarConeToSource_continuous f hCov μ) j y=x := by
  let hL := clz
  let hR := crz
  let hH := chz
  let hI := ciz
  let hF := cfz
  let xZ := (KAZ) (lz) hL j x
  have hKill : (KZB) (hz) hH j xZ=0 := by
    change (((KZB) (hz) hH j).comp ((KAZ) (lz) hL j)) x=0
    rw [← nonUnitalKComparisonMap_comp (A := HcA) (B := HcZ) (D := HcB) j (lz) (hz) hL hH (hH.comp hL),
      nonUnitalKComparisonMap_congr (A := HcA) (B := HcB) j (haarHead_comp_const f hCov μ) (hH.comp hL) hF]
    exact hx
  have hi' : ∀ a : W, ‖coneInclusion f a‖ = ‖a‖ :=
    (coneInclusion_isometry f).norm_map_of_map_zero (map_zero _)
  have hci : ∀ (g : G) (a : W), coneInclusion f ((ε) g a) = (δ) g (coneInclusion f a) :=
    coneInclusion_equivariant f α β hCov
  have hcq : ∀ (g : G) (a : Z), head f ((δ) g a) = β g (head f a) := head_equivariant f α β hCov
  let sL : B →L[𝕜] Z := headSection f
  have hSplit : ∀ b, head f (sL b) = b := head_headSection f
  have hZero : ∀ a : W, head f (coneInclusion f a) = 0 := head_coneInclusion f
  have hLift : ∀ a : Z, head f a = 0 → ∃ b : W, coneInclusion f b = a := exists_coneInclusion_preimage f
  obtain ⟨y,hy⟩ := exists_haarK_preimage_of_linearSplit (αI := (ε)) (αE := (δ)) (αQ := β) (μ := μ)
    (coneInclusion f) (head f) hi' (head_continuous f) hci hcq sL hSplit hZero hLift j xZ hKill
  refine ⟨y,?_⟩
  change (KWA) ((rz).comp (iz)) (hR.comp hI) j y=x
  rw [nonUnitalKComparisonMap_comp (A := HcW) (B := HcZ) (D := HcA) j (iz) (rz) hI hR (hR.comp hI),
    AddMonoidHom.comp_apply,hy]
  change (((KZA) (rz) hR j).comp ((KAZ) (lz) hL j)) x=x
  rw [← nonUnitalKComparisonMap_comp (A := HcA) (B := HcZ) (D := HcA) j (lz) (rz) hL hR (hR.comp hL),
    nonUnitalKComparisonMap_congr (A := HcA) (B := HcA) j (haarProject_comp_const f hCov μ) (hR.comp hL)
      continuous_id,
    nonUnitalKComparisonMap_id (A := HcA) j continuous_id,AddMonoidHom.id_apply]

def coneEvaluation (t : I) : W →ₙₐ[𝕜] B where
  toFun x := x.val.val.2 t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

theorem coneEvaluation_continuous :
    Continuous fun p : I × W => coneEvaluation f p.1 p.2 :=
  continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp
    (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)

theorem coneEvaluation_bound (t : I) (x : W) : ‖coneEvaluation f t x‖ ≤ ‖x‖ :=
  (x.val.val.2.norm_coe_le_norm t).trans (le_max_right _ _)

theorem coneEvaluation_equivariant (t : I) (g : G) (x : W) :
    coneEvaluation f t (coneAction f α β hCov g x)=β g (coneEvaluation f t x) := rfl

theorem inducedK_zero {U V : Type*}
    [NonUnitalNormedRing U] [NormedSpace 𝕜 U] [IsScalarTower 𝕜 U U] [SMulCommClass 𝕜 U U]
    [NonUnitalNormedRing V] [NormedSpace 𝕜 V] [IsScalarTower 𝕜 V V] [SMulCommClass 𝕜 V V]
    (j : ℤ) (x : NonUnitalK 𝕜 («I» := U) j) :
    (Kmap) (0 : U →ₙₐ[𝕜] V) continuous_const j x=0 := by
  rw [nonUnitalKComparisonMap_zero j, AddMonoidHom.zero_apply]

theorem haarConeK_composite_zero (j : ℤ) (y : NonUnitalK 𝕜 («I» := HcW) j) :
    (KAB) (fz) (cfz) j
      ((KWA) (haarConeToSource f hCov μ) (haarConeToSource_continuous f hCov μ) j y)=0 := by
  let E := familyAt (α := (ε)) (β := β) (μ := μ) (coneEvaluation f) (coneEvaluation_continuous f)
    (coneEvaluation_equivariant f hCov)
  let hE (t : I) : Continuous (E t) := continuous_familyAt_member _ _ _ _
  have h₀ : E 0=0 := by
    have hcoef : coneEvaluation f 0=0 := NonUnitalAlgHom.ext (fun x : W => x.property)
    exact (mapCoefficients_congr (α := (ε)) (β := β) (μ := μ) hcoef
      ((coneEvaluation_continuous f).comp (Continuous.prodMk (continuous_const : Continuous fun _ : W => (0 : I))
        continuous_id))
      continuous_const (coneEvaluation_equivariant f hCov 0)
      (fun g _ => (map_zero (β g)).symm)).trans (mapCoefficients_zero (α := (ε)) (β := β) (μ := μ))
  have h₁ : E 1=(fz).comp (haarConeToSource f hCov μ) := by
    let q := (project f).comp (coneInclusion f)
    let hQ := (project_continuous f).comp (coneInclusion_isometry f).continuous
    have hEquiv (g : G) (x : W) : q ((ε) g x)=α g (q x) :=
      (congrArg (project f) (coneInclusion_equivariant f α β hCov g x)).trans
        (project_equivariant f α β hCov g (coneInclusion f x))
    have hcoef : coneEvaluation f 1=f.comp q := NonUnitalAlgHom.ext (fun x : W => x.val.property)
    let hF₀ : Continuous f := Fact.out
    have hFQ (g : G) (x : W) : (f.comp q) ((ε) g x)=β g ((f.comp q) x) :=
      (congrArg f (hEquiv g x)).trans (hCov g (q x))
    calc
      _ = mapCoefficients (α := (ε)) (β := β) (μ := μ) (f.comp q) (hF₀.comp hQ) hFQ :=
        mapCoefficients_congr (α := (ε)) (β := β) (μ := μ) hcoef
          ((coneEvaluation_continuous f).comp (Continuous.prodMk
            (continuous_const : Continuous fun _ : W => (1 : I)) continuous_id))
          (hF₀.comp hQ) (coneEvaluation_equivariant f hCov 1) hFQ
      _ = (fz).comp (mapCoefficients (α := (ε)) (β := α) (μ := μ) q hQ hEquiv) :=
        mapCoefficients_comp (α := (ε)) (β := α) (γ := β) (μ := μ) q f hQ hF₀ hEquiv hCov
      _ = _ := congrArg ((fz).comp)
        (mapCoefficients_comp (α := (ε)) (β := (δ)) (γ := α) (μ := μ)
          (coneInclusion f) (project f) (coneInclusion_isometry f).continuous
          (project_continuous f) (coneInclusion_equivariant f α β hCov) (project_equivariant f α β hCov))
  let hF := cfz
  let hS := haarConeToSource_continuous f hCov μ
  have hH : (KWB) (E 0) (hE 0) j=(KWB) (E 1) (hE 1) j :=
    nonUnitalK_map_eq_of_haarHomotopy (α := (ε)) (β := β) (μ := μ) (coneEvaluation f)
      (coneEvaluation_continuous f) (coneEvaluation_bound f) (coneEvaluation_equivariant f hCov) j
  rw [nonUnitalKComparisonMap_congr (A := HcW) (B := HcB) j h₀ (hE 0) continuous_const,
    nonUnitalKComparisonMap_congr (A := HcW) (B := HcB) j h₁ (hE 1) (hF.comp hS),
    nonUnitalKComparisonMap_comp (A := HcW) (B := HcA) (D := HcB) j (haarConeToSource f hCov μ) (fz)
      hS hF (hF.comp hS)] at hH
  exact (DFunLike.congr_fun hH y).symm.trans (inducedK_zero (U := HcW) (V := HcB) j y)

theorem haarConeK_exact (j : ℤ) (x : NonUnitalK 𝕜 («I» := HcA) j) :
    (KAB) (fz) (cfz) j x=0 ↔
      ∃ y : NonUnitalK 𝕜 («I» := HcW) j,
        (KWA) (haarConeToSource f hCov μ) (haarConeToSource_continuous f hCov μ) j y=x := by
  refine ⟨exists_haarConeK_preimage f hCov μ j x,?_⟩
  rintro ⟨y,rfl⟩
  exact haarConeK_composite_zero f hCov μ j y

end Bost.Analytic.MappingCylinder
