module

public import Bost.Analytic.KasparovCoefficientEquiv
public import Bost.Analytic.CompactOpenOvergroup
public import Bost.LocallyCompact.CompactInducedCoefficients
public import Bost.LocallyCompact.OpenCosetC0Sections

@[expose] public section

noncomputable section
open Set Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    (U : OpenSubgroup G) {K : Subgroup G} (hKU : K ≤ U.toSubgroup)
    (β : IsometricAction 𝕜 K A) [β.PreservesStar]

local notation "X" => G ⧸ U.toSubgroup
local notation "L" => K.subgroupOf U.toSubgroup

def actionInsideOpen : IsometricAction 𝕜 L A := β.restrict
  { toFun := fun k => ⟨k.val, k.property⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

instance actionInsideOpen_preservesStar : (actionInsideOpen U β).PreservesStar where
  map_star k a := IsometricAction.PreservesStar.map_star (α := β) ⟨k.val, k.property⟩ a

instance actionInsideOpen_stronglyContinuous [β.StronglyContinuous] : (actionInsideOpen U β).StronglyContinuous where
  continuous_orbit a := (IsometricAction.StronglyContinuous.continuous_orbit (α := β) a).comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

def sectionAtOpenCoset (f : CompactInducedCoefficients β) (x : X) :
    CompactInducedCoefficients (actionInsideOpen U β) :=
  ⟨c0ToOpenCosets U f.val x, fun u k => by
    change f.val (openCosetRepresentative U x * ((u : G) * (k : G))) =
      β (⟨k.val, k.property⟩ : K)⁻¹ (f.val (openCosetRepresentative U x * (u : G)))
    rw [← mul_assoc]
    exact f.property (openCosetRepresentative U x * (u : G)) ⟨k.val, k.property⟩⟩

def compactInducedIntoOpen (f : CompactInducedCoefficients β) :
    C₀(X, CompactInducedCoefficients (actionInsideOpen U β)) where
  toFun x := sectionAtOpenCoset U β f x
  continuous_toFun := by
    let : DiscreteTopology X := QuotientGroup.discreteTopology U.isOpen
    exact continuous_of_discreteTopology
  zero_at_infty' := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty (c0ToOpenCosets U f.val)) ε hε] with x hx
    rw [dist_zero_right] at hx ⊢
    exact hx

def forgetCosetSubtype (f : C₀(X, CompactInducedCoefficients (actionInsideOpen U β))) :
    C₀(X, C₀(U, A)) where
  toFun x := (f x).val
  continuous_toFun := continuous_subtype_val.comp f.continuous
  zero_at_infty' := (continuous_subtype_val.tendsto (0 : CompactInducedCoefficients (actionInsideOpen U β))).comp (zero_at_infty f)

omit [IsTopologicalGroup G] in
theorem openCosetCoordinate_mul_K (g : G) (k : K) :
    openCosetCoordinate U (g * (k : G)) = openCosetCoordinate U g * ⟨k, hKU k.property⟩ := by
  apply Subtype.ext
  change (openCosetRepresentative U (QuotientGroup.mk (g * (k : G))))⁻¹ * (g * (k : G)) =
    ((openCosetRepresentative U (QuotientGroup.mk g))⁻¹ * g) * (k : G)
  rw [QuotientGroup.mk_mul_of_mem g (hKU k.property), mul_assoc]

def compactInducedFromOpen (f : C₀(X, CompactInducedCoefficients (actionInsideOpen U β))) :
    CompactInducedCoefficients β :=
  ⟨openCosetsToC0 U (forgetCosetSubtype U β f), fun g k => by
    let ku : L := ⟨⟨k, hKU k.property⟩, k.property⟩
    change (f (QuotientGroup.mk (g * (k : G)))).val (openCosetCoordinate U (g * (k : G))) =
      β k⁻¹ ((f (QuotientGroup.mk g)).val (openCosetCoordinate U g))
    rw [QuotientGroup.mk_mul_of_mem g (hKU k.property), openCosetCoordinate_mul_K U hKU]
    exact (f (QuotientGroup.mk g)).property (openCosetCoordinate U g) ku⟩

def compactInductionInStages : IsometricStarAlgebraEquiv 𝕜 (CompactInducedCoefficients β)
    C₀(X, CompactInducedCoefficients (actionInsideOpen U β)) where
  toLinearIsometryEquiv :=
    { toFun := compactInducedIntoOpen U β
      invFun := compactInducedFromOpen U hKU β
      left_inv f := Subtype.ext (ZeroAtInftyContinuousMap.ext fun g => by
        change f.val (openCosetRepresentative U (QuotientGroup.mk g) * (openCosetCoordinate U g : G)) = _
        rw [openCosetRepresentative_mul_coordinate])
      right_inv f := ZeroAtInftyContinuousMap.ext fun x => Subtype.ext (ZeroAtInftyContinuousMap.ext fun u => by
        change (f (QuotientGroup.mk (openCosetRepresentative U x * (u : G)))).val
          (openCosetCoordinate U (openCosetRepresentative U x * (u : G))) = (f x).val u
        rw [QuotientGroup.mk_mul_of_mem _ u.property, openCosetRepresentative_mk, openCosetCoordinate_mul])
      map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
      map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
      norm_map' f := by
        let p := compactInducedIntoOpen U β f
        let q := c0ToOpenCosets U f.val
        change ‖p.toBCF‖ = ‖f.val.toBCF‖
        have h (x : X) : ‖p x‖ = ‖q x‖ := rfl
        have hn : ‖q.toBCF‖ = ‖f.val.toBCF‖ := (openCosetC0Equiv (𝕜 := 𝕜) U).norm_map f.val
        rw [← hn]
        apply le_antisymm
        · apply (BoundedContinuousFunction.norm_le (norm_nonneg q.toBCF)).mpr
          intro x
          change ‖p x‖ ≤ ‖q.toBCF‖
          exact (h x).le.trans (q.toBCF.norm_coe_le_norm x)
        · apply (BoundedContinuousFunction.norm_le (norm_nonneg p.toBCF)).mpr
          intro x
          change ‖q x‖ ≤ ‖p.toBCF‖
          exact (h x).symm.le.trans (p.toBCF.norm_coe_le_norm x) }
  map_mul _ _ := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_star _ := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)

theorem compactInductionInStages_equivariant (g : G) (f : CompactInducedCoefficients β) :
    (compactInductionInStages U hKU β).toLinearIsometryEquiv (compactInducedCoefficientAction β g f) =
      openInducedAction U (compactInducedCoefficientAction (actionInsideOpen U β)) g
        ((compactInductionInStages U hKU β).toLinearIsometryEquiv f) := by
  let : DiscreteTopology X := QuotientGroup.discreteTopology U.isOpen
  apply ZeroAtInftyContinuousMap.ext
  intro x
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro u
  let s := openCosetRepresentative U
  let c := inducedCocycle (openCosetBase U) s (openCosetRepresentative_smul U) g x
  change f.val (g⁻¹ * (s x * (u : G))) = f.val (s (g⁻¹ • x) * ((c : G)⁻¹ * (u : G)))
  congr 1
  dsimp [c]
  rw [inducedCocycle_val]
  group

omit [IsTopologicalGroup G] in
include hKU in
theorem isCompact_subgroupInsideOpen (hK : IsCompact (K : Set G)) : IsCompact (L : Set U) := by
  let j (k : K) : U := ⟨k, hKU k.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he : Set.range j = (L : Set U) := by
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      exact k.property
    · intro hu
      exact ⟨⟨u, hu⟩, Subtype.ext rfl⟩
  rw [← he, ← image_univ]
  exact isCompact_univ.image hj

theorem exists_compactInductionInAlmostConnectedStage [T2Space G] [LocallyCompactSpace G]
    (hK : IsCompact (K : Set G)) :
    ∃ S : CompactOpenStage G,
      let H := liftOpenSubgroup G S.val
      let βH := actionInsideOpen H β
      IsCompact (K.subgroupOf H.toSubgroup : Set H) ∧
        ∃ e : IsometricStarAlgebraEquiv 𝕜 (CompactInducedCoefficients β)
          C₀(G ⧸ H.toSubgroup, CompactInducedCoefficients βH),
          ∀ g f, e.toLinearIsometryEquiv (compactInducedCoefficientAction β g f) =
            openInducedAction H (compactInducedCoefficientAction βH) g (e.toLinearIsometryEquiv f) := by
  obtain ⟨S, hS⟩ := exists_compactOpenStage_containing K hK
  let H := liftOpenSubgroup G S.val
  exact ⟨S, isCompact_subgroupInsideOpen H hS hK, compactInductionInStages H hS β,
    compactInductionInStages_equivariant H hS β⟩

section CompactRestrictions

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [T2Space D] [LocallyCompactSpace D]

local notation "V" i => liftOpenSubgroup D (Subtype.val i)

theorem compactSubgroup_conjugateFactorization
    (H : ∀ i : CompactOpenStage D, Subgroup (V i))
    (hFixed : ∀ (i : CompactOpenStage D) (K₀ : Subgroup (V i)), IsCompact (K₀ : Set (V i)) →
      ∃ x : (V i) ⧸ H i, ∀ l ∈ K₀, l • x = x)
    (J : Subgroup D) (hJ : IsCompact (J : Set D)) :
    ∃ (i : CompactOpenStage D) (g : V i) (q : J →* H i), Continuous q ∧
      ∀ j : J, (j : D) = (g : D) * ((q j : V i) : D) * (g : D)⁻¹ := by
  obtain ⟨i, hi⟩ := exists_compactOpenStage_containing J hJ
  let J₀ := J.subgroupOf (V i).toSubgroup
  let q₀ := inclusionIntoCompactOpenStage i hi
  obtain ⟨x, hx⟩ := hFixed i J₀ (isCompact_subgroupInsideOpen (V i) hi hJ)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hq (j : J) : g⁻¹ * q₀ j * g ∈ H i := by
    have ht : QuotientGroup.mk (q₀ j * g) = (QuotientGroup.mk g : (V i) ⧸ H i) :=
      hx (q₀ j) j.property
    simpa only [mul_assoc] using QuotientGroup.eq.mp ht.symm
  let q : J →* H i :=
    { toFun := fun j => ⟨g⁻¹ * q₀ j * g, hq j⟩
      map_one' := Subtype.ext (by
        change g⁻¹ * q₀ 1 * g = 1
        rw [map_one, mul_one, inv_mul_cancel])
      map_mul' j k := Subtype.ext (by
        change g⁻¹ * q₀ (j * k) * g = (g⁻¹ * q₀ j * g) * (g⁻¹ * q₀ k * g)
        rw [map_mul]
        group) }
  refine ⟨i, g, q, ?_, fun j => ?_⟩
  · exact ((continuous_const.mul (continuous_inclusionIntoCompactOpenStage i hi)).mul continuous_const).subtype_mk _
  · change (j : D) = (g : D) * ((g : D)⁻¹ * (j : D) * (g : D)) * (g : D)⁻¹
    group

end CompactRestrictions

end Bost.Analytic
