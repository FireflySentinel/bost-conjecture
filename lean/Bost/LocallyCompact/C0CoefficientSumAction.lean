module

public import Bost.LocallyCompact.C0CoefficientSum
public import Bost.LocallyCompact.HaarCrossedProduct

@[expose] public section

noncomputable section
open Set Filter
open scoped Classical ENNReal Topology

namespace Bost.LocallyCompact

variable {𝕜 : Type} [RCLike 𝕜] {ι G : Type*} [Group G] {A : ι → Type*}
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)]
    (α : ∀ i, IsometricAction 𝕜 G (A i))

def boundedCoefficientTranslate (g : G) (x : lp A ∞) : lp A ∞ :=
  ⟨fun i => α i g (x i), by
    apply memℓp_infty_iff.mpr
    simpa only [IsometricAction.norm_apply] using (memℓp_infty_iff.mp x.property)⟩

def boundedCoefficientAction : IsometricAction 𝕜 G (lp A ∞) where
  toMonoidHom :=
    { toFun g :=
        { toFun := boundedCoefficientTranslate α g
          invFun := boundedCoefficientTranslate α g⁻¹
          left_inv x := lp.ext (funext fun i => by
            change α i g⁻¹ (α i g (x i)) = x i
            rw [← IsometricAction.mul_apply, inv_mul_cancel, IsometricAction.one_apply])
          right_inv x := lp.ext (funext fun i => by
            change α i g (α i g⁻¹ (x i)) = x i
            rw [← IsometricAction.mul_apply, mul_inv_cancel, IsometricAction.one_apply])
          map_add' x y := lp.ext (funext fun i => map_add (α i g) (x i) (y i))
          map_mul' x y := lp.ext (funext fun i => map_mul (α i g) (x i) (y i)) }
      map_one' := RingEquiv.ext fun x => lp.ext (funext fun i => (α i).one_apply (x i))
      map_mul' g h := RingEquiv.ext fun x => lp.ext (funext fun i => (α i).mul_apply g h (x i)) }
  norm_toMonoidHom g x := by
    change (⨆ i, ‖α i g (x i)‖) = ⨆ i, ‖x i‖
    simp only [IsometricAction.norm_apply]
  smul_toMonoidHom g a x := lp.ext (funext fun i => (α i).map_smul g a (x i))

local notation "C" => c0CoefficientSum (𝕜 := 𝕜) (A := A)

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem boundedCoefficientAction_mem_c0 (g : G) {x : lp A ∞} (hx : x ∈ C) :
    boundedCoefficientAction α g x ∈ C := by
  have hClosed : IsClosed ((boundedCoefficientAction α g) ⁻¹' (C : Set (lp A ∞))) :=
    isClosed_c0CoefficientSum.preimage ((boundedCoefficientAction α).continuous g)
  apply closure_minimal ?_ hClosed hx
  rintro x ⟨s, hx⟩
  exact subset_closure ⟨s, fun i hi => by
    change α i g (x i) = 0
    rw [hx i hi, map_zero]⟩

def c0CoefficientAction : IsometricAction 𝕜 G ↥C where
  toMonoidHom :=
    { toFun g :=
        { toFun x := ⟨boundedCoefficientAction α g x.val, boundedCoefficientAction_mem_c0 α g x.property⟩
          invFun x := ⟨boundedCoefficientAction α g⁻¹ x.val, boundedCoefficientAction_mem_c0 α g⁻¹ x.property⟩
          left_inv x := Subtype.ext (by
            change boundedCoefficientAction α g⁻¹ (boundedCoefficientAction α g x.val) = x.val
            rw [← IsometricAction.mul_apply, inv_mul_cancel, IsometricAction.one_apply])
          right_inv x := Subtype.ext (by
            change boundedCoefficientAction α g (boundedCoefficientAction α g⁻¹ x.val) = x.val
            rw [← IsometricAction.mul_apply, mul_inv_cancel, IsometricAction.one_apply])
          map_add' x y := Subtype.ext (map_add (boundedCoefficientAction α g) x.val y.val)
          map_mul' x y := Subtype.ext (map_mul (boundedCoefficientAction α g) x.val y.val) }
      map_one' := RingEquiv.ext fun x => Subtype.ext ((boundedCoefficientAction α).one_apply x.val)
      map_mul' g h := RingEquiv.ext fun x => Subtype.ext ((boundedCoefficientAction α).mul_apply g h x.val) }
  norm_toMonoidHom g x := (boundedCoefficientAction α).norm_apply g x.val
  smul_toMonoidHom g a x := Subtype.ext ((boundedCoefficientAction α).map_smul g a x.val)

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
@[simp] theorem c0CoefficientAction_apply_coordinate (g : G) (x : C) (i : ι) :
    (c0CoefficientAction α g x).val i = α i g (x.val i) := rfl

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
@[simp] theorem c0CoefficientAction_apply_single (g : G) (i : ι) (a : A i) :
    c0CoefficientAction α g (c0CoefficientSingle (𝕜 := 𝕜) i a) =
      c0CoefficientSingle (𝕜 := 𝕜) i (α i g a) := by
  apply Subtype.ext
  apply lp.ext
  funext j
  rw [c0CoefficientAction_apply_coordinate, c0CoefficientSingle_val, c0CoefficientSingle_val]
  by_cases h : j = i
  · subst j
    simp only [lp.single_apply_self]
  · simp only [lp.single_apply_ne _ _ _ h, map_zero]

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientAction_mem_stage (g : G) (s : Finset ι) {x : C} (hx : x ∈ c0CoefficientStage s) :
    c0CoefficientAction α g x ∈ c0CoefficientStage s := by
  intro i hi
  change (c0CoefficientAction α g x).val i = 0
  rw [c0CoefficientAction_apply_coordinate, show x.val i = 0 from hx i hi, map_zero]

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientTruncate_equivariant (s : Finset ι) (g : G) (x : C) :
    c0CoefficientTruncate s (c0CoefficientAction α g x) =
      c0CoefficientAction α g (c0CoefficientTruncate s x) := by
  apply Subtype.ext
  apply lp.ext
  funext i
  rw [c0CoefficientTruncate_apply, c0CoefficientAction_apply_coordinate, c0CoefficientAction_apply_coordinate,
    c0CoefficientTruncate_apply]
  by_cases h : i ∈ s <;> simp [h]

variable [TopologicalSpace G] [∀ i, (α i).StronglyContinuous]

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem continuous_c0CoefficientAction_finite {s : Finset ι} (x : C) (hx : x ∈ c0CoefficientStage s) :
    Continuous (fun g => c0CoefficientAction α g x) := by
  rw [c0CoefficientStage_eq_sum x hx]
  have h (i : ι) : Continuous (fun g => c0CoefficientSingle (𝕜 := 𝕜) i (α i g (x.val i))) :=
    (continuous_c0CoefficientSingle i).comp
      (IsometricAction.StronglyContinuous.continuous_orbit (α := α i) (x.val i))
  have he : ∀ g, c0CoefficientAction α g (∑ i ∈ s, c0CoefficientSingle (𝕜 := 𝕜) i (x.val i)) =
      ∑ i ∈ s, c0CoefficientSingle (𝕜 := 𝕜) i (α i g (x.val i)) := by
    intro g
    rw [map_sum]
    simp only [c0CoefficientAction_apply_single]
  exact (continuous_finsetSum s (fun i _ => h i)).congr (fun g => (he g).symm)

instance c0CoefficientAction_stronglyContinuous : (c0CoefficientAction α).StronglyContinuous where
  continuous_orbit x := by
    rw [continuous_iff_continuousAt]
    intro g
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    obtain ⟨y, hy, hDist⟩ := Metric.mem_closure_iff.mp
      (dense_iUnion_c0CoefficientStage (𝕜 := 𝕜) (A := A) x) (ε / 4) (by positivity)
    obtain ⟨s, hs⟩ := mem_iUnion.mp hy
    have hcon := continuous_c0CoefficientAction_finite α y hs
    filter_upwards [Metric.continuousAt_iff'.mp hcon.continuousAt (ε / 2) (half_pos hε)] with k hk
    let γ := c0CoefficientAction α
    have h₁ := dist_triangle (γ k x) (γ k y) (γ g x)
    have h₂ := dist_triangle (γ k y) (γ g y) (γ g x)
    rw [(γ.isometry k).dist_eq] at h₁
    rw [(γ.isometry g).dist_eq] at h₂
    have hDist' : dist y x < ε / 4 := (dist_comm y x) ▸ hDist
    have hk' : dist (γ k y) (γ g y) < ε / 2 := hk
    change dist (γ k x) (γ g x) < ε
    linarith only [h₁, h₂, hDist, hDist', hk']

end Bost.LocallyCompact
