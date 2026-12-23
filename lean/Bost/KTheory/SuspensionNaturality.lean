module

public import Bost.KTheory.Suspension
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public section

noncomputable section
open scoped Classical unitInterval ZeroAtInfty Topology
open Set Filter
open Bost.Analytic Bost.TopK Bost.Spec
open Bost.LocallyCompact.CellBoundary

namespace Bost.KTheory

variable {𝕜 : Type} [RCLike 𝕜]
  {A D : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
  (f : A →ₙₐ[𝕜] D) (hf : Continuous f) (n : ℕ)

local notation "U" => cubeInterior (Fin n)
local notation "O" => isOpen_cubeInterior (Fin n)
local notation "SA" => C₀(U,A)
local notation "SD" => C₀(U,D)

def suspensionMap : SA →ₙₐ[𝕜] SD where
  toFun a := ⟨⟨fun x => f (a x), hf.comp a.continuous⟩, by
    have h : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hf.tendsto 0
    exact h.comp a.zero_at_infty'⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero f
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => map_add f _ _
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => map_mul f _ _
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => map_smul f _ _

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] in
theorem continuous_suspensionMap : Continuous (suspensionMap f hf n) := by
  let L : A →L[𝕜] D := ⟨{toFun := f, map_add' := map_add f, map_smul' := map_smul f}, hf⟩
  apply AddMonoidHomClass.continuous_of_bound _ ‖L‖
  intro a
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ‖L‖ * ‖a‖)).mpr
  intro x
  change ‖L (a x)‖ ≤ ‖L‖ * ‖a‖
  exact (L.le_opNorm (a x)).trans
    (mul_le_mul_of_nonneg_left (a.toBCF.norm_coe_le_norm x) (norm_nonneg L))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] in
theorem evaluateInterior_suspensionMap (x : Fin n → I) (a : SA) :
    evaluateInterior (𝕜 := 𝕜) (O) x (suspensionMap f hf n a) =
      f (evaluateInterior (𝕜 := 𝕜) (O) x a) := by
  change extendZeroC0 O (suspensionMap f hf n a) x = f (extendZeroC0 O a x)
  by_cases hx : x ∈ U
  · rw [extendZeroC0_apply_of_mem _ _ _ hx, extendZeroC0_apply_of_mem _ _ _ hx]
    rfl
  · rw [extendZeroC0_apply_of_notMem _ _ _ hx, extendZeroC0_apply_of_notMem _ _ _ hx, map_zero]

local notation "F" => unitizedComparisonContinuous f hf
local notation "FS" => unitizedComparisonContinuous (suspensionMap f hf n)
  (continuous_suspensionMap f hf n)

theorem onCubes_suspensionMap_normalized {ι N : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (BanachUnitization 𝕜 SA) ι N)
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := SA)) p) :
    IsNormalized (scalarQuotient 𝕜 («I» := SD)) (onCubes (FS) p) := by
  intro z
  apply Subtype.ext
  apply Matrix.ext
  intro i k
  exact (unitizedComparison_square (suspensionMap f hf n) ((p z).val i k)).trans
    (congrArg (fun w : Proj 𝕜 ι => w.val i k) (hp z))

theorem ev_suspensionMap {ι N : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (BanachUnitization 𝕜 SA) ι N)
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := SA)) p) :
    ev n (onCubes (FS) p) (onCubes_suspensionMap_normalized f hf n p hp) =
      onCubes (F) (ev n p hp) := by
  apply GenLoop.ext
  intro z
  rw [ev_apply]
  change onProj (cellEvaluation (O) (fun i => z (.inl i)))
    (onProj (FS) (p (fun i => z (.inr i)))) = onProj (F) (ev n p hp z)
  rw [ev_apply]
  apply Subtype.ext
  apply Matrix.ext
  intro i k
  let a := (p (fun i => z (.inr i))).val i k
  let t : Fin n → I := fun i => z (.inl i)
  change cellEvaluation (O) t (FS a) = F (cellEvaluation (O) t a)
  apply WithLp.ofLp_injective 1
  change WithLp.ofLp (unitizedComparison (evaluateInterior (O) t)
    (unitizedComparison (suspensionMap f hf n) a)) =
    WithLp.ofLp (unitizedComparison f (unitizedComparison (evaluateInterior (O) t) a))
  simp only [unitizedComparison_apply]
  exact Unitization.ext rfl (evaluateInterior_suspensionMap f hf n t (WithLp.ofLp a).snd)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem suspensionK_natural (j : ℤ) :
    (suspensionK n j).toAddMonoidHom.comp
      (nonUnitalKComparisonMap (suspensionMap f hf n) (continuous_suspensionMap f hf n) j) =
    (nonUnitalKComparisonMap f hf (j + n)).comp (suspensionK n j).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  obtain ⟨a,p,hp,hx⟩ := relativeK_normalized_family (scalarQuotient 𝕜 («I» := SA))
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) x.val x.property
  let m := max n a
  have hm : a ≤ m := le_max_right _ _
  have hn : n ≤ m := le_max_left _ _
  let q := laterFamily hm p
  have hq := normalized_laterFamily _ hp hm
  have hqx : classAt m q = x.val :=
    (classAt_family m q).trans ((classOf_laterFamily hm p).trans hx)
  obtain ⟨b,hb⟩ := suspS_exists (𝕜 := 𝕜) (j := j) n hn
  have hmapped : classAt m (onCubes (FS) q) =
      (nonUnitalKComparisonMap (suspensionMap f hf n) (continuous_suspensionMap f hf n) j x).val :=
    (map_classAt (FS) m q).symm.trans (congrArg (TopK.map (FS) j) hqx)
  have h₁ := suspensionK_apply n j hb hn (onCubes (FS) q)
    (onCubes_suspensionMap_normalized f hf n q hq) _ hmapped
  have h₂ := suspensionK_apply n j hb hn q hq x hqx
  change (suspensionK n j (nonUnitalKComparisonMap (suspensionMap f hf n)
    (continuous_suspensionMap f hf n) j x)).val = TopK.map (F) (j+n) (suspensionK n j x).val
  rw [h₁,h₂,map_classAt,ev_suspensionMap f hf n q hq]
  rfl

theorem suspensionMap_K_bijective (j : ℤ)
    (h : Function.Bijective (nonUnitalKComparisonMap f hf (j + n))) :
    Function.Bijective
      (nonUnitalKComparisonMap (suspensionMap f hf n) (continuous_suspensionMap f hf n) j) := by
  let sA := suspensionK (𝕜 := 𝕜) (A := A) n j
  let sD := suspensionK (𝕜 := 𝕜) (A := D) n j
  let g := nonUnitalKComparisonMap (suspensionMap f hf n) (continuous_suspensionMap f hf n) j
  have he : sD ∘ g = nonUnitalKComparisonMap f hf (j + n) ∘ sA :=
    funext (fun x => DFunLike.congr_fun (suspensionK_natural f hf n j) x)
  exact ⟨Function.Injective.of_comp (he ▸ h.injective.comp sA.injective),
    fun y => by
      obtain ⟨x,hx⟩ := (he.symm ▸ h.surjective.comp sA.surjective) (sD y)
      exact ⟨x,sD.injective hx⟩⟩

end Bost.KTheory
