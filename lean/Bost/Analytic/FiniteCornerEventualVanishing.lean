module

public import Bost.Analytic.FiniteCornerK
public import Bost.Analytic.RelativeRepresentatives

@[expose] public section

noncomputable section

open Set Bost.TopK Bost.Spec
open scoped Matrix.Norms.Operator unitInterval Topology.Homotopy

namespace Bost.Analytic

variable {𝕜 : Type} {A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

def cornerEmbedding (S : Subalgebra 𝕜 A) : S →A[𝕜] A :=
  ⟨S.val, continuous_subtype_val⟩

def cornerInclusion {S T : Subalgebra 𝕜 A} (h : S ≤ T) : S →A[𝕜] T :=
  ⟨Subalgebra.inclusion h, continuous_subtype_val.subtype_mk _⟩

private theorem liftCornerHomotopy {ι N : Type} [Fintype ι] [DecidableEq ι] [Finite N]
    (S : Subalgebra 𝕜 A) (p q : Cubes S ι N)
    (H : (onCubes (cornerEmbedding S) p).val.HomotopyRel
      (onCubes (cornerEmbedding S) q).val (Cube.boundary N))
    (hS : ∀ w, (H w).val ∈ S.matrix) : GenLoop.Homotopic p q := by
  let Q (w : I × (N → I)) : Matrix (ι ⊕ ι) (ι ⊕ ι) S :=
    fun i j => ⟨(H w).val i j, hS w i j⟩
  have hQ : Continuous Q := continuous_matrix fun i j =>
    ((continuous_id.matrix_elem i j).comp H.continuous.subtype_val).subtype_mk _
  let f := S.val.toRingHom.mapMatrix (m := ι ⊕ ι)
  have hf : Function.Injective f := fun x y h => Matrix.ext fun i j =>
    Subtype.ext (congrArg (fun m : Matrix _ _ A => m i j) h)
  have hfQ (w : I × (N → I)) : f (Q w) = (H w).val := rfl
  have hI (w : I × (N → I)) : Q w * Q w = Q w := by
    apply hf
    rw [map_mul, hfQ, (H w).property]
  refine post_hom (fun w => ⟨Q w, hI w⟩) (hQ.subtype_mk _) ?_ ?_ ?_
  · intro x
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val (H.apply_zero x)
  · intro x
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val (H.apply_one x)
  · intro t x hx
    apply Subtype.ext
    apply hf
    change (H (t, x)).val = (onProj (cornerEmbedding S) (reference S ι)).val
    rw [onProj_ref]
    exact congrArg Subtype.val ((H.prop' t x hx).trans ((onCubes (cornerEmbedding S) p).property x hx))

variable {Y : Type*} [CompleteSpace A] [BottData 𝕜] [NeZero (BottData.d 𝕜)]

theorem exists_finiteCorner_map_eq_zero
    (S : Finset Y → Subalgebra 𝕜 A) (hS : Monotone S)
    (hClosed : ∀ D, IsClosed (S D : Set A)) (hDense : Dense (⋃ D, (S D : Set A)))
    (j : ℤ) (D₀ : Finset Y) (x : K 𝕜 (S D₀) j)
    (hx : TopK.map (cornerEmbedding (S D₀)) j x = 0) :
    ∃ (D : Finset Y) (hD : D₀ ⊆ D), TopK.map (cornerInclusion (hS hD)) j x = 0 := by
  obtain ⟨a, p, rfl⟩ := exists_family x
  rw [map_classOf] at hx
  obtain ⟨b, hab, hp⟩ := laterFamily_null (onFamily (cornerEmbedding (S D₀)) p) hx
  rw [← onFamily_laterFamily] at hp
  let p' := laterFamily hab p
  let P := onFamily (cornerEmbedding (S D₀)) p'
  let Q : Family 𝕜 A j b := GenLoop.const
  have hP (w : axis 𝕜 j (b + 1) → I) : (P w).val ∈ (S D₀).matrix :=
    fun i k => (p' w).val i k |>.property
  have hQ (w : axis 𝕜 j (b + 1) → I) : (Q w).val ∈ (S D₀).matrix := by
    let q₀ : Family 𝕜 (S D₀) j b := GenLoop.const
    have h : (onCubes (cornerEmbedding (S D₀)) q₀) w = Q w :=
      onProj_ref (cornerEmbedding (S D₀))
    rw [← h]
    exact fun i k => ((q₀ w).val i k).property
  obtain ⟨D, H, hD, hHD⟩ := exists_homotopyInFiniteCorner S hS hClosed hDense P Q hp D₀ hP hQ
  let b₀ := cornerInclusion (hS hD)
  let b₁ := cornerEmbedding (S D)
  let pD := onFamily b₀ p'
  let qD : Family 𝕜 (S D) j b := GenLoop.const
  have h₀ : onCubes b₁ pD = P := GenLoop.ext _ _ (fun w => Subtype.ext (Matrix.ext (fun i k => rfl)))
  have h₁ : onCubes b₁ qD = Q := GenLoop.ext _ _ (fun _ => onProj_ref b₁)
  have hLift : GenLoop.Homotopic pD qD := by
    revert H hHD
    rw [← h₀, ← h₁]
    exact liftCornerHomotopy (S D) pD qD
  refine ⟨D, hD, ?_⟩
  rw [← classOf_laterFamily hab p, map_classOf]
  exact (classOf_hom hLift).trans classOf_const

section EmbeddedStages

open Topology

variable (S : Finset Y → Subalgebra 𝕜 A)
    (E : Finset Y → Type*) [∀ D, NormedRing (E D)] [∀ D, NormedAlgebra 𝕜 (E D)]
    (f : ∀ D, E D →A[𝕜] A) (hf : ∀ D, IsEmbedding (f D))
    (hImage : ∀ D, range (f D) = (S D : Set A))

private def stageCornerEquiv (D : Finset Y) : E D ≃ₐ[𝕜] S D :=
  AlgEquiv.ofBijective ((f D).toAlgHom.codRestrict (S D)
    (fun z => (hImage D).le (mem_range_self z))) ⟨
      fun _ _ h => (hf D).injective (congrArg Subtype.val h),
      fun z => ((hImage D).ge z.property : z.val ∈ range (f D)) |>.imp
        (fun _ hz => Subtype.ext hz)⟩

omit [CompleteSpace A] [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
private theorem continuous_stageCornerEquiv (D : Finset Y) :
    Continuous (stageCornerEquiv S E f hf hImage D) :=
  (f D).continuous.subtype_mk _

omit [CompleteSpace A] [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
private theorem continuous_stageCornerEquiv_symm (D : Finset Y) :
    Continuous (stageCornerEquiv S E f hf hImage D).symm := by
  apply (hf D).continuous_iff.mpr
  convert (continuous_subtype_val : Continuous fun z : S D => (z : A)) using 1
  funext z
  exact congrArg Subtype.val ((stageCornerEquiv S E f hf hImage D).apply_symm_apply z)

include hf hImage in
theorem exists_embedded_stage_map_eq_zero (hS : Monotone S)
    (hClosed : ∀ D, IsClosed (S D : Set A)) (hDense : Dense (⋃ D, (S D : Set A)))
    (j : ℤ) (D₀ : Finset Y) (x : K 𝕜 (E D₀) j) (hx : TopK.map (f D₀) j x = 0) :
    ∃ D, D₀ ⊆ D ∧ ∃ g : E D₀ →A[𝕜] E D, (f D).comp g = f D₀ ∧ TopK.map g j x = 0 := by
  let e (D : Finset Y) : E D →A[𝕜] S D :=
    ⟨(stageCornerEquiv S E f hf hImage D).toAlgHom, continuous_stageCornerEquiv S E f hf hImage D⟩
  let d (D : Finset Y) : S D →A[𝕜] E D :=
    ⟨(stageCornerEquiv S E f hf hImage D).symm.toAlgHom,
      continuous_stageCornerEquiv_symm S E f hf hImage D⟩
  have hcomp (D : Finset Y) : (cornerEmbedding (S D)).comp (e D) = f D :=
    ContinuousAlgHom.ext fun _ => rfl
  have h₀ : TopK.map (cornerEmbedding (S D₀)) j (TopK.map (e D₀) j x) = 0 := by
    rw [← AddMonoidHom.comp_apply, ← TopK.map_comp, hcomp]
    exact hx
  obtain ⟨D, hD, hzero⟩ := exists_finiteCorner_map_eq_zero S hS hClosed hDense j D₀ _ h₀
  let i := cornerInclusion (hS hD)
  let g := (d D).comp (i.comp (e D₀))
  refine ⟨D, hD, g, ContinuousAlgHom.ext (fun z => ?_), ?_⟩
  · exact congrArg Subtype.val ((stageCornerEquiv S E f hf hImage D).apply_symm_apply (i (e D₀ z)))
  · rw [show g = (d D).comp (i.comp (e D₀)) from rfl, TopK.map_comp, AddMonoidHom.comp_apply,
      TopK.map_comp, AddMonoidHom.comp_apply]
    exact (congrArg (TopK.map (d D) j) hzero).trans (map_zero _)

end EmbeddedStages

end Bost.Analytic
