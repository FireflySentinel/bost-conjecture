module

public import Bost.KK.ScalarIndex.BaseProjectionPath
public import Bost.KK.ScalarIndex.NormalizedClasses
public import Bost.KTheory.StableNull
public import Bost.Finite.Classes
public import Bost.Analytic.NonUnitalComparison

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Bost.TopK Bost.Spec Bost.Finite Bost.KTheory WithLp
open scoped Classical unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B]
  [StarModule ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
  [Fact (IsCStar ℂ B)] [SeparableSpace B]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "U" => BanachUnitization ℂ B
local notation "q" => (scalarQuotient ℂ : BanachUnitization ℂ B →A[ℂ] ℂ)

private theorem normalizedProjectionKK_eq {P Q : Proj U ι}
    (hP : onProj q P=reference ℂ ι) (hQ : onProj q Q=reference ℂ ι) (h : P=Q) :
    normalizedProjectionKK (G := G) B P hP=normalizedProjectionKK B Q hQ := by
  subst Q
  rfl

private theorem normalizedProjectionKK_pad (P : Proj U ι) (hP : onProj q P=reference ℂ ι)
    (h : onProj q (blockSum P (reference U κ))=reference ℂ (ι⊕κ)) :
    normalizedProjectionKK (G := G) B (blockSum P (reference U κ)) h=normalizedProjectionKK B P hP := by
  rw [normalizedProjectionKK_block B P (reference U κ) hP (onProj_ref q) h,
    normalizedProjectionKK_ref,add_zero]

theorem normalizedProjectionKK_stablyNull (P : Proj U ι) (hP : onProj q P=reference ℂ ι)
    (h : StablyNull (constCube ℂ P)) : normalizedProjectionKK (G := G) B P hP=0 := by
  obtain ⟨n,⟨H⟩⟩ := h
  let a : axis ℂ 0 0 → I := fun i => Fin.elim0 i
  let p : I → Proj U (ι ⊕ Fin n) := fun t => H (t,a)
  have hp : Continuous p := H.continuous.comp (continuous_id.prodMk continuous_const)
  let s : ℂ →A[ℂ] BanachUnitization ℂ B := scalarSection ℂ
  have hs : (q).comp s = ContinuousAlgHom.id ℂ ℂ := scalarQuotient_section ℂ
  let r := fun t => (normalizeProj q s hs (p t)).val
  have hr (t : I) : onProj q (r t)=reference ℂ _ := (normalizeProj q s hs (p t)).property
  have hc : Continuous r := continuous_subtype_val.comp ((continuous_normalizeProj q s hs).comp hp)
  have hc' (i j : ((ι ⊕ Fin n) ⊕ (ι ⊕ Fin n)) ⊕ ((ι ⊕ Fin n) ⊕ (ι ⊕ Fin n))) :
      Continuous (fun t => (ofLp ((r t).val i j)).snd) :=
    (unitizationCoordinates (𝕜 := ℂ) B).continuous.snd.comp ((hc.subtype_val.matrix_elem i j))
  have h0 : p 0=blockSum P (reference U (Fin n)) := H.apply_zero a
  have h1 : p 1=reference U (ι ⊕ Fin n) := H.apply_one a
  have hpad : onProj q (blockSum P (reference U (Fin n)))=reference ℂ (ι ⊕ Fin n) := by
    rw [onBlockSum,hP,onProj_ref,blockSum_ref]
  have hr₀ : r 0 = blockSum (blockSum P (reference U (Fin n))) (reference U (ι ⊕ Fin n)) := by
    change (normalizeProj q s hs (p 0)).val= _
    rw [h0]
    exact normalizeProj_of_normalized q s hs ⟨_,hpad⟩
  have hr₁ : r 1 = reference U ((ι ⊕ Fin n) ⊕ (ι ⊕ Fin n)) := by
    change (normalizeProj q s hs (p 1)).val= _
    exact (congrArg (fun p => (normalizeProj q s hs p).val) h1).trans
      (congrArg Subtype.val (normalizeProj_ref q s hs))
  have hh := normalizedProjectionKK_path (G := G) B r hr hc'
  have hzero := (normalizedProjectionKK_eq (G := G) B (hr 1) (onProj_ref q) hr₁).trans
    (normalizedProjectionKK_ref B (onProj_ref q))
  have hn : onProj q (blockSum (blockSum P (reference U (Fin n))) (reference U (ι ⊕ Fin n))) = reference ℂ _ := by
    rw [onBlockSum,hpad,onProj_ref,blockSum_ref]
  have hl := (normalizedProjectionKK_eq (G := G) B (hr 0) hn hr₀).trans
    ((normalizedProjectionKK_pad B _ hpad hn).trans (normalizedProjectionKK_pad B P hP hpad))
  exact hl.symm.trans (hh.trans hzero)

end Bost.KK.ScalarIndex
