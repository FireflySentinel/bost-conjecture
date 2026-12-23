module

public import Bost.LieQuotient.Cartan.Local
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

open Matrix Filter Topology Set

namespace Bost.LieQuotient.Cartan

variable {n : ℕ}

theorem continuous_mulL : Continuous (mulL : Matrix (Fin n) (Fin n) ℝ → Vec n →L[ℝ] Vec n) := by
  have : (mulL : Matrix (Fin n) (Fin n) ℝ → Vec n →L[ℝ] Vec n) =
      ((LinearMap.toContinuousLinearMap :
          (Vec n →ₗ[ℝ] Vec n) ≃ₗ[ℝ] (Vec n →L[ℝ] Vec n)).toLinearMap ∘ₗ
        (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Vec n →ₗ[ℝ] Vec n)).toLinearMap) := rfl
  rw [this]
  exact LinearMap.continuous_of_finiteDimensional _

theorem continuous_act (c : Br n) :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => act p.1 p.2 c := by
  have hA : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n) (mulL p.1) :=
    (ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n)).continuous.comp
      (continuous_mulL.comp continuous_fst)
  have hB : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => mulL p.2 :=
    continuous_mulL.comp continuous_snd
  have h1 : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      ((c.comp (mulL p.2)).flip.comp (mulL p.2)).flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ (Vec n) (Vec n) (Vec n)).continuous.comp
      (((ContinuousLinearMap.flipₗᵢ ℝ (Vec n) (Vec n) (Vec n)).continuous.comp
        (continuous_const.clm_comp hB)).clm_comp hB)
  exact hA.clm_comp h1

theorem continuous_rho (c : Br n) : Continuous fun g : GL (Fin n) ℝ => rho g c :=
  (continuous_act c).comp (Units.continuous_val.prodMk Units.continuous_coe_inv)

theorem isClosed_rho_eq (c : Br n) : IsClosed {g : GL (Fin n) ℝ | rho g c = c} :=
  isClosed_eq (continuous_rho c) continuous_const

theorem continuous_expGL_smul (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun t : ℝ => expGL (t • A) := by
  open scoped Matrix.Norms.Operator in
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  · exact NormedSpace.exp_continuous.comp ((continuous_id.smul continuous_const).neg)

theorem adMat_smul (c : Br n) (t : ℝ) (y : Vec n) : adMat c (t • y) = t • adMat c y := by
  simp only [adMat, map_smul, ContinuousLinearMap.toLinearMap_smul]

theorem component_aut (c : Br n) (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0) :
    connectedComponentIn {g : GL (Fin n) ℝ | rho g c = c} 1 ⊆
        Subgroup.closure {h : GL (Fin n) ℝ | ∃ y : Vec n,
          (h : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (adMat c y)} ∧
      connectedComponentIn {g : GL (Fin n) ℝ | rho g c = c} 1 ∈
        𝓝[{g : GL (Fin n) ℝ | rho g c = c}] 1 := by
  set S := {g : GL (Fin n) ℝ | rho g c = c} with hSdef
  set T := {h : GL (Fin n) ℝ | ∃ y : Vec n,
    (h : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (adMat c y)} with hTdef
  set H := Subgroup.closure T with hHdef
  have hS1 : (1 : GL (Fin n) ℝ) ∈ S := rho_one c
  have hSmul : ∀ g h : GL (Fin n) ℝ, g ∈ S → h ∈ S → g * h ∈ S := by
    intro g h hg hh
    change rho (g * h) c = c
    rw [rho_mul, hh, hg]
  have hSinv : ∀ g : GL (Fin n) ℝ, g ∈ S → g⁻¹ ∈ S := by
    intro g hg
    have : rho g⁻¹ (rho g c) = c := by rw [← rho_mul, inv_mul_cancel, rho_one]
    change rho g⁻¹ c = c
    rwa [hg] at this
  have hTS : T ⊆ S := by
    rintro h ⟨y, hy⟩
    have : h = expGL (adMat c y) := Units.ext hy
    rw [this]
    exact rho_expGL_adMat c hc y
  have hHS : ∀ h ∈ H, h ∈ S := fun h hh =>
    Subgroup.closure_induction (fun x hx => hTS hx) hS1 (fun x y _ _ hx hy => hSmul x y hx hy)
      (fun x _ hx => hSinv x hx) hh
  obtain ⟨U, hU, hUaut⟩ := exists_nhds_aut c hc hK
  set V : Set (GL (Fin n) ℝ) := Units.val ⁻¹' interior U with hVdef
  have hVo : IsOpen V := isOpen_interior.preimage Units.continuous_val
  have hV1 : (1 : GL (Fin n) ℝ) ∈ V := by
    change ((1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈ interior U
    rw [Units.val_one]
    exact mem_interior_iff_mem_nhds.2 hU
  have hVSH : ∀ g ∈ V, g ∈ S → g ∈ H := by
    intro g hg hgS
    obtain ⟨y, hy⟩ := hUaut g (interior_subset hg) hgS
    exact Subgroup.subset_closure ⟨y, hy⟩
  have hpath : ∀ y : Vec n, expGL (adMat c y) ∈ connectedComponentIn S 1 := by
    intro y
    have hP : IsPreconnected (range fun t : ℝ => expGL (t • adMat c y)) :=
      isPreconnected_range (continuous_expGL_smul _)
    refine hP.subset_connectedComponentIn ⟨0, ?_⟩ ?_ ⟨1, by simp only [one_smul]⟩
    · exact Units.ext (by simp only [zero_smul, coe_expGL, NormedSpace.exp_zero, Units.val_one])
    · rintro _ ⟨t, rfl⟩
      change rho (expGL (t • adMat c y)) c = c
      rw [← adMat_smul]
      exact rho_expGL_adMat c hc (t • y)
  refine ⟨fun g hg => ?_, ?_⟩
  · by_contra hgH
    have hCS : connectedComponentIn S 1 ⊆ S := connectedComponentIn_subset _ _
    set u : Set (GL (Fin n) ℝ) := ⋃ h ∈ (H : Set (GL (Fin n) ℝ)), (fun x => h⁻¹ * x) ⁻¹' V
    set v : Set (GL (Fin n) ℝ) := ⋃ s ∈ S \ (H : Set (GL (Fin n) ℝ)), (fun x => s⁻¹ * x) ⁻¹' V
    have hu : IsOpen u := isOpen_biUnion fun h _ => hVo.preimage (continuous_const.mul continuous_id)
    have hv : IsOpen v := isOpen_biUnion fun s _ => hVo.preimage (continuous_const.mul continuous_id)
    have hcover : connectedComponentIn S 1 ⊆ u ∪ v := by
      intro x hx
      by_cases hxH : x ∈ H
      · exact Or.inl (mem_biUnion hxH (by simpa only [mem_preimage, inv_mul_cancel] using hV1))
      · exact Or.inr (mem_biUnion ⟨hCS hx, hxH⟩
          (by simpa only [mem_preimage, inv_mul_cancel] using hV1))
    obtain ⟨x, hxC, hxu, hxv⟩ := isPreconnected_connectedComponentIn u v hu hv hcover
      ⟨1, mem_connectedComponentIn hS1, mem_biUnion H.one_mem
        (by simpa only [mem_preimage, inv_one, one_mul] using hV1)⟩
      ⟨g, hg, mem_biUnion ⟨hCS hg, hgH⟩ (by simpa only [mem_preimage, inv_mul_cancel] using hV1)⟩
    have hxS := hCS hxC
    obtain ⟨h, hh, hhx⟩ := mem_iUnion₂.1 hxu
    obtain ⟨s, ⟨hsS, hsH⟩, hsx⟩ := mem_iUnion₂.1 hxv
    have hxH : x ∈ H := by
      have := hVSH _ hhx (hSmul _ _ (hSinv _ (hHS h hh)) hxS)
      simpa only [mul_inv_cancel_left] using H.mul_mem hh this
    have hsx' := hVSH _ hsx (hSmul _ _ (hSinv _ hsS) hxS)
    have hs : s ∈ H := by
      have := H.mul_mem hxH (H.inv_mem hsx')
      simpa only [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left] using this
    exact hsH hs
  · refine mem_nhdsWithin.2 ⟨V, hVo, hV1, fun g hg => ?_⟩
    obtain ⟨y, hy⟩ := hUaut g (interior_subset hg.1) hg.2
    have : g = expGL (adMat c y) := Units.ext hy
    rw [this]
    exact hpath y

end Bost.LieQuotient.Cartan
