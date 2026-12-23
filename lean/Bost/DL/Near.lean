module

public import Bost.DL.Selection

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

open scoped Matrix.Norms.Operator

def span (s : Set (Arrow G ι)) : Diagram G ι where
  arrows := {a | ∀ D : Diagram G ι, s ⊆ D.arrows → a ∈ D.arrows}
  id i D _ := D.id i
  inv _ _ _ e D h := D.inv _ _ _ (e D h)
  comp _ _ _ _ _ e e' D h := D.comp _ _ _ _ _ (e D h) (e' D h)

theorem diagram_finite (l : ι → EFin G) : (diagram G l).arrows.Finite := by
  choose k hk using fun i => (l i).exists_pos
  let S := (⋃ j, (l j).1.support)
  have hs : S.Finite := Set.finite_iUnion fun j => (l j).finite_supp
  let F : Set (ι × G × ι) := Set.univ ×ˢ (((Set.range k) ×ˢ S).image fun p => p.1 * p.2⁻¹) ×ˢ Set.univ
  have hf : F.Finite :=
    Set.finite_univ.prod ((((Set.finite_range k).prod hs).image _).prod Set.finite_univ)
  apply hf.subset
  rintro ⟨i,g,j⟩ h
  change l i = g • l j at h
  have hn : (l j).1 (g⁻¹ * k i) ≠ 0 := by
    have hp := hk i
    rw [h,EFin.smul_apply] at hp
    exact hp.ne'
  refine ⟨trivial, ⟨(k i, g⁻¹ * k i),⟨⟨i,rfl⟩,Set.mem_iUnion.mpr ⟨j,hn⟩⟩,?_⟩,trivial⟩
  simp

abbrev Mat (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) :=
  Matrix ι ι (Ell1 G 𝕜)
abbrev Mats (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) :=
  Mat 𝕜 G ι × Mat 𝕜 G ι

def zeroAt (a : Arrow G ι) : Set (Mats 𝕜 G ι) :=
  {x | x.1 a.1 a.2.2 a.2.1 = 0 ∧ x.2 a.1 a.2.2 a.2.1 = 0}

omit [Fintype ι] in
theorem zeroAt_convex (a : Arrow G ι) : Convex ℝ (zeroAt a : Set (Mats 𝕜 G ι)) := by
  intro x hx y hy s t _ _ _
  simp only [zeroAt,Set.mem_ofPred_eq] at *
  simp [hx.1,hx.2,hy.1,hy.2]

omit [Fintype ι] in
theorem zeroAt_closed (a : Arrow G ι) : IsClosed (zeroAt a : Set (Mats 𝕜 G ι)) :=
  (isClosed_eq ((Ell1.continuous_eval _).comp (continuous_fst.matrix_elem _ _)) continuous_const).inter
   (isClosed_eq ((Ell1.continuous_eval _).comp (continuous_snd.matrix_elem _ _)) continuous_const)

def Small (p q : Mat 𝕜 G ι) : Prop := 4 * (‖q-p‖ * (1+2*‖p‖+‖q-p‖)) < 1

theorem radius_mono {u v w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (h : u ≤ v)
    (hv : 4*(v*(1+2*w+v)) < 1) : 4*(u*(1+2*w+u)) < 1 := by
  have := hu.trans h
  exact lt_of_le_of_lt (by gcongr) hv

theorem small_convex (p : Mat 𝕜 G ι) : Convex ℝ {q | Small p q} := by
  intro x hx y hy r s hr hs he
  have h1 : ‖r • x + s • y - p‖ ≤ max ‖x-p‖ ‖y-p‖ := by
    have hh := congrArg (fun a : ℝ => a • p) he
    simp only [add_smul,one_smul] at hh
    rw [show r • x + s • y - p = r • (x-p) + s • (y-p) by
      rw [smul_sub,smul_sub]; nth_rw 1 [← hh]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hs))
    rw [← add_mul,he,one_mul]
  simp only [Set.mem_ofPred_eq,Small] at *
  rcases max_choice ‖x-p‖ ‖y-p‖ with h|h
  · rw [h] at h1
    exact radius_mono (norm_nonneg _) (norm_nonneg p) h1 hx
  · rw [h] at h1
    exact radius_mono (norm_nonneg _) (norm_nonneg p) h1 hy

theorem near_self {V : Type*} [TopologicalSpace V] {p : V → Mat 𝕜 G ι}
    (hp : Continuous p) (z : V) : ∀ᶠ y in 𝓝 z, Small (p y) (p z) :=
  (isOpen_lt (by fun_prop : Continuous fun y => 4 * (‖p z - p y‖ *
    (1+2*‖p y‖+‖p z-p y‖))) continuous_const).mem_nhds (by simp)

end Bost.DL
