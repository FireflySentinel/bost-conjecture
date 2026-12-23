module

public import Bost.Majorant

@[expose] public section

noncomputable section
open Filter Topology
open scoped Matrix.Norms.Operator Pointwise ENNReal
namespace Bost

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrixEquiv_cut (D : Finset G) (p : Mat 𝕜 G ι) :
    Ell1.matrixEquiv G 𝕜 ι (cutMat D p) = Ell1.trunc D (Ell1.matrixEquiv G 𝕜 ι p) := by
  classical
  ext g i j
  by_cases hg : g ∈ D <;> simp [cutMat, Ell1.trunc_apply,hg]

theorem compact_trunc {P : Set (Mat 𝕜 G ι)} (hP : IsCompact P)
    (hi : ∀ p ∈ P, p * p = p) (D₀ : Finset G) :
    ∃ D : Finset G, D₀ ⊆ D ∧ (∀ p ∈ P, Ready D p) ∧
      ∀ p ∈ P, let r := Ell1.matrixEquiv G 𝕜 ι (cutMat D p)
               ‖r - r*r‖ < 1 / 16 := by
  classical
  let F := Ell1.matrixEquiv G 𝕜 ι
  have hc : Continuous F := Ell1.continuous_matrixEquiv
  let U (x p : Mat 𝕜 G ι) := let q := x + p
    4 * ‖q - q*q‖ < 1 ∧
    4 * (‖idemFix q - p‖ * (1 + 2 * ‖p‖ + ‖idemFix q - p‖)) < 1 ∧
    ‖F q - F q * F q‖ < 1 / 16
  have he : ∀ᶠ x in 𝓝 0, ∀ p ∈ P, U x p := by
    apply hP.eventually_forall_of_forall_eventually
    intro p hp
    let f := fun z : Mat 𝕜 G ι × Mat 𝕜 G ι => z.1 + z.2
    have hf : Continuous f := continuous_fst.add continuous_snd
    have hd : 4 * ‖f (0,p) - f (0,p) * f (0,p)‖ < 1 := by simp [f,hi p hp]
    have hq : ContinuousAt (fun z => idemFix (f z) - z.2) (0,p) :=
      ((continuousAt_idemFix hd).comp hf.continuousAt).sub continuousAt_snd
    apply Eventually.and
    · exact ((continuous_const.mul (hf.sub (hf.mul hf)).norm).continuousAt).eventually
        (gt_mem_nhds hd)
    apply Eventually.and
    · have hu : ContinuousAt (fun z => 4 * (‖idemFix (f z) - z.2‖ *
          (1 + 2 * ‖z.2‖ + ‖idemFix (f z) - z.2‖))) (0,p) :=
        continuousAt_const.mul (hq.norm.mul
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_snd.norm)).add hq.norm))
      exact hu.eventually (gt_mem_nhds (by simp [f,idemFix_of_idem (hi p hp)]))
    · have hv := hc.comp hf
      exact (hv.sub (hv.mul hv)).norm.continuousAt.eventually
        (gt_mem_nhds (by norm_num [f,← map_mul,hi p hp]))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨D,hD⟩ := Ell1.exists_trunc_uniform (hP.image hc) hδ
  let K := D ∪ D₀
  have hu (p) (hp : p ∈ P) : U (cutMat K p - p) p := by
    apply hball _ p hp
    rw [Metric.mem_ball,dist_zero_right,norm_sub_rev]
    have hlt := hD K Finset.subset_union_left (F p) ⟨p,hp,rfl⟩
    rw [← matrixEquiv_cut, ← map_sub] at hlt
    exact lt_of_le_of_lt (by simpa [F] using Ell1.norm_matrixEquiv_symm_le (F (p - cutMat K p))) hlt
  simp only [U,sub_add_cancel] at hu
  exact ⟨K,Finset.subset_union_right, fun p hp => ⟨(hu p hp).1,(hu p hp).2.1⟩,
    fun p hp => (hu p hp).2.2⟩

structure Good (H : Subgroup G) (A : H → ℝ≥0∞) (p : Mat 𝕜 G ι) : Prop where
  idem : p * p = p
  supp : ∀ g, g ∉ H → Ell1.matrixEquiv G 𝕜 ι p g = 0
  dom : ∀ g : H, ‖Ell1.matrixEquiv G 𝕜 ι p g‖ₑ ≤ A g

variable {H : Subgroup G} {A : H → ℝ≥0∞} {p : Mat 𝕜 G ι} {q : Mat 𝕜 G κ}

theorem matrixEquiv_blocks (p : Mat 𝕜 G ι) (q : Mat 𝕜 G κ) (g : G) :
    Ell1.matrixEquiv G 𝕜 (ι ⊕ κ) (Matrix.fromBlocks p 0 0 q) g =
    Matrix.fromBlocks (Ell1.matrixEquiv G 𝕜 ι p g) 0 0 (Ell1.matrixEquiv G 𝕜 κ q g) := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> rfl

theorem Good.blocks (h : Good H A (Matrix.fromBlocks p 0 0 q)) :
    Good H A p ∧ Good H A q := by
  have hi := h.idem
  rw [Matrix.fromBlocks_multiply] at hi
  have hd (g : H) := h.dom g
  simp only [matrixEquiv_blocks] at hd
  have hs (g : G) (hg : g ∉ H) := h.supp g hg
  simp only [matrixEquiv_blocks] at hs
  constructor
  · constructor
    · simpa using congrArg Matrix.toBlocks₁₁ hi
    · intro g hg
      exact congrArg Matrix.toBlocks₁₁ (hs g hg)
    · intro g
      refine le_trans ?_ (hd g)
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (diag_norm_le _ _).1
  · constructor
    · simpa using congrArg Matrix.toBlocks₂₂ hi
    · intro g hg
      exact congrArg Matrix.toBlocks₂₂ (hs g hg)
    · intro g
      refine le_trans ?_ (hd g)
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (diag_norm_le _ _).2

theorem Good.ofSubgroup (h : Good H A p) :
    ∃ r : Ell1 H (Matrix ι ι 𝕜), Ell1.ofSubgroup _ H r = Ell1.matrixEquiv G 𝕜 ι p ∧
      r * r = r ∧ ∀ g, ‖r g‖ₑ ≤ A g := by
  obtain ⟨r,hr⟩ := Ell1.exists_ofSubgroup_eq H _ h.supp
  refine ⟨r,hr,?_,?_⟩
  · apply Ell1.mapDomain_injective H.subtype H.subtype_injective
    rw [map_mul,show Ell1.mapDomain _ H.subtype H.subtype_injective r = _ from hr,
      ← map_mul, h.idem]
  · intro g
    have hg := h.dom g
    rw [← hr] at hg
    exact (Ell1.mapDomain_apply H.subtype H.subtype_injective r g) ▸ hg

private theorem finite_support_defect {J R : Type*} [Group J] [NormedRing R] [CompleteSpace R]
    [DecidableEq J] {x : Ell1 J R} {D : Finset J} (h : ∀ g ∉ D, x g = 0) :
    ∀ g ∉ D ∪ D * D, x g = 0 ∧ (x - x * x) g = 0 := by
  intro g hg
  have hg₀ := h g (fun he => hg (Finset.mem_union_left _ he))
  refine ⟨hg₀,?_⟩
  rw [Ell1.sub_apply,hg₀,Ell1.mul_apply,zero_sub,neg_eq_zero,← tsum_zero (β := J) (α := R)]
  apply tsum_congr
  intro k
  by_cases hk : k ∈ D
  · rw [h (k⁻¹ * g) (by
      intro hh
      apply hg
      apply Finset.mem_union_right
      simpa using Finset.mul_mem_mul hk hh), mul_zero]
  · rw [h k hk,zero_mul]

theorem exists_good_approx {P : Set (Mat 𝕜 G ι)} (hP : IsCompact P)
    (hi : ∀ p ∈ P, p * p = p) (D₀ : Finset G) :
    ∃ D : Finset G, D₀ ⊆ D ∧ (∀ p ∈ P, Ready D p) ∧
      ∃ (H : Subgroup G) (L : WordLen H) (a M : ℝ), 0 < a ∧ ∃ A : H → ℝ≥0∞,
        (∑' g, A g * ENNReal.ofReal (L.weight a g)) ≤ ENNReal.ofReal M ∧
        ∀ p ∈ P, Good H A (approxMat D p) := by
  classical
  obtain ⟨D,hD,hr,hd⟩ := compact_trunc hP hi D₀
  let H := Subgroup.closure (D : Set G)
  have : Group.FG H := Group.closure_finset_fg D
  obtain ⟨L⟩ := exists_wordLen H
  let F := Ell1.matrixEquiv G 𝕜 ι
  let f := Ell1.ofSubgroup (Matrix ι ι 𝕜) H
  have hf : Isometry f := Ell1.isometry_mapDomain _ _
  let Q := f ⁻¹' ((F ∘ cutMat D) '' P)
  have hQ : IsCompact Q := hf.isClosedEmbedding.isProperMap.isCompact_preimage
    (hP.image (Ell1.continuous_matrixEquiv.comp (continuous_cutMat D)))
  have hδ : ∀ r ∈ Q, ‖r - r*r‖ < 1 / 16 := by
    rintro r ⟨p,hp,he⟩
    change F (cutMat D p) = f r at he
    have h : ‖F (cutMat D p) - F (cutMat D p)*F (cutMat D p)‖ < 1 / 16 := hd p hp
    rwa [he,← map_mul,← map_sub,show ‖f (r - r*r)‖ = ‖r - r*r‖ from Ell1.norm_mapDomain _ _ _] at h
  let D' := (D.finite_toSet.preimage H.subtype_injective.injOn).toFinset
  have hs (r) (hr : r ∈ Q) : ∀ g ∉ D', r g = 0 := by
    obtain ⟨p,hp,he⟩ := hr
    intro g hg
    have hg' : H.subtype g ∉ D := by simpa [D'] using hg
    change F (cutMat D p) = f r at he
    rw [← Ell1.mapDomain_apply H.subtype H.subtype_injective r g,← show F (cutMat D p) =
      Ell1.mapDomain _ H.subtype H.subtype_injective r from he]
    exact (congrArg (fun x : Ell1 G (Matrix ι ι 𝕜) => x (H.subtype g))
      (matrixEquiv_cut D p)).trans (Ell1.trunc_apply_of_notMem hg' _)
  obtain ⟨a,M,ha,A,hA,hb⟩ := Dom.compact_weight L hQ (D' ∪ D' * D')
    (fun r h => finite_support_defect (hs r h)) hδ
  refine ⟨D,hD,hr,H,L,a,M,ha,A,hA,?_⟩
  intro p hp
  obtain ⟨r,he⟩ := Ell1.exists_ofSubgroup_eq H (F (cutMat D p)) (by
    intro g hg
    change Ell1.matrixEquiv G 𝕜 ι _ _ = 0
    rw [matrixEquiv_cut]
    exact Ell1.trunc_apply_of_notMem (fun he => hg (Subgroup.subset_closure he)) _)
  have hrQ : r ∈ Q := ⟨p,hp,he.symm⟩
  have he' : F (approxMat D p) = f (idemFix r) := by
    change f r = F (cutMat D p) at he
    calc F (approxMat D p) = idemFix (F (cutMat D p)) :=
            map_idemFix F.toRingHom.toNonUnitalRingHom Ell1.continuous_matrixEquiv (hr p hp).small
      _ = idemFix (f r) := congrArg idemFix he.symm
      _ = f (idemFix r) := (map_idemFix f.toNonUnitalRingHom hf.continuous
        (by linarith [hδ r hrQ] : 4 * ‖r - r*r‖ < 1)).symm
  refine ⟨(hr p hp).idem, (Ell1.mem_range_ofSubgroup_iff H _).mp ⟨idemFix r,he'.symm⟩,?_⟩
  intro g
  change ‖F (approxMat D p) (H.subtype g)‖ₑ ≤ A g
  rw [he', show f (idemFix r) (H.subtype g) = idemFix r g from Ell1.mapDomain_apply _ _ _ _]
  exact hb r hrQ g
end Bost
