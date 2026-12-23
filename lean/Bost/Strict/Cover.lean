module

public import Bost.Strict.Atlas

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

theorem Patch.exists (x : EFin G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Patch G, P.r ≤ δ ∧ P.coord x < 1/4 := by
  obtain ⟨r,hr,h⟩ := isolated x
  let P : Patch G := ⟨x,min (r/4) δ,by positivity,fun g hg => h g
    (by linarith [min_le_left (r/4) δ])⟩
  refine ⟨P,min_le_right _ _,?_⟩
  change od x x / _ < _
  rw [od_self,zero_div]
  norm_num

theorem cover {K : Set (EFin G)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ps : List (Patch G), (∀ P ∈ ps, P.r ≤ δ) ∧ ∀ x ∈ K, ∃ P ∈ ps, P.coord x < 1/4 := by
  classical
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun p : {P : Patch G // P.r ≤ δ} =>
    {x | p.val.coord x < 1/4}) (fun p => isOpen_lt p.val.continuous_coord continuous_const)
    (by
      intro x _
      obtain ⟨P,hP,e⟩ := Patch.exists x hδ
      exact Set.mem_iUnion.mpr ⟨⟨P,hP⟩,e⟩)
  refine ⟨t.toList.map Subtype.val,?_,?_⟩
  · intro P hp
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
    exact p.property
  · intro x hx
    obtain ⟨p,hp,e⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ⟨p.val,List.mem_map.mpr ⟨p,by simpa using hp,rfl⟩,e⟩

theorem lower_bound (ps : List (Patch G)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ ps, δ ≤ P.r := by
  induction ps with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons P ps ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    exact ⟨min P.r δ,lt_min P.pos hδ,fun Q hQ => (List.mem_cons.mp hQ).elim
      (fun e => e.symm ▸ min_le_left _ _) (fun hq => le_trans (min_le_right _ _) (h Q hq))⟩

def Aligns (ps : List (Patch G)) (K : Set (EFin G)) :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ t, active ps t x → active ps t y →
    ∃ g : G, realign ps t x = g • realign ps t y

theorem exists_aligns {K : Set (EFin G)} (hK : IsCompact K) :
    ∃ ps : List (Patch G), Aligns ps K := by
  obtain ⟨ps,_,hps⟩ := cover hK zero_lt_one
  obtain ⟨δ,hδ,h⟩ := lower_bound ps
  obtain ⟨qs,hq,hqs⟩ := cover hK hδ
  refine ⟨ps++qs,?_⟩
  intro x hx y _ t h1 h2
  obtain ⟨P,hP,e⟩ := hqs x hx
  have he := abs_le.mp (active_coord h1 h2 P (List.mem_append.mpr (Or.inr hP)))
  have hx' : od x P.c < P.r / 4 := by
    have := (div_lt_iff₀ P.pos).mp e
    linarith
  have hy' : od y P.c < P.r / 2 := by
    have := (div_lt_iff₀ P.pos).mp (show P.coord y < 1/2 by linarith)
    linarith
  obtain ⟨a,ha⟩ := od_lt hx'
  obtain ⟨b,hb⟩ := od_lt hy'
  refine ⟨a*b⁻¹,align_prefix ps qs h1 h2 _ (fun R hr => ?_) (hps x hx)⟩
  have e' := dist1_triangle x (a • P.c) ((a*b⁻¹) • y)
  rw [mul_smul,dist1_smul,← dist1_smul b P.c (b⁻¹ • y),smul_inv_smul,dist1_comm (b • P.c)] at e'
  rw [mul_smul]
  linarith [hq P hP,h R hr]

end Bost.Strict
