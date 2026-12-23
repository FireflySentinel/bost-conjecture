module

public import Bost.DL.Coend

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

theorem cont_lab (i : ι) : Continuous fun x : Point 𝕜 G X ι => x.1.1 i :=
  (continuous_apply i).comp continuous_subtype_val.fst

theorem closed_chart (D : Diagram G ι) :
    IsClosed (chart D : Set (Point 𝕜 G (EFin G) ι)) := by
  let A := fun t : ι × G × ι => {x : Point 𝕜 G (EFin G) ι |
    x.1.1 t.1 = t.2.1 • x.1.1 t.2.2}
  let B := fun t : ι × G × ι => {x : Point 𝕜 G (EFin G) ι |
    x.1.2.1.1 t.1 t.2.2 t.2.1 = 0 ∧ x.1.2.1.2 t.1 t.2.2 t.2.1 = 0}
  have hA (t) : IsClosed (A t) := by
    let : T2Space (EFin G) := inferInstanceAs (T2Space {f : G → ℝ //
      (∀ g, 0 ≤ f g) ∧ f.support.Finite ∧ ∑ᶠ g, f g = 1})
    exact isClosed_eq (cont_lab _) (EFin.continuous_smul' (cont_lab _) _)
  have hB (t) : IsClosed (B t) := by
    have h : Continuous fun x : Point 𝕜 G (EFin G) ι => x.1.2.1 :=
      continuous_subtype_val.comp continuous_subtype_val.snd
    exact (isClosed_eq ((Ell1.continuous_eval _).comp (h.fst.matrix_elem _ _)) continuous_const).inter
      (isClosed_eq ((Ell1.continuous_eval _).comp (h.snd.matrix_elem _ _)) continuous_const)
  have he : chart D = (⋂ t ∈ D.arrows, A t) ∩ (⋂ t ∈ D.arrowsᶜ, B t) := by
    ext x
    simp only [chart, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    refine and_congr Iff.rfl ?_
    constructor
    · exact fun h t ht => ⟨by by_contra hn; exact ht (h (Or.inl hn)),
        by by_contra hn; exact ht (h (Or.inr hn))⟩
    · intro h t ht
      by_contra hn
      exact ht.elim (fun hm => hm (h t hn).1) (fun hm => hm (h t hn).2)
  rw [he]
  exact (isClosed_biInter fun t _ => hA t).inter (isClosed_biInter fun t _ => hB t)

theorem locallyFinite_chart :
    LocallyFinite (chart (𝕜 := 𝕜) (G := G) (X := EFin G) (ι := ι)) := by
  classical
  intro x
  choose k hk using fun i => (x.1.1 i).exists_pos
  let U := {y : Point 𝕜 G (EFin G) ι | ∀ i j,
    dist1 (y.1.1 j) (x.1.1 j) < (y.1.1 i).1 (k i)}
  have hu : U ∈ 𝓝 x := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact (isOpen_lt (continuous_dist1 (cont_lab j) continuous_const)
      (EFin.continuous_apply' (cont_lab i) (k i))).mem_nhds
        (by change dist1 _ _ < _; rw [dist1_self]; exact hk i)
  let S := (⋃ j, (x.1.1 j).1.support)
  have hs : S.Finite := Set.finite_iUnion fun j => (x.1.1 j).finite_supp
  let F : Set (ι × G × ι) := Set.univ ×ˢ (((Set.range k) ×ˢ S).image fun p => p.1 * p.2⁻¹) ×ˢ Set.univ
  have hf : (F : Set (ι × G × ι)).Finite :=
    Set.finite_univ.prod ((((Set.finite_range k).prod hs).image _).prod Set.finite_univ)
  have hinj : Function.Injective (Diagram.arrows (G := G) (ι := ι)) :=
    fun _ _ h => Diagram.ext h
  refine ⟨U, hu, (hf.powerset.preimage hinj.injOn).subset ?_⟩
  rintro D ⟨y,hy,hyU⟩
  change D.arrows ⊆ F
  rintro ⟨i,g,j⟩ h
  have he : y.1.1 i = g • y.1.1 j := hy.1 h
  have hn : (x.1.1 j).1 (g⁻¹ * k i) ≠ 0 := by
    intro hz
    have hl := hyU i j
    rw [he,EFin.smul_apply] at hl
    have hb := (abs_le.mp (abs_sub_le_dist1 (y.1.1 j) (x.1.1 j) (g⁻¹ * k i))).2
    rw [hz,sub_zero] at hb
    exact hl.not_ge hb
  refine ⟨trivial, ⟨(k i, g⁻¹ * k i),⟨⟨i,rfl⟩,Set.mem_iUnion.mpr ⟨j,hn⟩⟩,?_⟩,trivial⟩
  simp

theorem continuous_represent :
    Continuous (represent (𝕜 := 𝕜) (G := G) (X := EFin G) (ι := ι)) := by
  apply locallyFinite_chart.continuous _ closed_chart continuousOn_chart
  exact Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨diagram G x.1.1,Set.Subset.rfl,x.2⟩

theorem continuous_represent_pt :
    Continuous (represent (𝕜 := 𝕜) (G := G) (X := Pt) (ι := ι)) := by
  let D := diagram G (fun _ : ι => (default : Pt))
  have he : chart D = (Set.univ : Set (Point 𝕜 G Pt ι)) := by
    exact Set.eq_univ_of_forall fun _ =>
      ⟨fun _ _ => Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩
  rw [← continuousOn_univ, ← he]; exact continuousOn_chart D

end Bost.DL
