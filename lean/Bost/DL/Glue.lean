import Bost.DL.Nerve

/-! # Topology of the realization on the proper classifying space -/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


namespace Chain

variable (J : Chain G ι)

abbrev Pieces (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  Σ J : Chain G ι, (J.face (𝕜 := 𝕜)) × J.times

def glue (x : Pieces 𝕜 G ι) : ProperBar 𝕜 G ι := x.1.assemble x.2

theorem glue_surj : Function.Surjective (glue (𝕜 := 𝕜) (G := G) (ι := ι)) :=
  fun x => ⟨⟨vertices x,sectionAt x⟩,assemble_sectionAt x⟩

theorem closed_assemble : IsClosedMap (J.assemble (𝕜 := 𝕜)) := by
  let : T2Space (EFin G) := inferInstanceAs (T2Space {f : G → ℝ //
    (∀ g, 0 ≤ f g) ∧ f.support.Finite ∧ ∑ᶠ g, f g = 1})
  apply IsProperMap.isClosedMap
  apply isProperMap_of_comp_of_t2 J.continuous_assemble forget.continuous
  exact (J.closed_face.isClosedEmbedding_subtypeVal.isProperMap).comp isProperMap_fst_of_compactSpace

theorem locallyFinite_face : LocallyFinite (face (𝕜 := 𝕜) (G := G) (ι := ι)) := by
  intro x
  obtain ⟨U,hU,hf⟩ := locallyFinite_chart x
  refine ⟨U,hU,(hf.powerset.preimage (Subtype.val_injective.injOn)).subset ?_⟩
  rintro J ⟨y,hy,hyU⟩
  exact fun D hD => ⟨y,Set.mem_iInter.mp hy ⟨D,hD⟩,hyU⟩

theorem closed_glue : IsClosedMap (glue (𝕜 := 𝕜) (G := G) (ι := ι)) := by
  intro C hC
  have h : glue '' C = ⋃ J : Chain G ι, J.assemble '' ((fun x => (⟨J,x⟩ : Pieces 𝕜 G ι)) ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨⟨J,y⟩,hy,rfl⟩
      exact Set.mem_iUnion.mpr ⟨J,y,hy,rfl⟩
    · intro hx
      obtain ⟨J,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨J,y⟩,hy,rfl⟩
  rw [h]
  apply LocallyFinite.isClosed_iUnion _ (fun J => J.closed_assemble _ (hC.preimage continuous_sigmaMk))
  refine (locallyFinite_face.preimage_continuous forget.continuous).subset ?_
  rintro J _ ⟨y,_,rfl⟩
  exact y.1.2

theorem quotient_glue :
    Topology.IsQuotientMap (glue (𝕜 := 𝕜) (G := G) (ι := ι)) :=
  closed_glue.isQuotientMap
    (continuous_sigma_iff.mpr fun J => J.continuous_assemble) glue_surj

def Realization (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  Quotient (Setoid.ker (glue (𝕜 := 𝕜) (G := G) (ι := ι)))

instance : TopologicalSpace (Realization 𝕜 G ι) := by unfold Realization; infer_instance

def homeo : Realization 𝕜 G ι ≃ₜ ProperBar 𝕜 G ι :=
  Topology.IsQuotientMap.homeomorph (f := (⟨glue,quotient_glue.continuous⟩ :
    C(Pieces 𝕜 G ι,ProperBar 𝕜 G ι))) quotient_glue

end Chain
end Bost.DL
