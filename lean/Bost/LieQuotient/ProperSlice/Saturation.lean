module

public import Bost.LieQuotient.ProperSlice.LocalReduction

@[expose] public noncomputable section

open Set Filter Topology

namespace Bost.LieQuotient

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

omit [IsTopologicalGroup G] in
private theorem isOpenMap_smul_openSubtype (W : Set X) (hW : IsOpen W) :
    IsOpenMap (fun p : G × W => p.1 • (p.2:X)) := by
  intro T hT
  have he : ((fun p : G × W => p.1 • (p.2:X)) '' T) =
    ⋃ g : G, (fun y : X => g • y) '' (Subtype.val '' ((fun y : W => (g,y)) ⁻¹' T)) := by
    ext z
    constructor
    · rintro ⟨⟨g,w⟩,hw,rfl⟩
      exact mem_iUnion.mpr ⟨g,w,⟨w,hw,rfl⟩,rfl⟩
    · intro hz
      obtain ⟨g,y,⟨w,hw,rfl⟩,rfl⟩ := mem_iUnion.mp hz
      exact ⟨(g,w),hw,rfl⟩
  rw [he]
  exact isOpen_iUnion fun g => isOpenMap_smul g _ (hW.isOpenEmbedding_subtypeVal.isOpenMap _
    (hT.preimage (continuous_const.prodMk continuous_id)))


theorem ProperSliceAt.nonempty_of_local {x : X} (K : Subgroup G) (hK : IsCompact (K : Set G))
    (W : Set X) (hW : IsOpen W) (hx : x ∈ W) (F : W → G ⧸ K)
    (hF : Continuous F)
    (heq : ∀ (g : G) (y : W) (hgy : g • (y:X) ∈ W),
      F ⟨g • (y:X),hgy⟩ = g • F y) : Nonempty (ProperSliceAt (G:=G) x) := by
  let a (p : G × W) : X := p.1 • (p.2:X)
  let U := Set.range a
  have hU : IsOpen U := by
    change IsOpen (Set.range a)
    rw [← image_univ]
    exact isOpenMap_smul_openSubtype W hW _ isOpen_univ
  have hxU : x ∈ U := ⟨(1,⟨x,hx⟩),one_smul G x⟩
  have hInv (g : G) (y : X) (hy : y∈U) : g • y ∈ U := by
    obtain ⟨p,rfl⟩ := hy
    exact ⟨(g*p.1,p.2),mul_smul _ _ _⟩
  let val (p : G × W) : G ⧸ K := p.1 • F p.2
  have hval (p q : G × W) (hpq : a p=a q) : val p=val q := by
    have hw : (q.1⁻¹*p.1) • (p.2:X)=q.2 := by
      rw [mul_smul,show p.1 • (p.2:X)=q.1 • (q.2:X) from hpq,inv_smul_smul]
    have h := heq (q.1⁻¹*p.1) p.2 (hw.symm ▸ q.2.property)
    have h' : F q.2 = (q.1⁻¹*p.1) • F p.2 := by
      rw [← h]
      congr 1
      exact Subtype.ext hw.symm
    change p.1 • F p.2=q.1 • F q.2
    rw [h',← mul_smul,mul_inv_cancel_left]
  let source (p : G × W) : U := ⟨a p,⟨p,rfl⟩⟩
  let pick (y : U) : G × W := Classical.choose y.property
  have hpick (y : U) : a (pick y)=y := Classical.choose_spec y.property
  let f (y : U) : G ⧸ K := val (pick y)
  have hf (p : G × W) : f (source p)=val p :=
    hval (pick (source p)) p (hpick (source p))
  have hsource : IsQuotientMap source := by
    have ho : IsOpenMap source := (isOpenMap_smul_openSubtype W hW).subtype_mk _
    have hc : Continuous source := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    exact ho.isQuotientMap hc fun y => ⟨pick y,Subtype.ext (hpick y)⟩
  have hcont : Continuous val := continuous_fst.smul (hF.comp continuous_snd)
  refine ⟨⟨K,hK,U,hU,hxU,hInv,f,hsource.continuous_iff.mpr ?_,?_⟩⟩
  · rw [show f ∘ source=val from funext hf]
    exact hcont
  · intro g y hy
    let p := pick ⟨y,hy⟩
    have h₁ : source p=⟨y,hy⟩ := Subtype.ext (hpick ⟨y,hy⟩)
    have h₂ : source (g*p.1,p.2)=⟨g • y,hInv g y hy⟩ := by
      apply Subtype.ext
      change (g*p.1) • (p.2:X)=g • y
      rw [mul_smul,show p.1 • (p.2:X)=y from hpick ⟨y,hy⟩]
    rw [← h₁,← h₂,hf,hf]
    exact mul_smul _ _ _

end Bost.LieQuotient
