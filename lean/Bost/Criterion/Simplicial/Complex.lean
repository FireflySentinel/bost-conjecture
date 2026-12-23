module

public import Bost.TopSide.Cocompact

@[expose] public noncomputable section

open Set Topology Filter
open scoped Classical

namespace Bost.Simplicial

universe v u

structure Ambient (G : Type v) (V : Type) [Group G] [MulAction G V] where
  faces : Set (Finset V)
  nonempty_face : ∀ s ∈ faces, s.Nonempty
  down : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces
  smul_face : ∀ g : G, ∀ s ∈ faces, s.image (g • ·) ∈ faces
  fixes : ∀ s ∈ faces, ∀ g : G, s.image (g • ·) = s → ∀ v ∈ s, g • v = v
  finite_star : ∀ v : V, {s | s ∈ faces ∧ v ∈ s}.Finite

structure Complex (G : Type v) (V : Type) [Group G] [MulAction G V] extends Ambient G V where
  finite_orbits : ∃ F : Finset (Finset V), ∀ s ∈ faces, ∃ g : G, ∃ t ∈ F, s = t.image (g • ·)

variable {G : Type v} {V : Type} [Group G] [MulAction G V]

theorem image_smul_smul (g h : G) (s : Finset V) :
    (s.image (h • ·)).image (g • ·) = s.image ((g * h) • ·) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun x _ => (mul_smul g h x).symm

theorem image_one_smul (s : Finset V) : s.image ((1 : G) • ·) = s := by
  simp only [one_smul,Finset.image_id']

theorem image_inv_smul_smul (g : G) (s : Finset V) :
    (s.image (g • ·)).image (g⁻¹ • ·) = s := by
  rw [image_smul_smul,inv_mul_cancel,image_one_smul]

theorem card_image_smul (g : G) (s : Finset V) : (s.image (g • ·)).card = s.card :=
  Finset.card_image_of_injective s (MulAction.injective g)

theorem Ambient.ext_faces {K L : Ambient G V} (h : K.faces = L.faces) : K = L := by
  cases K
  cases L
  congr

namespace Ambient

variable (K : Ambient G V)

def points : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∃ s ∈ K.faces, (∀ v ∉ s, x v = 0) ∧ ∑ v ∈ s, x v = 1}

abbrev Space : Type := K.points

def translatePoint (g : G) (x : K.Space) : K.Space := by
  refine ⟨fun v => x.val (g⁻¹ • v),fun v => x.prop.1 _,?_⟩
  obtain ⟨s,hs,ho,hsum⟩ := x.prop.2
  refine ⟨s.image (g • ·),K.smul_face g s hs,fun v hv => ho _ fun h => hv ?_,?_⟩
  · exact Finset.mem_image.mpr ⟨_,h,smul_inv_smul g v⟩
  · rw [Finset.sum_image fun a _ b _ h => MulAction.injective g h]
    simpa only [inv_smul_smul] using hsum

instance : MulAction G K.Space where
  smul := K.translatePoint
  one_smul x := Subtype.ext (funext fun v => by
    change x.val ((1 : G)⁻¹ • v) = x.val v
    rw [inv_one,one_smul])
  mul_smul g h x := Subtype.ext (funext fun v => by
    change x.val ((g * h)⁻¹ • v) = x.val (h⁻¹ • g⁻¹ • v)
    rw [mul_inv_rev,mul_smul])

theorem smul_val (g : G) (x : K.Space) (v : V) : (g • x).val v = x.val (g⁻¹ • v) := rfl

theorem continuous_coordinate (v : V) : Continuous fun x : K.Space => x.val v :=
  (continuous_apply v).comp continuous_subtype_val

instance [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
    [ContinuousSMul G V] : ContinuousSMul G K.Space where
  continuous_smul := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    have h : Continuous fun p : G × K.Space => ((p.1⁻¹ • v : V),p.2) :=
      (continuous_fst.inv.smul continuous_const).prodMk continuous_snd
    have k : Continuous fun q : V × K.Space => q.2.val q.1 :=
      continuous_prod_of_discrete_left.mpr fun w => K.continuous_coordinate w
    exact k.comp h

instance : LocallyCompactSpace K.Space := by
  suffices WeaklyLocallyCompactSpace K.Space by infer_instance
  refine ⟨fun x => ?_⟩
  obtain ⟨s,_,_,hsum⟩ := x.prop.2
  let T := s.filter fun v => 0 < x.val v
  have hT : T.Nonempty := by
    by_contra h
    have hz : ∑ v ∈ s, x.val v = 0 := Finset.sum_eq_zero fun v hv =>
      le_antisymm (not_lt.mp fun hp => h ⟨v,Finset.mem_filter.mpr ⟨hv,hp⟩⟩) (x.prop.1 v)
    exact one_ne_zero (hsum.symm.trans hz)
  obtain ⟨w,hw⟩ := hT
  have hpos : ∀ v ∈ T, 0 < x.val v := fun v hv => (Finset.mem_filter.mp hv).2
  let N : Set K.Space := {y | ∀ v ∈ T, x.val v / 2 ≤ y.val v}
  refine ⟨N,?_,?_⟩
  · rw [Subtype.isCompact_iff]
    have he : Subtype.val '' N = ⋃ t ∈ (K.finite_star w).toFinset,
        {z : V → ℝ | (∀ v, 0 ≤ z v) ∧ (∀ v ∉ t, z v = 0) ∧ ∑ v ∈ t, z v = 1 ∧
          ∀ v ∈ T, x.val v / 2 ≤ z v} := by
      ext z
      simp only [mem_iUnion,Finite.mem_toFinset,exists_prop]
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨t,ht,ho,hs⟩ := y.prop.2
        refine ⟨t,⟨ht,?_⟩,y.prop.1,ho,hs,hy⟩
        by_contra h
        have h1 := hy w hw
        rw [ho w h] at h1
        linarith [hpos w hw]
      · rintro ⟨t,ht,h0,ho,hs,hN⟩
        exact ⟨⟨z,h0,t,ht.1,ho,hs⟩,hN,rfl⟩
    rw [he]
    refine Finset.isCompact_biUnion _ fun t _ => ?_
    refine (isCompact_univ_pi fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ ?_
    · refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply v) continuous_const
      · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_apply v)
    · rintro z ⟨h0,ho,hs,_⟩ v _
      refine ⟨h0 v,?_⟩
      by_cases hv : v ∈ t
      · exact hs ▸ Finset.single_le_sum (fun a _ => h0 a) hv
      · rw [ho v hv]
        exact zero_le_one
  · have h : {y : K.Space | ∀ v ∈ T, x.val v / 2 < y.val v} ∈ 𝓝 x := by
      refine IsOpen.mem_nhds ?_ fun v hv => half_lt_self (hpos v hv)
      have he : {y : K.Space | ∀ v ∈ T, x.val v / 2 < y.val v} =
          ⋂ v ∈ T, {y : K.Space | x.val v / 2 < y.val v} := by
        ext y
        simp only [mem_iInter,mem_ofPred_eq]
      rw [he]
      exact isOpen_biInter_finset fun v _ =>
        isOpen_lt continuous_const (K.continuous_coordinate v)
    exact mem_of_superset h fun y hy v hv => (hy v hv).le

def inclusion {K L : Ambient G V} (h : K.faces ⊆ L.faces) : C(K.Space,L.Space) where
  toFun x := ⟨x.val,x.prop.1,by
    obtain ⟨s,hs,ho,hsum⟩ := x.prop.2
    exact ⟨s,h hs,ho,hsum⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem inclusion_smul {K L : Ambient G V} (h : K.faces ⊆ L.faces) (g : G) (x : K.Space) :
    inclusion h (g • x) = g • inclusion h x := rfl

def saturate (W : Finset V) : Complex G V where
  faces := {s | s ∈ K.faces ∧ ∃ g : G, s.image (g • ·) ⊆ W}
  nonempty_face s h := K.nonempty_face s h.1
  down s h t ht hn := by
    obtain ⟨g,hg⟩ := h.2
    exact ⟨K.down s h.1 t ht hn,g,(Finset.image_subset_image ht).trans hg⟩
  smul_face g s h := by
    obtain ⟨k,hk⟩ := h.2
    refine ⟨K.smul_face g s h.1,k * g⁻¹,?_⟩
    rwa [image_smul_smul,inv_mul_cancel_right]
  fixes s h := K.fixes s h.1
  finite_star v := (K.finite_star v).subset fun _ hs => ⟨hs.1.1,hs.2⟩
  finite_orbits := by
    refine ⟨W.powerset,fun s hs => ?_⟩
    obtain ⟨g,hg⟩ := hs.2
    exact ⟨g⁻¹,s.image (g • ·),Finset.mem_powerset.mpr hg,(image_inv_smul_smul g s).symm⟩

theorem saturate_subset (W : Finset V) : (K.saturate W).faces ⊆ K.faces := fun _ h => h.1

theorem exists_vertices {C : Set K.Space} (hC : IsCompact C) :
    ∃ W : Finset V, ∀ x ∈ C, ∀ v, x.val v ≠ 0 → v ∈ W := by
  have hcover : C ⊆ ⋃ v : V, {x : K.Space | 0 < x.val v} := by
    intro x _
    obtain ⟨s,_,_,hsum⟩ := x.prop.2
    by_contra h
    have hz : ∑ v ∈ s, x.val v = 0 := Finset.sum_eq_zero fun v _ =>
      le_antisymm (not_lt.mp fun hp => h (mem_iUnion.mpr ⟨v,hp⟩)) (x.prop.1 v)
    exact one_ne_zero (hsum.symm.trans hz)
  obtain ⟨F,hF⟩ := hC.elim_finite_subcover _
    (fun v => isOpen_lt continuous_const (K.continuous_coordinate v)) hcover
  refine ⟨F.biUnion fun w => (K.finite_star w).toFinset.biUnion id,fun x hx v hv => ?_⟩
  obtain ⟨w,hw,hpos⟩ := mem_iUnion₂.mp (hF hx)
  obtain ⟨t,ht,ho,_⟩ := x.prop.2
  have hwt : w ∈ t := by
    by_contra h
    exact (ne_of_gt hpos) (ho w h)
  have hvt : v ∈ t := by
    by_contra h
    exact hv (ho v h)
  exact Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_biUnion.mpr
    ⟨t,(K.finite_star w).mem_toFinset.mpr ⟨ht,hwt⟩,hvt⟩⟩

theorem mem_saturate {W : Finset V} (x : K.Space) (g : G)
    (hx : ∀ v, x.val v ≠ 0 → g • v ∈ W) : x.val ∈ (K.saturate W).toAmbient.points := by
  obtain ⟨t,ht,ho,hsum⟩ := x.prop.2
  let s := t.filter fun v => x.val v ≠ 0
  have hs : ∑ v ∈ s, x.val v = 1 := (Finset.sum_filter_ne_zero t).trans hsum
  have hn : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hs
    exact zero_ne_one hs
  refine ⟨x.prop.1,s,⟨K.down t ht s (Finset.filter_subset _ _) hn,g,?_⟩,?_,hs⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact hx v (Finset.mem_filter.mp hv).2
  · intro v hv
    by_contra h
    refine hv (Finset.mem_filter.mpr ⟨?_,h⟩)
    by_contra k
    exact h (ho v k)

end Ambient

namespace Complex

variable (K L : Complex G V)

theorem ext_faces {K L : Complex G V} (h : K.faces = L.faces) : K = L := by
  have k := Ambient.ext_faces (K := K.toAmbient) (L := L.toAmbient) h
  cases K
  cases L
  cases k
  rfl

instance : PartialOrder (Complex G V) where
  le K L := K.faces ⊆ L.faces
  le_refl K := Subset.refl K.faces
  le_trans _ _ _ h k := Subset.trans h k
  le_antisymm _ _ h k := ext_faces (Subset.antisymm h k)

def union : Complex G V where
  faces := K.faces ∪ L.faces
  nonempty_face s h := h.elim (K.nonempty_face s) (L.nonempty_face s)
  down s h t ht hn := h.imp (fun h => K.down s h t ht hn) (fun h => L.down s h t ht hn)
  smul_face g s h := h.imp (K.smul_face g s) (L.smul_face g s)
  fixes s h := h.elim (K.fixes s) (L.fixes s)
  finite_star v := ((K.finite_star v).union (L.finite_star v)).subset fun s hs =>
    hs.1.imp (fun h => ⟨h,hs.2⟩) (fun h => ⟨h,hs.2⟩)
  finite_orbits := by
    obtain ⟨F,hF⟩ := K.finite_orbits
    obtain ⟨E,hE⟩ := L.finite_orbits
    refine ⟨F ∪ E,fun s hs => ?_⟩
    rcases hs with hs|hs
    · obtain ⟨g,t,ht,he⟩ := hF s hs
      exact ⟨g,t,Finset.mem_union_left _ ht,he⟩
    · obtain ⟨g,t,ht,he⟩ := hE s hs
      exact ⟨g,t,Finset.mem_union_right _ ht,he⟩

theorem le_union_left : K ≤ K.union L := subset_union_left (s := K.faces) (t := L.faces)

theorem le_union_right : L ≤ K.union L := subset_union_right (s := K.faces) (t := L.faces)

def skeleton (n : ℕ) : Complex G V where
  faces := {s | s ∈ K.faces ∧ s.card ≤ n}
  nonempty_face s h := K.nonempty_face s h.1
  down s h t ht hn := ⟨K.down s h.1 t ht hn,(Finset.card_le_card ht).trans h.2⟩
  smul_face g s h := ⟨K.smul_face g s h.1,(card_image_smul g s).trans_le h.2⟩
  fixes s h := K.fixes s h.1
  finite_star v := (K.finite_star v).subset fun _ hs => ⟨hs.1.1,hs.2⟩
  finite_orbits := by
    obtain ⟨F,hF⟩ := K.finite_orbits
    exact ⟨F,fun s hs => hF s hs.1⟩

theorem skeleton_zero_faces : (K.skeleton 0).faces = ∅ := by
  refine eq_empty_of_forall_notMem fun s hs => ?_
  have h := (K.nonempty_face s hs.1).card_pos
  have k := hs.2
  omega

theorem exists_skeleton_eq : ∃ n, K.skeleton n = K := by
  obtain ⟨F,hF⟩ := K.finite_orbits
  refine ⟨F.sup Finset.card,ext_faces (Subset.antisymm (fun _ h => h.1) fun s hs => ⟨hs,?_⟩)⟩
  obtain ⟨g,t,ht,rfl⟩ := hF s hs
  exact (card_image_smul g t).trans_le (Finset.le_sup ht)

end Complex

theorem properSMul_prod {G : Type v} [Group G] [TopologicalSpace G] {S : Type u}
    [TopologicalSpace S] [T2Space S] [MulAction G S] [ProperSMul G S] {T : Type*}
    [TopologicalSpace T] [T2Space T] [MulAction G T] [ContinuousSMul G T] :
    ProperSMul G (S × T) := by
  have := (properSMul_iff_continuousSMul_ultrafilter_tendsto_t2 (G := G) (X := S)).mp
    inferInstance
  have : ContinuousSMul G S := this.1
  apply properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mpr
  refine ⟨inferInstance,fun 𝒰 x y h => ?_⟩
  have hf : Tendsto (fun p : G × (S × T) => (p.1 • p.2.1,p.2.1)) 𝒰 (𝓝 (x.1,y.1)) := by
    have k := ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd) : Continuous fun q : (S × T) × (S × T) =>
        (q.1.1,q.2.1)).tendsto (x,y)
    exact k.comp h
  obtain ⟨g,hg⟩ := ((properSMul_iff_continuousSMul_ultrafilter_tendsto_t2 (G := G) (X := S)).mp
    inferInstance).2 (𝒰.map fun p : G × (S × T) => (p.1,p.2.1)) x.1 y.1 (tendsto_map'_iff.mpr hf)
  have hg' : Tendsto Prod.fst
      (Filter.map (fun p : G × (S × T) => (p.1,p.2.1)) 𝒰) (𝓝 g) := hg
  rw [tendsto_map'_iff] at hg'
  exact ⟨g,hg'⟩

end Bost.Simplicial
