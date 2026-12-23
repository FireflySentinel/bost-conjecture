module

public import Bost.Proper.Homotopy
public import Bost.CoefficientAssembly.CompactSupport

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology

namespace Bost
namespace CoefficientAssembly

variable {G : Type*} [Group G] {R : Type*} [NormedRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Positioned (X : Type*) [TopologicalSpace X] [MulAction G X]
    (R : Type*) [NormedRing R] (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  {z : (ι → X) × {p : Matrix ι ι (Ell1 G R) // p * p = p} // Ctrl z.1 z.2.val}

variable {X : Type*} [TopologicalSpace X] [MulAction G X]

def forget (p : Positioned (G := G) X R ι) :
    {p : Matrix ι ι (Ell1 G R) // p * p = p} := p.val.2

theorem continuous_forget : Continuous (forget (G := G) (X := X) (R := R) (ι := ι)) :=
  continuous_snd.comp continuous_subtype_val

def rename {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (p : Positioned (G := G) X R ι) : Positioned (G := G) Y R ι :=
  ⟨(f ∘ p.val.1, p.val.2), fun i j g hg =>
    (congrArg f (p.property i j g hg)).trans (hf g (p.val.1 j))⟩

theorem continuous_rename {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) (hc : Continuous f) :
    Continuous (rename (G := G) (R := R) (ι := ι) f hf) :=
  ((continuous_pi fun i => hc.comp ((continuous_apply i).comp
    (continuous_fst.comp continuous_subtype_val))).prodMk continuous_forget).subtype_mk _

def atPoint : Positioned (G := G) Pt R ι ≃ₜ
    {p : Matrix ι ι (Ell1 G R) // p * p = p} where
  toFun := forget
  invFun p := ⟨((fun _ => default), p), fun _ _ _ _ => rfl⟩
  left_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_forget
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

omit [Fintype ι] [DecidableEq ι] in
theorem mix_controlled (t : I) {p : Matrix ι ι (Ell1 G R)} {x y : ι → EFin G}
    (hx : Ctrl x p) (hy : Ctrl y p) :
    Ctrl (fun i => EFin.mix t (x i) (y i)) p := by
  intro i j g hg
  change EFin.mix t (x i) (y i) = g • EFin.mix t (x j) (y j)
  rw [hx i j g hg, hy i j g hg, EFin.smul_mix]

theorem continuous_mix_on_face {Z : Type*} [TopologicalSpace Z] {x y : Z → Proper.Simplex G}
    (hx : Continuous x) (hy : Continuous y) (F : Finset G)
    (hFx : ∀ z, (x z).val.val.support ⊆ (F : Set G))
    (hFy : ∀ z, (y z).val.val.support ⊆ (F : Set G)) :
    Continuous fun q : I × Z => (⟨EFin.mix q.1 (x q.2).val (y q.2).val⟩ : Proper.Simplex G) := by
  refine Proper.through_face (EFin.continuous_mix continuous_fst
    (Proper.cont_val.comp (hx.comp continuous_snd))
    (Proper.cont_val.comp (hy.comp continuous_snd))) F ?_
  intro q
  exact (EFin.support_mix_subset _ _ _).trans (Set.union_subset (hFx q.2) (hFy q.2))

def positionHomotopy {Z : Type*} [TopologicalSpace Z]
    (f g : C(Z, Positioned (G := G) (Proper.Simplex G) R ι))
    (hp : ∀ z, forget (f z) = forget (g z)) (F : Finset G)
    (hf : ∀ z i, ((f z).val.1 i).val.val.support ⊆ (F : Set G))
    (hg : ∀ z i, ((g z).val.1 i).val.val.support ⊆ (F : Set G)) : f.Homotopy g where
  toFun w := ⟨((fun i => ⟨EFin.mix w.1 ((f w.2).val.1 i).val
    ((g w.2).val.1 i).val⟩), forget (f w.2)), by
      intro i j h hh
      apply Proper.val_injective
      change EFin.mix _ _ _ = h • EFin.mix _ _ _
      rw [EFin.smul_mix, ← Proper.val_smul, ← Proper.val_smul]
      rw [← (f w.2).property i j h hh]
      have hh' : (forget (g w.2)).val i j h ≠ 0 := by simpa only [← hp w.2] using hh
      rw [← (g w.2).property i j h hh']⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk _ (continuous_forget.comp (f.continuous.comp continuous_snd))
    exact continuous_pi fun i => continuous_mix_on_face
      ((continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp f.continuous)))
      ((continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp g.continuous)))
      F (fun z => hf z i) (fun z => hg z i)
  map_zero_left z := Subtype.ext (Prod.ext
    (funext fun i => Proper.val_injective (EFin.mix_zero _ _)) rfl)
  map_one_left z := Subtype.ext (Prod.ext
    (funext fun i => Proper.val_injective (EFin.mix_one _ _)) (hp z))

@[simp] theorem positionHomotopy_forget {Z : Type*} [TopologicalSpace Z]
    (f g : C(Z, Positioned (G := G) (Proper.Simplex G) R ι))
    (hp : ∀ z, forget (f z) = forget (g z)) (F : Finset G)
    (hf : ∀ z i, ((f z).val.1 i).val.val.support ⊆ (F : Set G))
    (hg : ∀ z i, ((g z).val.1 i).val.val.support ⊆ (F : Set G)) (w : I × Z) :
    forget (positionHomotopy f g hp F hf hg w) = forget (f w.2) := rfl

omit [DecidableEq ι] in
theorem compact_position_list {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {f : Z → (ι → Proper.Simplex G)} (hf : Continuous f) :
    ∃ D : Finset G, ∀ z i, (f z i).val.val.support ⊆ (D : Set G) := by
  have h (i : ι) := Proper.continuous_support_bounded ((continuous_apply i).comp hf)
  choose F hF using h
  exact ⟨Finset.univ.biUnion F, fun z i a ha =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hF i z ha⟩⟩

theorem compact_position_homotopic {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f g : C(Z, Positioned (G := G) (Proper.Simplex G) R ι))
    (hp : ∀ z, forget (f z) = forget (g z)) : f.Homotopic g := by
  obtain ⟨F, hF⟩ := compact_position_list (continuous_fst.comp
    (continuous_subtype_val.comp f.continuous))
  obtain ⟨K, hK⟩ := compact_position_list (continuous_fst.comp
    (continuous_subtype_val.comp g.continuous))
  exact ⟨positionHomotopy f g hp (F ∪ K)
    (fun z i a ha => Finset.mem_union_left _ (hF z i ha))
    (fun z i a ha => Finset.mem_union_right _ (hK z i ha))⟩

end CoefficientAssembly
end Bost
