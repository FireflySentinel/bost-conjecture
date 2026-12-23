module

public import Bost.MeyerNest.Cone
public import Bost.KK.Zero
public import Bost.MeyerNest.StableTriangulated
public import Bost.KK.Suspension

@[expose] public section

noncomputable section

namespace Bost.MeyerNest

open CategoryTheory Limits Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

namespace KKCone

abbrev zeroObj : KK.Obj.{u} 𝕜 G := KK.Obj.zero

abbrev zeroHom (A : KK.Obj.{u} 𝕜 G) : KK.EquivHom zeroObj A := KK.Obj.fromZero A

section

variable {X Y : KK.Obj.{u} 𝕜 G} (f : KK.EquivHom X Y)

def hom : Cone.Hom X.alg Y.alg := ⟨f.toHom, f.norm_le, f.equivariant⟩

def obj : KK.Obj.{u} 𝕜 G where
  alg := Cone.alg (hom f)
  admissible := Cone.admissible (hom f) X.admissible Y.admissible
  continuous := inferInstanceAs (Cone.action (hom f)).StronglyContinuous

def proj : KK.EquivHom (obj f) X := ⟨(Cone.proj (hom f)).toHom, (Cone.proj (hom f)).equivariant⟩

def incl : KK.EquivHom Y.susp (obj f) :=
  ⟨(Cone.incl (hom f)).toHom, (Cone.incl (hom f)).equivariant⟩

end

def symmOfBijective {X Y : KK.Obj.{u} 𝕜 G} (f : KK.EquivHom X Y)
    (hf : Function.Bijective f.toHom) : KK.EquivHom Y X where
  toHom := (StarAlgEquiv.ofBijective f.toHom hf).symm.toNonUnitalStarAlgHom
  equivariant g b := by
    apply hf.1
    change f.toHom ((StarAlgEquiv.ofBijective f.toHom hf).symm _) =
      f.toHom (X.alg.action g ((StarAlgEquiv.ofBijective f.toHom hf).symm b))
    rw [f.equivariant]
    have e := fun c => (StarAlgEquiv.ofBijective f.toHom hf).apply_symm_apply c
    simp only [StarAlgEquiv.ofBijective_apply] at e
    rw [e, e]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def isoOfBijective {X Y : KK.Obj.{u} 𝕜 G} (f : KK.EquivHom X Y)
    (hf : Function.Bijective f.toHom) : X ≅ Y where
  hom := KK.ofHom f
  inv := KK.ofHom (symmOfBijective f hf)
  hom_inv_id := by
    rw [← KK.ofHom_comp, ← KK.ofHom_id]
    congr 1
    ext a
    exact (StarAlgEquiv.ofBijective f.toHom hf).symm_apply_apply a
  inv_hom_id := by
    rw [← KK.ofHom_comp, ← KK.ofHom_id]
    congr 1
    ext a
    exact (StarAlgEquiv.ofBijective f.toHom hf).apply_symm_apply a

abbrev S : KK.Obj.{u} 𝕜 G ⥤ KK.Obj.{u} 𝕜 G := KK.suspension

def tri {X Y : KK.Obj.{u} 𝕜 G} (f : KK.EquivHom X Y) : Stable.CTri (S : KK.Obj.{u} 𝕜 G ⥤ _) :=
  ⟨X, Y, obj f, KK.ofHom (incl f), KK.ofHom (proj f), KK.ofHom f⟩

def gen : Set (Stable.CTri (S : KK.Obj.{u} 𝕜 G ⥤ _)) :=
  {d | ∃ (X Y : KK.Obj.{u} 𝕜 G) (f : KK.EquivHom X Y), d = tri f}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem incl_bijective_zero (A : KK.Obj.{u} 𝕜 G) :
    Function.Bijective (incl (zeroHom A)).toHom :=
  ⟨Cone.incl_injective (hom (zeroHom A)), fun p =>
    Cone.exists_incl (hom (zeroHom A)) p (Subsingleton.elim _ _)⟩

theorem zero_gen (A : KK.Obj.{u} 𝕜 G) :
    ∃ d ∈ gen, Nonempty (Stable.CTri.Iso S (Stable.CTri.zero S A) d) := by
  refine ⟨tri (zeroHom A), ⟨_, _, _, rfl⟩, ⟨?_⟩⟩
  refine ⟨(isZero_zero _).iso KK.Obj.isZero_zero, Iso.refl A,
    isoOfBijective (incl (zeroHom A)) (incl_bijective_zero A), ?_, ?_, ?_⟩
  · change 𝟙 _ ≫ KK.ofHom (incl (zeroHom A)) = S.map (𝟙 A) ≫ KK.ofHom (incl (zeroHom A))
    rw [S.map_id]
    rfl
  · exact KK.Obj.isZero_zero.eq_of_tgt _ _
  · exact (isZero_zero _).eq_of_src _ _

end KKCone

end Bost.MeyerNest
