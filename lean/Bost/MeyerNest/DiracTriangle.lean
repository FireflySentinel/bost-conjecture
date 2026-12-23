module

public import Bost.MeyerNest.WeakMap
public import Bost.KK.PullbackSuspension
public import Bost.KK.SuspensionFullyFaithful

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Pretriangulated

namespace Bost.MeyerNest

open KK

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option hygiene false in
local notation "S" => (KK.suspension : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G)

local instance : Pretriangulated (Stable.Stab S) :=
  (KKCone.coneClass (𝕜 := 𝕜) (G := G)).pretriangulated

theorem WeaklyContractible.of_susp {N : Obj.{u} 𝕜 G}
    (h : WeaklyContractible N.susp) : WeaklyContractible N := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  have h' := h.isZero K hK
  change IsZero (N.susp.res K) at h'
  rw [Obj.res_susp] at h'
  have hz := (IsZero.iff_id_eq_zero _).mp h'
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (KK.suspension : Obj.{u} 𝕜 K ⥤ _).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact hz

theorem weakMap_distinguished_cocone {P A : Obj.{u} 𝕜 G} (d : P ⟶ A) (hd : WeakMap d) :
    ∃ (N : Obj.{u} 𝕜 G) (u : Stable.mk S A 0 ⟶ Stable.mk S N 0)
      (w : Stable.mk S N 0 ⟶ (Stable.mk S P 0)⟦(1 : ℤ)⟧),
      Triangle.mk ((Stable.incl S 0).map d) u w ∈ distTriang (Stable.Stab S) ∧
      WeaklyContractible N := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization d
  let c := KKCone.tri r.η
  have hc : c ∈ (KKCone.coneClass (𝕜 := 𝕜) (G := G)).mem :=
    ⟨c, ⟨r.src,A,r.η,rfl⟩, ⟨Stable.CTri.Iso.refl c⟩⟩
  let T := Stable.basicTri S c 0
  have hT : T ∈ distTriang (Stable.Stab S) :=
    (KKCone.coneClass (𝕜 := 𝕜) (G := G)).mem_distTriang c hc 0
  let V := T.rotate.rotate
  have hV : V ∈ distTriang (Stable.Stab S) := rot_of_distTriang _ (rot_of_distTriang _ hT)
  let N := (S).objPreimage (KKCone.obj r.η)
  let e : N.susp ≅ KKCone.obj r.η := (S).objObjPreimageIso _
  let eP : Stable.mk S P 0 ≅ V.obj₁ :=
    (Stable.incl S 0).mapIso ⟨r.inv, ofHom r.θ, r.inv_hom, r.hom_inv⟩
  let eA : Stable.mk S A 0 ≅ V.obj₂ := Stable.suspIso S A 0 (0-1) (by simp)
  let eN : Stable.mk S N 0 ≅ V.obj₃ :=
    Stable.suspIso S N 0 (0-1) (by simp) ≪≫ (Stable.incl S (0-1)).mapIso e
  let b := eA.hom ≫ V.mor₂ ≫ eN.inv
  let w := eN.hom ≫ V.mor₃ ≫ (shiftFunctor (Stable.Stab S) (1:ℤ)).map eP.inv
  refine ⟨N,b,w,?_,?_⟩
  · refine isomorphic_distinguished _ hV _ (Triangle.isoMk _ _ eP eA eN ?_ ?_ ?_)
    · change (Stable.incl S 0).map d ≫ eA.hom = (Stable.incl S 0).map r.inv ≫ V.mor₁
      have hη : (Stable.incl S 0).map (ofHom r.η) ≫ eA.hom = V.mor₁ := by
        change Stable.homOf S (0,0) (ofHom r.η) (by simp) ≫
          Stable.homOf S (1,0) (𝟙 A.susp) (by simp) =
          Stable.homOf S (1,0) ((S).map (ofHom r.η)) (by simp)
        rw [Stable.homOf₀_comp_homOf₁]
        congr 1
        exact Category.comp_id _
      have h : d = r.inv ≫ ofHom r.η := by
        rw [← r.fac, ← Category.assoc, r.inv_hom, Category.id_comp]
      refine (congrArg (fun f => (Stable.incl S 0).map f ≫ eA.hom) h).trans ?_
      rw [Functor.map_comp, Category.assoc, hη]
    · change b ≫ eN.hom = eA.hom ≫ V.mor₂
      simp [b]
    · change w ≫ (shiftFunctor (Stable.Stab S) (1:ℤ)).map eP.hom = eN.hom ≫ V.mor₃
      simp only [w, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  · apply WeaklyContractible.of_susp
    intro K hK
    let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
    exact ((hd.factor r).cone.isZero K hK).of_iso ((res K).mapIso e)

theorem weakMap_distinguished_dirac {P A : Obj.{u} 𝕜 G} (d : P ⟶ A) (hd : WeakMap d) :
    ∃ (N : Obj.{u} 𝕜 G) (a : Stable.mk S N.susp 0 ⟶ Stable.mk S P 0)
      (b : Stable.mk S A 0 ⟶ (Stable.mk S N.susp 0)⟦(1 : ℤ)⟧),
      Triangle.mk a ((Stable.incl S 0).map d) b ∈ distTriang (Stable.Stab S) ∧
      WeaklyContractible N := by
  obtain ⟨N,c,w,hT,hN⟩ := weakMap_distinguished_cocone d hd
  let T := Triangle.mk ((Stable.incl S 0).map d) c w
  let U := T.invRotate
  let e : Stable.mk S N.susp 0 ≅ U.obj₁ := (Stable.suspIso S N 1 0 rfl).symm
  let a := e.hom ≫ U.mor₁
  let b := U.mor₃ ≫ (shiftFunctor (Stable.Stab S) (1:ℤ)).map e.inv
  refine ⟨N,a,b,?_,hN⟩
  refine isomorphic_distinguished _ (inv_rot_of_distTriang T hT) _ (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · change a ≫ 𝟙 _ = e.hom ≫ U.mor₁
    exact Category.comp_id _
  · change (Stable.incl S 0).map d ≫ 𝟙 _ = 𝟙 _ ≫ (Stable.incl S 0).map d
    rw [Category.comp_id,Category.id_comp]
  · change b ≫ (shiftFunctor (Stable.Stab S) (1:ℤ)).map e.hom = 𝟙 _ ≫ U.mor₃
    simp only [b,Category.assoc,← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]

end Bost.MeyerNest
