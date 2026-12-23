module

public import Bost.Criterion.Universal.MeyerCycleValue
public import Bost.Criterion.Universal.MeyerNormalization
public import Bost.Criterion.Universal.MeyerFiberCorner

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped unitInterval

namespace Bost.Criterion.Universal

open KK Statement Analytic KK.Factorization

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {D : Type w'} [Category.{w} D] [Preadditive D] {F : StarObj.{u} 𝕜 G ⥤ D}
  (hH : HomotopyInvariant F) (hM : MoritaStable F) (hE : SplitExact F)
  {X Y : Obj.{u} 𝕜 G}

local instance normalizedValueCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

def normalizedValue (c : X.Cycle Y) : F.obj X ⟶ F.obj Y :=
  cycleValue hM hE (normalizedCycle c) (normalizedCycle_SA c) (normalizedEvenStandard c)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem addedValue_congr (c d : X.Cycle Y) (hc : Uniqueness.IsSA c) (hd : Uniqueness.IsSA d)
    (h : c=d) :
    cycleValue hM hE (addEvenStandard c) (addEvenStandard_SA c hc) (addedEvenStandard c) =
      cycleValue hM hE (addEvenStandard d) (addEvenStandard_SA d hd) (addedEvenStandard d) := by
  subst d
  rfl

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem normalizedValue_of_SA (c : X.Cycle Y) (hc : Uniqueness.IsSA c) :
    normalizedValue hM hE c = cycleValue hM hE (addEvenStandard c) (addEvenStandard_SA c hc) (addedEvenStandard c) :=
  addedValue_congr hM hE (Uniqueness.saCycle c) c (Uniqueness.saCycle_isSA c) hc (Uniqueness.saCycle_eq c hc)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem normalizedValue_pullback {X' : Obj.{u} 𝕜 G} (c : X'.Cycle Y) (f : EquivHom X X') :
    normalizedValue hM hE (c.homPullback f.toHom f.norm_le f.equivariant) =
      F.map (X:=X) (Y:=X') f≫normalizedValue hM hE c := by
  let d := normalizedCycle c
  let s := normalizedEvenStandard c
  let d₀ := d.homPullback f.toHom f.norm_le f.equivariant
  let s₀ := pullbackEvenStandard d s f
  let H := pullbackGraphData d f
  have hd : Uniqueness.IsSA d := normalizedCycle_SA c
  have hd₀ : Uniqueness.IsSA d₀ := hd
  have : d.E.StronglyContinuous := d.continuous_module
  have : SeparableSpace d.E.hilbert.V := KK.Factorization.moduleSeparable d
  have : d₀.E.StronglyContinuous := d₀.continuous_module
  have : SeparableSpace d₀.E.hilbert.V := KK.Factorization.moduleSeparable d₀
  let K := compactObj d.E
  have hm : F.map (X:=Y) (Y:=K) s₀.cornerData.corner≫F.map (X:=K) (Y:=K) (H.compactMap s₀ s) =
      F.map (X:=Y) (Y:=Y) (EquivHom.id Y)≫F.map (X:=Y) (Y:=K) s.cornerData.corner := by
    have e : H.compactMap s₀ s = EquivHom.id K := EquivHom.ext fun _ => rfl
    rw [e]
    have hK : F.map (X:=K) (Y:=K) (EquivHom.id K)=𝟙 (F.obj K) := F.map_id K
    have hY : F.map (X:=Y) (Y:=Y) (EquivHom.id Y)=𝟙 (F.obj Y) := F.map_id Y
    rw [hK,hY,Category.comp_id,Category.id_comp]
    rfl
  have h := cycleValue_naturality hM hE d₀ hd₀ s₀ d hd s f (EquivHom.id Y) H hm
  have hY : F.map (X:=Y) (Y:=Y) (EquivHom.id Y)=𝟙 (F.obj Y) := F.map_id Y
  rw [hY,Category.comp_id] at h
  exact h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem addedValue_fiber (p : X.Cycle Y.path) (d : X.Cycle Y) (t : I)
    (f : KasparovFiberEvaluation p.toKasparovCycle t d.toKasparovCycle)
    (hp : Uniqueness.IsSA p) (hd : Uniqueness.IsSA d) :
    cycleValue hM hE (addEvenStandard p) (addEvenStandard_SA p hp) (addedEvenStandard p)≫
      F.map (X:=Y.path) (Y:=Y) (Y.ev t) =
    cycleValue hM hE (addEvenStandard d) (addEvenStandard_SA d hd) (addedEvenStandard d) := by
  let P := addEvenStandard p
  let N := addEvenStandard d
  let s := addedEvenStandard p
  let s' := addedEvenStandard d
  let w := fiberPushWitness P N t (addedFiber p d t f)
  let H := pushGraphData P N (Y.ev t) w
  have : P.E.StronglyContinuous := P.continuous_module
  have : SeparableSpace P.E.hilbert.V := KK.Factorization.moduleSeparable P
  have : N.E.StronglyContinuous := N.continuous_module
  have : SeparableSpace N.E.hilbert.V := KK.Factorization.moduleSeparable N
  let K := compactObj P.E
  let L := compactObj N.E
  have hm : F.map (X:=Y.path) (Y:=K) s.cornerData.corner≫F.map (X:=K) (Y:=L) (H.compactMap s s') =
      F.map (X:=Y.path) (Y:=Y) (Y.ev t)≫F.map (X:=Y) (Y:=L) s'.cornerData.corner :=
    (F.map_comp (X:=Y.path) (Y:=K) (Z:=L) s.cornerData.corner (H.compactMap s s')).symm.trans
      ((congrArg (fun q : EquivHom Y.path L => F.map (X:=Y.path) (Y:=L) q) (addedFiber_morita_square p d t f)).trans
        (F.map_comp (X:=Y.path) (Y:=Y) (Z:=L) (Y.ev t) s'.cornerData.corner))
  have h := cycleValue_naturality hM hE P (addEvenStandard_SA p hp) s N (addEvenStandard_SA d hd) s'
    (EquivHom.id X) (Y.ev t) H hm
  have hX : F.map (X:=X) (Y:=X) (EquivHom.id X)=𝟙 (F.obj X) := F.map_id X
  rw [hX,Category.id_comp] at h
  exact h

include hH in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem normalizedValue_homotopy {c d : X.Cycle Y} (P : ContinuousKasparovHomotopy c d) :
    normalizedValue hM hE c=normalizedValue hM hE d := by
  let p : X.Cycle Y.path := P.pathCycle
  let q := Uniqueness.saHomotopy P
  have hp : Uniqueness.IsSA (Uniqueness.saCycle p) := Uniqueness.saCycle_isSA p
  have hc : Uniqueness.IsSA (Uniqueness.saCycle c) := Uniqueness.saCycle_isSA c
  have hd : Uniqueness.IsSA (Uniqueness.saCycle d) := Uniqueness.saCycle_isSA d
  have h₀ := addedValue_fiber hM hE (Uniqueness.saCycle p) (Uniqueness.saCycle c) 0 q.start hp hc
  have h₁ := addedValue_fiber hM hE (Uniqueness.saCycle p) (Uniqueness.saCycle d) 1 q.finish hp hd
  have he : F.map (X:=Y.path) (Y:=Y) (Y.ev 0)=F.map (X:=Y.path) (Y:=Y) (Y.ev 1) :=
    hH (X:=Y.path) (Y:=Y) (fun t => (Y.ev t).toHom)
      (by exact ContinuousEval.continuous_eval.comp (continuous_snd.prodMk continuous_fst)) (fun _ _ _ => rfl)
  calc
    _ = cycleValue hM hE (addEvenStandard (Uniqueness.saCycle p)) (addEvenStandard_SA _ hp)
      (addedEvenStandard _)≫F.map (X:=Y.path) (Y:=Y) (Y.ev 0) := h₀.symm
    _ = _ := (congrArg (fun z => cycleValue hM hE (addEvenStandard (Uniqueness.saCycle p)) (addEvenStandard_SA _ hp)
      (addedEvenStandard _)≫z) he).trans h₁

include hH in
def classValue : X.Classes Y → (F.obj X ⟶ F.obj Y) :=
  Quotient.lift (normalizedValue hM hE) (fun c d h => by
    change Relation.EqvGen (fun a b : X.Cycle Y => Nonempty (ContinuousKasparovHomotopy a b)) c d at h
    induction h with
    | rel _ _ h => exact normalizedValue_homotopy hH hM hE h.some
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₀ h₁ => exact h₀.trans h₁)

theorem classValue_cls (c : X.Cycle Y) : classValue hH hM hE (cls c)=normalizedValue hM hE c := rfl

include hH in
theorem classValue_left {W : Obj.{u} 𝕜 G} (f : EquivHom W X) (x : X ⟶ Y) :
    classValue hH hM hE (ofHom f≫x)=F.map (X:=W) (Y:=X) f≫classValue hH hM hE x := by
  obtain ⟨c,rfl⟩ := cls_surjective x
  let d := Uniqueness.saCycle c
  have hd : Uniqueness.IsSA d := Uniqueness.saCycle_isSA c
  have hcd : cls c=cls d := Quotient.sound (Relation.EqvGen.rel _ _ ⟨Uniqueness.saOperatorHomotopy c⟩)
  rw [hcd,left_hom_class f d hd,classValue_cls,classValue_cls,normalizedValue_pullback]

end Bost.Criterion.Universal
