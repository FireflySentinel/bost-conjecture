module

public import Bost.Criterion.Universal.MeyerCycleValue
public import Bost.Criterion.Universal.CompactCycleGraph
public import Bost.Criterion.Universal.MeyerMatrix2
public import Bost.Criterion.Universal.MeyerValueZero

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Bost.Criterion.Universal

open KK Statement Analytic KK.Factorization

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {D : Type w'} [Category.{w} D] [Preadditive D] {F : StarObj.{u} 𝕜 G ⥤ D}
  (hH : HomotopyInvariant F) (hM : MoritaStable F) (hE : SplitExact F)
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local instance compactValueContinuous : c.E.StronglyContinuous := c.continuous_module
local instance compactValueSeparable : SeparableSpace c.E.hilbert.V := KK.Factorization.moduleSeparable c

local notation "A" => cycleCornerObj c hc
local notation "B" => cycleObject c hc
local notation "J" => Kernel.obj (cycleCornerQuotient c hc)
local notation "K" => compactObj c.E
local notation "P" => cycleCorner c hc
local notation "p" => cycleCornerQuotient c hc
local notation "σ" => cycleCornerSplit c hc
local notation "r" => hE.retract p σ (cycleCornerQuotient_split c hc)
local notation "j" => CornerMultiplier.cornerInclusion (cycleCorner c hc)
local notation "k" => cycleKernelCompact c hc s
local notation "m" => s.cornerData.corner
local notation "Q" => Matrix2.obj X
local notation "δ" => F.map (X:=X) (Y:=B) (cycleDiag c hc 0)-F.map (X:=X) (Y:=B) (cycleDiag c hc 1)

set_option backward.isDefEq.respectTransparency false

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Preadditive D] in
private theorem map_composite_eq {A' B' C' E' : Obj.{u} 𝕜 G}
    (a : EquivHom A' B') (b : EquivHom B' C') (a' : EquivHom A' E') (b' : EquivHom E' C')
    (h : a.comp b=a'.comp b') :
    F.map (X:=A') (Y:=B') a≫F.map (X:=B') (Y:=C') b =
      F.map (X:=A') (Y:=E') a'≫F.map (X:=E') (Y:=C') b' :=
    (F.map_comp (X:=A') (Y:=B') (Z:=C') a b).symm.trans
      ((congrArg (fun z : EquivHom A' C' => F.map (X:=A') (Y:=C') z) h).trans
        (F.map_comp (X:=A') (Y:=E') (Z:=C') a' b'))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Preadditive D] in
private theorem map_composite_single {A' B' C' : Obj.{u} 𝕜 G}
    (a : EquivHom A' B') (b : EquivHom B' C') (e : EquivHom A' C') (h : a.comp b=e) :
    F.map (X:=A') (Y:=B') a≫F.map (X:=B') (Y:=C') b=F.map (X:=A') (Y:=C') e :=
    (F.map_comp (X:=A') (Y:=B') (Z:=C') a b).symm.trans
      (congrArg (fun z : EquivHom A' C' => F.map (X:=A') (Y:=C') z) h)

variable (hcomp : ∀ a : X.alg.carrier, (repHom c a).val∈c.E.hilbert.compactOperators)
  (hgrade : c.grading=1)

include hH hgrade in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cycleValue_compact :
    letI : IsIso (F.map (X:=Y) (Y:=K) m) := hM Y s.cornerData
    cycleValue hM hE c hc s =
      F.map (X:=X) (Y:=K) (compactRepHom c hcomp)≫inv (F.map (X:=Y) (Y:=K) m) := by
  let b : EquivHom B Q := graphFirstProjection c hc
  let l : EquivHom B K := graphCompactProjection c hc hcomp
  let e : EquivHom X Q := Matrix2.corner X 0
  let i : EquivHom J A := Kernel.incl p
  let : IsIso (F.map (X:=A) (Y:=B) j) := hM.fullCorner P (cycleCorner_full c hc s)
  let : IsIso (F.map (X:=Y) (Y:=K) m) := hM _ _
  let : IsIso (F.map (X:=X) (Y:=Q) e) := hM X (Matrix2.cornerData X 0)
  have hb := map_composite_eq (F:=F) j b p e (graphFirst_corner c hc)
  have hδ : (δ)≫F.map (X:=B) (Y:=Q) b=0 := by
    rw [Preadditive.sub_comp,
      map_composite_single (F:=F) (cycleDiag c hc 0) b (Matrix2.corner X 0) (graphFirst_diag c hc 0),
      map_composite_single (F:=F) (cycleDiag c hc 1) b (Matrix2.corner X 1) (graphFirst_diag c hc 1),
      matrix2_corners_eq hH X,sub_self]
  have hk : F.map (X:=J) (Y:=A) i≫F.map (X:=A) (Y:=B) j≫F.map (X:=B) (Y:=K) l =
      F.map (X:=J) (Y:=K) k := by
    rw [← Category.assoc]
    exact (congrArg (fun q => q≫F.map (X:=B) (Y:=K) l) (F.map_comp (X:=J) (Y:=A) (Z:=B) i j).symm).trans
      (map_composite_single (F:=F) (i.comp j) l k (graphCompact_kernel c hc s hcomp))
  have hval := meyerValue_compact (δ) (F.map (X:=A) (Y:=B) j) (r).map (F.map (X:=J) (Y:=K) k)
    (F.map (X:=Y) (Y:=K) m) (F.map (X:=J) (Y:=A) i) (F.map (X:=A) (Y:=X) p)
    (F.map (X:=X) (Y:=A) σ) (F.map (X:=B) (Y:=Q) b) (F.map (X:=X) (Y:=Q) e)
    (F.map (X:=B) (Y:=K) l) hb hδ hk (r).map_incl_add
  have h₀ : (cycleDiag c hc 0).comp l=compactRepHom c hcomp := by
    simpa using graphCompact_diag c hc hcomp hgrade 0
  have h₁ : (cycleDiag c hc 1).comp l=EquivHom.zero X K := by
    simpa using graphCompact_diag c hc hcomp hgrade 1
  change (δ)≫inv (F.map (X:=A) (Y:=B) j)≫(r).map≫F.map (X:=J) (Y:=K) k≫inv (F.map (X:=Y) (Y:=K) m)=_
  rw [hval,← Category.assoc,Preadditive.sub_comp,
    map_composite_single (F:=F) (cycleDiag c hc 0) l _ h₀,
    map_composite_single (F:=F) (cycleDiag c hc 1) l _ h₁,hE.map_zeroHom,sub_zero]

end Bost.Criterion.Universal
