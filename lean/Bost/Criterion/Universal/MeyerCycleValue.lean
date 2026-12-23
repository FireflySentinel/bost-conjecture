module

public import Bost.Criterion.Universal.MeyerMoritaBase
public import Bost.KK.Descent.Factorization.CycleGraphMap
public import Bost.Criterion.Universal.MeyerValueAlgebra

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
namespace Bost.Criterion.Universal

open KK Statement Analytic KK.Factorization

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] [Preadditive D] (F : StarObj.{u} 𝕜 G ⥤ D)

variable {F}

section Cycle

variable (hM : MoritaStable F) (hE : SplitExact F)
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local notation "P" => cycleCorner c hc
local notation "j" => CornerMultiplier.cornerInclusion (cycleCorner c hc)
local notation "p" => cycleCornerQuotient c hc
local notation "σ" => cycleCornerSplit c hc
local notation "r" => hE.retract p σ (cycleCornerQuotient_split c hc)
local notation "k" => cycleKernelCompact c hc s
local notation "m" => s.cornerData.corner
local notation "A" => cycleCornerObj c hc
local notation "B" => cycleObject c hc
local notation "J" => Kernel.obj (cycleCornerQuotient c hc)
local instance meyerCycleModuleContinuous : c.E.StronglyContinuous := c.continuous_module
local instance meyerCycleModuleSeparable : SeparableSpace c.E.hilbert.V := KK.Factorization.moduleSeparable c
local notation "K" => compactObj c.E

set_option backward.isDefEq.respectTransparency false

def cycleValue : F.obj X ⟶ F.obj Y := by
  letI : IsIso (F.map (X:=A) (Y:=B) j) := hM.fullCorner P (cycleCorner_full c hc s)
  letI : IsIso (F.map (X:=Y) (Y:=K) m) := hM _ _
  exact (F.map (X:=X) (Y:=B) (cycleDiag c hc 0)-F.map (cycleDiag c hc 1)) ≫
    inv (F.map (X:=A) (Y:=B) j) ≫ (r).map ≫ F.map (X:=J) (Y:=K) k ≫ inv (F.map (X:=Y) (Y:=K) m)

section Naturality

variable {X' Y' : Obj.{u} 𝕜 G} (d : X'.Cycle Y') (hd : Uniqueness.IsSA d) (s' : EvenStandard d)
  (f : EquivHom X X') (g : EquivHom Y Y') (H : CycleGraphMapData c d f)

local notation "P'" => cycleCorner d hd
local notation "j'" => CornerMultiplier.cornerInclusion (cycleCorner d hd)
local notation "p'" => cycleCornerQuotient d hd
local notation "σ'" => cycleCornerSplit d hd
local notation "r'" => hE.retract p' σ' (cycleCornerQuotient_split d hd)
local notation "k'" => cycleKernelCompact d hd s'
local notation "m'" => s'.cornerData.corner
local notation "A'" => cycleCornerObj d hd
local notation "B'" => cycleObject d hd
local notation "J'" => Kernel.obj (cycleCornerQuotient d hd)
local instance meyerCycleModuleContinuousPrime : d.E.StronglyContinuous := d.continuous_module
local instance meyerCycleModuleSeparablePrime : SeparableSpace d.E.hilbert.V := KK.Factorization.moduleSeparable d
local notation "K'" => compactObj d.E

omit [Preadditive D] in
private theorem map_comp_eq {A₀ A₁ A₂ B₁ : StarObj.{u} 𝕜 G}
    (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (a' : A₀ ⟶ B₁) (b' : B₁ ⟶ A₂)
    (h : a≫b=a'≫b') : F.map a≫F.map b=F.map a'≫F.map b' :=
  (F.map_comp a b).symm.trans ((congrArg (fun x : A₀ ⟶ A₂ => F.map x) h).trans (F.map_comp a' b'))

theorem cycleValue_naturality
    (hm : F.map (X:=Y) (Y:=K) m≫F.map (H.compactMap s s') =
      F.map (X:=Y) (Y:=Y') g≫F.map (X:=Y') (Y:=K') m') :
    cycleValue hM hE c hc s≫F.map (X:=Y) (Y:=Y') g =
      F.map (X:=X) (Y:=X') f≫cycleValue hM hE d hd s' := by
  let : IsIso (F.map (X:=A) (Y:=B) j) := hM.fullCorner P (cycleCorner_full c hc s)
  let : IsIso (F.map (X:=A') (Y:=B') j') := hM.fullCorner P' (cycleCorner_full d hd s')
  let : IsIso (F.map (X:=Y) (Y:=K) m) := hM _ _
  let : IsIso (F.map (X:=Y') (Y:=K') m') := hM _ _
  have hj := map_comp_eq (F:=F) (A₀:=A) (A₁:=A') (A₂:=B') (B₁:=B)
    (H.cornerMap hc hd) j' j (H.graphMap hc hd) (H.cornerMap_inclusion hc hd)
  have hk := map_comp_eq (F:=F) (A₀:=J) (A₁:=J') (A₂:=K') (B₁:=K)
    (H.kernelMap hc hd) k' k (H.compactMap s s') (H.kernelMap_compact hc hd s s')
  have hr := SplitExact.Retract.naturality r r' (H.kernelMap hc hd) (H.cornerMap hc hd) f
    (H.kernelMap_inclusion hc hd).symm (H.cornerMap_split hc hd)
  have hdiag (i : Fin 2) := map_comp_eq (F:=F) (A₀:=X) (A₁:=B) (A₂:=B') (B₁:=X')
    (cycleDiag c hc i) (H.graphMap hc hd) f (cycleDiag d hd i) (H.graphMap_diag_comp hc hd i)
  have hδ : (F.map (X:=X) (Y:=B) (cycleDiag c hc 0)-F.map (cycleDiag c hc 1)) ≫ F.map (H.graphMap hc hd) =
      F.map (X:=X) (Y:=X') f ≫ (F.map (X:=X') (Y:=B') (cycleDiag d hd 0)-F.map (cycleDiag d hd 1)) := by
    rw [Preadditive.sub_comp,hdiag 0,hdiag 1,Preadditive.comp_sub]
  exact meyerValue_naturality _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hδ hj hr hk hm

end Naturality

end Cycle

end Bost.Criterion.Universal
