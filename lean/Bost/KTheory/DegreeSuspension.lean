module

public import Bost.KTheory.DegreeSuspensionTransfer
public import Bost.KTheory.Suspension
public import Bost.LocallyCompact.HaarHomotopyFamily
public import Bost.LocallyCompact.HaarCoefficientComposition
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public section

noncomputable section
open scoped Classical unitInterval ZeroAtInfty Topology
open MeasureTheory MeasureTheory.Measure Bost.LocallyCompact
open Bost.Analytic Bost.Spec Bost.TopK Bost.Statement GenLoop
open Bost.LocallyCompact.CellBoundary Bost.LocallyCompact.HaarCrossedProduct
open Bost.Period (changeAxes)

namespace Bost.KTheory


variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]

section DegreeTransfer

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (j : ℤ)

local notation "dim" => degreeDim 𝕜 j
local notation "SuspA" => (C₀(cubeInterior (Fin dim), A))

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem degreeEvTransfer_add :
    ∀ {a b : ℕ} (h : (degreeEvTransfer (𝕜 := 𝕜) (A := A) j).S a b),
      ∃ i : axis 𝕜 0 (a + 1),
        ∀ (p p' : Family 𝕜 (BanachUnitization 𝕜 SuspA) 0 a)
          (hp : IsNormalized (scalarQuotient 𝕜 («I» := SuspA)) p)
          (hp' : IsNormalized (scalarQuotient 𝕜 («I» := SuspA)) p'),
          ∃ i' : axis 𝕜 j (b + 1),
          GenLoop.Homotopic ((degreeEvTransfer j).T h (transAt i p p') (normalized_transAt _ i hp hp'))
            (transAt i' ((degreeEvTransfer j).T h p hp) ((degreeEvTransfer j).T h p' hp')) := by
  intro a b h
  change a = b at h
  subst b
  let i : axis 𝕜 0 (a + 1) := Classical.arbitrary _
  refine ⟨i, fun p p' hp hp' => ⟨uncurryingAxes 𝕜 j (a + 1) (Sum.inr i), ?_⟩⟩
  exact homotopic_of_eq (degreeEv_trans j i p p' hp hp')

theorem degreeEvTransfer_left_inv :
    Function.LeftInverse (degreeAsmTransfer (𝕜 := 𝕜) (A := A) j).map
      (degreeEvTransfer j).map :=
  (degreeEvTransfer j).map_left_inverse (degreeAsmTransfer j) id
    ⟨0, fun _ _ => Nat.zero_le _⟩
    (fun h _ _ _ p hp => homotopic_of_eq (by
      cases h
      change asm dim (changeAxes (uncurryingAxes 𝕜 j _).symm
        (changeAxes (uncurryingAxes 𝕜 j _) (ev dim p hp))) _ = p
      refine asm_eq_of_ev dim _ hp ?_
      rw [changeAxes_trans, Equiv.self_trans_symm, changeAxes_refl]))

theorem degreeEvTransfer_right_inv :
    Function.RightInverse (degreeAsmTransfer (𝕜 := 𝕜) (A := A) j).map
      (degreeEvTransfer j).map :=
  (degreeAsmTransfer j).map_left_inverse (degreeEvTransfer j) id
    ⟨0, fun _ _ => Nat.zero_le _⟩
    (fun {a b} h _ _ _ q hq => homotopic_of_eq (by
      cases h
      change changeAxes (uncurryingAxes 𝕜 j _)
        (ev dim (asm dim (changeAxes (uncurryingAxes 𝕜 j _).symm q) _) _) = q
      let e := uncurryingAxes 𝕜 j (a + 1)
      have h : ev dim (asm dim (changeAxes e.symm q) (normalized_changeAxes _ _ hq))
          (asm_normalized dim _ _) = changeAxes e.symm q :=
        ev_asm dim _ _
      calc
        _ = changeAxes e (changeAxes e.symm q) := congrArg (changeAxes e) h
        _ = _ := by rw [changeAxes_trans, Equiv.symm_trans_self, changeAxes_refl]))

def degreeSuspensionK : NonUnitalK 𝕜 («I» := SuspA) 0 ≃+ NonUnitalK 𝕜 («I» := A) j where
  toFun := (degreeEvTransfer j).map
  invFun := (degreeAsmTransfer j).map
  left_inv := degreeEvTransfer_left_inv j
  right_inv := degreeEvTransfer_right_inv j
  map_add' := (degreeEvTransfer j).map_add (degreeEvTransfer_add j)

theorem degreeSuspensionK_apply {a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (BanachUnitization 𝕜 SuspA) ι (axis 𝕜 0 (a + 1)))
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := SuspA)) p) (x : NonUnitalK 𝕜 («I» := SuspA) 0)
    (hx : classAt a p = x.1) :
    (degreeSuspensionK j x).1 =
      classAt a (changeAxes (uncurryingAxes 𝕜 j (a + 1)) (ev dim p hp)) :=
  (degreeEvTransfer j).map_eq x (Nat.zero_le a) rfl p hp hx

end DegreeTransfer

end Bost.KTheory
