module

public import Bost.CoefficientAssembly.PositionedIteratedPairs

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator ENNReal Topology.Homotopy unitInterval
open Bost.Spec Bost.TopK GenLoop

namespace Bost.CoefficientAssembly

open CrossedProduct GradedLoc CrossedFamilyTransfer

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G A : Type} [Group G] [NormedRing A] [CompleteSpace A] [NormOneClass A]
  [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A]
  {α : IsometricAction 𝕜 G A} {ι : Type} [Fintype ι] [DecidableEq ι]
  {j : ℤ} {a : ℕ}

local notation "C0" => (axis 𝕜 j (a + 1) → I)
local notation "Cyl" => (I × C0)
local notation "D" => CrossedProduct α
local notation "e0" => TopK.reference D ι

theorem crossedClassAt_zero_of_exponentialNull (b : Proper.Simplex G)
    (U : C(C0, CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)))
    (hU : ∀ x ∈ Cube.boundary _, (U x).val.2 = e0)
    (P : C(Cyl, Idempotent D (ι ⊕ ι))) (h₀ : ∀ x, P (0,x) = (U x).val.2)
    (h₁ : ∀ x, P (1,x) = e0) (hb : ∀ t x, x ∈ Cube.boundary _ → P (t,x) = e0)
    (L : WordLen G) {w M : ℝ} (hw : 0 < w)
    (hm : ∀ x, ∑' g, ‖(P x).val.map (fun y => y g)‖ₑ *
      ENNReal.ofReal (Real.exp (w * L.len g)) ≤ ENNReal.ofReal M) :
    crossedClassAt (j := j) a (positionedCube b U hU) = 0 := by
  let p (x : Cyl) := (P x).val
  let z₀ : Cyl := (1, fun _ => 0)
  let s : C(C0, Cyl) := ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩
  let g : C(C0, Cyl) := ContinuousMap.const _ z₀
  let l : C(C0, ι ⊕ ι → Proper.Simplex G) := ⟨fun x => (U x).val.1,
    continuous_fst.comp (continuous_subtype_val.comp U.continuous)⟩
  let U₀ : C(C0, Idempotent D (ι ⊕ ι)) := ⟨fun x => (U x).val.2,
    continuous_snd.comp (continuous_subtype_val.comp U.continuous)⟩
  let E : C(C0, Idempotent D (ι ⊕ ι)) := ContinuousMap.const _ e0
  have hpU x : (U₀ x).val ∈ crossedEndomorphisms α (l x) := (U x).property
  have hpE x : (E x).val ∈ crossedEndomorphisms α (l x) := positionedReference_controlled (l x)
  have hs x : p (s x) = (U₀ x).val := congrArg Subtype.val (h₀ x)
  have hg x : p (g x) = (E x).val := congrArg Subtype.val (h₁ _)
  have hfU x : p (s x) ∈ crossedEndomorphisms α (l x) := (hs x).symm ▸ hpU x
  have hfE x : p (g x) ∈ crossedEndomorphisms α (l x) := (hg x).symm ▸ hpE x
  have hBE x (hx : x ∈ Cube.boundary _) : p (s x) = p (g x) :=
    (congrArg Subtype.val (hb 0 x hx)).trans (hg x).symm
  have hUE x (hx : x ∈ Cube.boundary _) : U₀ x = E x := hU x hx
  obtain ⟨B, m, K, ε, T, hT, hloc, _, _⟩ := An.crossedLocalizedFamily L hw α
    P.continuous.subtype_val (fun x => (P x).property) hm
  let q (x : Cyl) := (fixed α hT 1 x).val
  let raw (x : Cyl) := (T.crossedEval α.restrictScalarsReal 1 ((p x).map (realRingEquiv α))).map
    (realRingEquiv α).symm
  have hL : CrossedLocalization α m (fun i => T.z i.1) q raw := hloc
  have hq x : q x * q x = q x := (fixed α hT 1 x).property
  have hqeq {x y : Cyl} (he : p x = p y) : q x = q y :=
    congrArg Subtype.val (fixed_congr α hT 1 he)
  have hraweq {x y : Cyl} (he : p x = p y) : raw x = raw y := by simp only [raw, he]
  let Q₁ := fixedSlice hT 1 s
  let Q₀ := fixedSlice hT 1 g
  let y := transferPositions (T := T) l
  have hQ₁ x : (Q₁ x).val ∈ crossedEndomorphisms α (y x) := fixedSlice_controlled l hT 1 s hfU x
  have hQ₀ x : (Q₀ x).val ∈ crossedEndomorphisms α (y x) := fixedSlice_controlled l hT 1 g hfE x
  have hQQ x (hx : x ∈ Cube.boundary _) : Q₁ x = Q₀ x := fixed_congr α hT 1 (hBE x hx)
  let R : ℝ := 34
  let axs := bottInput (𝕜 := 𝕜) j a (m + 1)
  let r := bottParameters (𝕜 := 𝕜) j a (m + 1) R
  let s₁ : C(I × (axis 𝕜 j (a + (m + 1) + 1) → I), Cyl) :=
    ⟨fun u => (u.1, axs u.2), continuous_fst.prodMk (axs.continuous.comp continuous_snd)⟩
  have hside (t : I) (x : axis 𝕜 j (a + (m+1) + 1) → I) (hx : x ∈ Cube.boundary _) :
      (q (s₁ (t,x)) = q z₀ ∧ raw (s₁ (t,x)) = raw z₀) ∨ ∃ k, 34 ≤ ‖r x k‖ := by
    rcases bottParameters_boundary j a (m+1) (ρ := R) (by norm_num [R]) hx with he | he
    · have he' : p (t, axs x) = p z₀ :=
        congrArg Subtype.val ((hb t (axs x) he).trans (h₁ _).symm)
      exact Or.inl ⟨hqeq he', hraweq he'⟩
    · exact Or.inr he
  have htail x : raw (s₁ (1,x)) = raw z₀ :=
    hraweq (congrArg Subtype.val ((h₁ (axs x)).trans (h₁ _).symm))
  have hcard (i : T.S × (ι ⊕ ι)) := T.card_supp i.1
  have hz : GenLoop.Homotopic
      (LocalizedCube.positioned hL b z₀ (s.comp axs) r (hside 0) hcard) GenLoop.const :=
    LocalizedCube.positioned_nullhomotopic hL b z₀ r s₁ (hside) hcard htail
  have hrawControlled (v : Cyl) (x : C0) (hc : p v ∈ crossedEndomorphisms α (l x)) :
      raw v ∈ crossedEndomorphisms α (y x) :=
    (mem_crossedEndomorphisms _ _).2 (T.crossedEval_ctrl α.restrictScalarsReal 1
      ((p v).map (realRingEquiv α)) ((mem_crossedEndomorphisms _ _).1 hc))
  have hwc := LocalizedCube.relativeStart_homotopic hL b z₀ (s.comp axs) r (hside 0) (y.comp axs)
    (fun x => hQ₁ (axs x)) (fun x => hQ₀ (axs x))
    (fun x => hrawControlled (s (axs x)) (axs x) (hfU (axs x)))
    (fun x => hrawControlled z₀ (axs x) (hfE (axs x))) hq hcard
  have hLoc := crossedClassAt_localizedRelativeStart (a := a) (j := j) y b R (by norm_num [R])
    Q₁ Q₀ hQ₁ hQ₀ hQQ hL z₀ s (fun _ => rfl) (fun _ => rfl) (hside 0) hq
  have hout := crossedClassAt_hom (j := j) (a + (m+1)) (hwc.trans hz)
  rw [crossedClassAt_const] at hout
  have hTransfer : crossedClassAt a (positionedFixedPairCube b l hT s g hBE hfU hfE 1) = 0 :=
    hLoc.symm.trans hout
  have hStep := crossedClassAt_hom (j := j) a (positionedFixedPairCube_hom b l hT s g hBE hfU hfE)
  have hStart := crossedClassAt_hom (j := j) a
    (positionedFixedPairCube_start b l U₀ E hpU hpE hUE hT s g hBE hfU hfE hs hg)
  rw [crossedClassAt_place] at hStart
  have hBase := crossedClassAt_hom (j := j) a (positionedReferenceDifferenceCube_hom b U hU)
  rw [crossedClassAt_place] at hBase
  exact hBase.symm.trans (hStart.symm.trans (hStep.trans hTransfer))

end Bost.CoefficientAssembly
