module

public import Bost.Graded.Localization.Iterate

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator unitInterval
namespace Bost.GradedLoc

open Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G R₀ ι : Type*} [Group G]
    [NormedRing R₀] [NormedAlgebra 𝕜 R₀] [CompleteSpace R₀]
    [NormOneClass R₀] [Fintype ι] [DecidableEq ι]

def projection (m : ℕ) (z : ι → EFin G) (p : Matrix ι ι (Ell1 G R₀)) (r : Fin (m + 1) → BR 𝕜) :=
  idemFix (approxIter m z p (m + 1) r)

def moveWindows (m : ℕ) (z : ι → EFin G) (q : Matrix ι ι (Ell1 G R₀))
    (s : I) (r : Fin (m + 1) → BR 𝕜) :=
  exactIter m ((s : ℝ) * Loc.shift m) z q (m + 1) r

def correctionPath (m : ℕ) (z : ι → EFin G) (q p : Matrix ι ι (Ell1 G R₀))
    (s : I) (r : Fin (m + 1) → BR 𝕜) :=
  let v := exactIter m (Loc.shift m) z q (m + 1) r
  idemFix (v + ((s : ℝ) : 𝕜) • (approxIter m z p (m + 1) r - v))

variable {m : ℕ} {z : ι → EFin G} {p q : Matrix ι ι (Ell1 G R₀)}

theorem moveWindows_zero (hq : q * q = q) (r : Fin (m + 1) → BR 𝕜) :
    moveWindows m z q 0 r = bottIter q (m + 1) r := by
  simpa only [moveWindows, show ((0 : I) : ℝ) = 0 from rfl, zero_mul] using exactIter_zero m z hq (m + 1) r

omit [NormOneClass R₀] in
theorem moveWindows_one (r : Fin (m + 1) → BR 𝕜) :
    moveWindows m z q 1 r = exactIter m (Loc.shift m) z q (m + 1) r := by
  simp only [moveWindows, show ((1 : I) : ℝ) = 1 from rfl, one_mul]

theorem correctionPath_zero (hq : q * q = q) (r : Fin (m + 1) → BR 𝕜) :
    correctionPath m z q p 0 r = moveWindows m z q 1 r := by
  simp only [correctionPath, moveWindows_one, show ((0 : I) : ℝ) = 0 from rfl, RCLike.ofReal_zero, zero_smul, add_zero]
  exact idemFix_of_idem (exactIter_idem _ _ _ hq _ _)

omit [NormOneClass R₀] in
theorem correctionPath_one (r : Fin (m + 1) → BR 𝕜) :
    correctionPath m z q p 1 r = projection m z p r := by
  simp only [correctionPath, projection, show ((1 : I) : ℝ) = 1 from rfl, RCLike.ofReal_one, one_smul, add_sub_cancel]

theorem correctionPath_ctrl {X : Type*} [MulAction G X] {y : ι → X}
    (hq : Ctrl y q) (hp : Ctrl y p) (s : I) (r : Fin (m + 1) → BR 𝕜) :
    Ctrl (fun i => y (baseIndex (m + 1) i)) (correctionPath m z q p s r) := by
  have hq' := exactIter_ctrl hq m (Loc.shift m) z (m + 1) r
  have hp' := approxIter_ctrl hp m z (m + 1) r
  exact (hq'.add ((hp'.sub hq').smul ((s : ℝ) : 𝕜))).idemFix

variable {Z : Type*} [TopologicalSpace Z]

structure Localization (m : ℕ) (z : ι → EFin G) (q p : Z → Matrix ι ι (Ell1 G R₀)) : Prop where
  continuous_projection : Continuous fun v : Z × (Fin (m + 1) → BR 𝕜) => projection (𝕜 := 𝕜) m z (p v.1) v.2
  idempotent : ∀ (x : Z) (r : Fin (m + 1) → BR 𝕜), projection (𝕜 := 𝕜) m z (p x) r * projection (𝕜 := 𝕜) m z (p x) r = projection (𝕜 := 𝕜) m z (p x) r
  positions : ∀ (x : Z) (r : Fin (m + 1) → BR 𝕜), Ctrl (finalLab m z r) (projection (𝕜 := 𝕜) m z (p x) r)
  continuous_windows : Continuous fun v : I × Z × (Fin (m + 1) → BR 𝕜) =>
    moveWindows (𝕜 := 𝕜) m z (q v.2.1) v.1 v.2.2
  continuous_correction : Continuous fun v : I × Z × (Fin (m + 1) → BR 𝕜) =>
    correctionPath (𝕜 := 𝕜) m z (q v.2.1) (p v.2.1) v.1 v.2.2
  idempotent_windows : ∀ (x : Z) (s : I) (r : Fin (m + 1) → BR 𝕜), moveWindows (𝕜 := 𝕜) m z (q x) s r * moveWindows (𝕜 := 𝕜) m z (q x) s r =
    moveWindows (𝕜 := 𝕜) m z (q x) s r
  idempotent_correction : ∀ (x : Z) (s : I) (r : Fin (m + 1) → BR 𝕜),
    correctionPath (𝕜 := 𝕜) m z (q x) (p x) s r * correctionPath (𝕜 := 𝕜) m z (q x) (p x) s r =
      correctionPath (𝕜 := 𝕜) m z (q x) (p x) s r
  start : ∀ (x : Z) (r : Fin (m + 1) → BR 𝕜), moveWindows (𝕜 := 𝕜) m z (q x) 0 r = bottIter (𝕜 := 𝕜) (q x) (m + 1) r
  join : ∀ (x : Z) (r : Fin (m + 1) → BR 𝕜), correctionPath (𝕜 := 𝕜) m z (q x) (p x) 0 r = moveWindows (𝕜 := 𝕜) m z (q x) 1 r
  finish : ∀ (x : Z) (r : Fin (m + 1) → BR 𝕜), correctionPath (𝕜 := 𝕜) m z (q x) (p x) 1 r = projection (𝕜 := 𝕜) m z (p x) r

theorem localize {C B δ e : ℝ} (h : Control 𝕜 m (m + 1) C B δ e)
    (hz : ∀ i, (z i).1.support.ncard ≤ m)
    {p q : Z → Matrix ι ι (Ell1 G R₀)} (hp : Continuous p) (hq : Continuous q)
    (hclose : ∀ x, Close B δ (q x) (p x))
    (hprop : ∀ x, Supp (fun i g j => dist1 (z i) (g • z j) ≤ e) (p x)) :
    Localization (𝕜 := 𝕜) m z q p := by
  have hb' : 32 ≤ B ^ (30 ^ (m + 1)) :=
    h.large.trans (le_self_pow₀ (by linarith [h.large]) (by positivity))
  have hclose' x (r : Fin (m + 1) → BR 𝕜) :=
    closeIter m (m + 1) h z (hclose x) (hprop x) (m + 1) le_rfl r
  have happ (x) (r : Fin (m + 1) → BR 𝕜) :=
    Close.defect 𝕜 (hclose' x r) hb' h.nonneg h.small
  have hca : Continuous fun v : Z × (Fin (m + 1) → BR 𝕜) => approxIter m z (p v.1) (m + 1) v.2 :=
    continuous_approxIter _ _ (fun _ => continuous_const) (hp.comp continuous_fst) continuous_snd
  let V := I × Z × (Fin (m + 1) → BR 𝕜)
  let exactPart (v : V) := exactIter m (Loc.shift m) z (q v.2.1) (m + 1) v.2.2
  let approxPart (v : V) := approxIter m z (p v.2.1) (m + 1) v.2.2
  have hce : Continuous exactPart := continuous_exactIter _ _ continuous_const
    (fun _ => continuous_const) (hq.comp continuous_snd.fst) continuous_snd.snd
  have hcar : Continuous approxPart := hca.comp continuous_snd
  have hseg (v : V) := (hclose' v.2.1 v.2.2).segment (𝕜 := 𝕜) hb' h.nonneg h.small v.1.2.1 v.1.2.2
  have hr : Continuous (fun v : V => (v.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun v : V => ((v.1 : ℝ) : 𝕜)) := RCLike.continuous_ofReal.comp hr
  have hco : Continuous (fun v : V => exactPart v + ((v.1 : ℝ) : 𝕜) •
      (approxPart v - exactPart v)) := hce.add (hs.smul (hcar.sub hce))
  refine
    { continuous_projection := continuous_idemFix_comp hca fun v => happ v.1 v.2
      idempotent := fun x r => idemFix_mul_self (happ x r)
      positions := fun x r => (approxIter_final_ctrl m h z hz (hprop x) r).idemFix
      continuous_windows := continuous_exactIter _ _
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
        (fun _ => continuous_const) (hq.comp continuous_snd.fst) continuous_snd.snd
      continuous_correction := continuous_idemFix_comp hco hseg
      idempotent_windows := fun x s r => exactIter_idem _ _ _ (hclose x).idem _ _
      idempotent_correction := fun x s r => idemFix_mul_self (hseg (s, x, r))
      start := fun x => moveWindows_zero (hclose x).idem
      join := fun x => correctionPath_zero (hclose x).idem
      finish := fun _ => correctionPath_one }

end Bost.GradedLoc
