module

public import Bost.KK.Bott11.Osc.Smooth
public import Bost.KK.Bott11.ProductSpace
public import Bost.KK.Bott11.Plane.DiracFamily
public import Bost.KK.Bott11.Plane.LocalCompactVanish
public import Bost.KK.Bott11.Plane.Compactness
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
open MeasureTheory Filter ContinuousLinearMap Bost.Amenable Bost.KK.BottDirac

namespace Bost.KK.Bott11.Osc

set_option backward.isDefEq.respectTransparency false

def sig (i : Fin 2) : ℝ := (-1) ^ (i : ℕ)

theorem sig_mul_self (i : Fin 2) : sig i * sig i = 1 := by
  rw [sig, ← mul_pow, neg_one_mul, neg_neg, one_pow]

def mir (ε : Fin 2) (x : Plane.Euc) : Plane.Euc := if ε = 0 then x else Plane.mirror x

def refl (ε : Fin 2) : Plane.SOp ℝ := if ε = 0 then 1 else Plane.reflection ℝ

theorem mir_mirror (ε : Fin 2) (x : Plane.Euc) : mir ε (Plane.mirror x) = mir ε.rev x := by
  fin_cases ε
  · rfl
  · exact Plane.mirror_mirror x

theorem refl_apply_ae (ε : Fin 2) (z : Plane.HS ℝ) (c : Fin 2) (U : Plane.Euc → ℝ)
    (h : ⇑(z c) =ᵐ[volume] U) : ⇑(refl ε z c) =ᵐ[volume] fun x => U (mir ε x) := by
  fin_cases ε
  · exact h
  · have e : Plane.reflection ℝ z c = Plane.reflect ℝ (z c) := by
      rw [Plane.reflection]
      exact Plane.tensorMat_one_apply ℝ _ z c
    change ⇑(Plane.reflection ℝ z c) =ᵐ[volume] fun x => U (Plane.mirror x)
    rw [e]
    exact (Plane.reflect_ae ℝ (z c)).trans
      (Plane.mirror_measurePreserving.quasiMeasurePreserving.ae_eq_comp h)

def atom (M : Matrix (Fin 2) (Fin 2) ℝ) (ψ : Plane.Euc →ᵇ ℝ) (ε : Fin 2) : Plane.SOp ℝ :=
  Plane.tensorMat ℝ M (Plane.mulOp ψ) * refl ε

theorem atom_ae (M : Matrix (Fin 2) (Fin 2) ℝ) (ψ : Plane.Euc →ᵇ ℝ) (ε : Fin 2)
    (z : Plane.HS ℝ) (U : Fin 2 → Plane.Euc → ℝ) (h : ∀ c, ⇑(z c) =ᵐ[volume] U c) (b : Fin 2) :
    ⇑(atom M ψ ε z b) =ᵐ[volume] fun x => ∑ c, M b c * (ψ x * U c (mir ε x)) := by
  have e : atom M ψ ε z b = M b 0 • Plane.mulOp ψ (refl ε z 0) +
      M b 1 • Plane.mulOp ψ (refl ε z 1) := by
    change Plane.tensorMat ℝ M (Plane.mulOp ψ) (refl ε z) b = _
    rw [Plane.tensorMat_apply, Fin.sum_univ_two]
  rw [e]
  filter_upwards [Lp.coeFn_add (M b 0 • Plane.mulOp ψ (refl ε z 0))
      (M b 1 • Plane.mulOp ψ (refl ε z 1)),
    Lp.coeFn_smul (M b 0) (Plane.mulOp ψ (refl ε z 0)),
    Lp.coeFn_smul (M b 1) (Plane.mulOp ψ (refl ε z 1)),
    Plane.mulOp_ae ψ (refl ε z 0), Plane.mulOp_ae ψ (refl ε z 1),
    refl_apply_ae ε z 0 (U 0) (h 0), refl_apply_ae ε z 1 (U 1) (h 1)]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, h6, h7, Fin.sum_univ_two,
    smul_eq_mul, smul_eq_mul]

theorem tensorMat_mulOp_reflection (M : Matrix (Fin 2) (Fin 2) ℝ) (ψ : Plane.Euc →ᵇ ℝ) :
    Plane.tensorMat ℝ M (Plane.mulOp ψ) * Plane.reflection ℝ =
      Plane.reflection ℝ * Plane.tensorMat ℝ M (Plane.mulOp (Plane.mirrored ℝ ψ)) := by
  have h : Plane.reflect ℝ * Plane.mulOp (Plane.mirrored ℝ ψ) =
      Plane.mulOp ψ * Plane.reflect ℝ := by
    refine ContinuousLinearMap.ext fun x => ?_
    change Plane.reflect ℝ (Plane.mulOp (Plane.mirrored ℝ ψ) x) =
      Plane.mulOp ψ (Plane.reflect ℝ x)
    rw [Plane.reflect_mulOp]
    have e : Plane.mirrored ℝ (Plane.mirrored ℝ ψ) = ψ := by
      ext t
      change ψ (Plane.mirror (Plane.mirror t)) = ψ t
      rw [Plane.mirror_mirror]
    rw [e]
  rw [Plane.reflection, Plane.tensorMat_mul, Plane.tensorMat_mul, mul_one, one_mul, h]

theorem compact_tensor_Q (M : Matrix (Fin 2) (Fin 2) ℝ) (ψ : Plane.Euc →ᵇ ℝ)
    (hψ : Plane.Vanishes ψ) (a : ℝ) (ha : 0 < a) :
    IsCompactOperator (Plane.tensorMat ℝ M (Plane.mulOp ψ) * Plane.diracQ a ha : Plane.SOp ℝ) := by
  rw [Plane.diracQ, Plane.tensorMat_mul, mul_one]
  exact Plane.tensorMat_compact ℝ _ (Plane.qCoord_local_compact ℝ a ha ψ hψ)

theorem compact_tensor_R (M : Matrix (Fin 2) (Fin 2) ℝ) (ψ : Plane.Euc →ᵇ ℝ)
    (hψ : Plane.Vanishes ψ) (a : ℝ) (ha : 0 < a) :
    IsCompactOperator (Plane.tensorMat ℝ M (Plane.mulOp ψ) * Plane.diracR a ha : Plane.SOp ℝ) := by
  have h0 := Plane.rCoord_local_compact ℝ a ha 0 ψ hψ
  have h1 : IsCompactOperator (Plane.mulOp ψ * (Plane.rCoord ℝ a ha 1 * Plane.reflect ℝ) :
      Plane.Op ℝ) := by
    rw [← mul_assoc]
    exact (Plane.rCoord_local_compact ℝ a ha 1 ψ hψ).comp_clm (Plane.reflect ℝ)
  have hl : IsCompactOperator (Plane.mulOp ψ * Plane.lowerRes a ha : Plane.Op ℝ) := by
    rw [Plane.lowerRes, mul_add]
    exact h0.add h1
  have hu : IsCompactOperator (Plane.mulOp ψ * Plane.upperRes a ha : Plane.Op ℝ) := by
    rw [Plane.upperRes, mul_add]
    have e : (Plane.mulOp ψ * -Plane.rCoord ℝ a ha 0 : Plane.Op ℝ) =
        -(Plane.mulOp ψ * Plane.rCoord ℝ a ha 0) :=
      ContinuousLinearMap.comp_neg _ _
    rw [e]
    exact h0.neg.add h1
  rw [Plane.diracR, mul_add, Plane.tensorMat_mul, Plane.tensorMat_mul]
  exact (Plane.tensorMat_compact ℝ _ hl).add (Plane.tensorMat_compact ℝ _ hu)

theorem compact_atom_mul (M : Matrix (Fin 2) (Fin 2) ℝ) (ψ : Plane.Euc →ᵇ ℝ)
    (hψ : HasCompactSupport ψ) (ε : Fin 2) (X : Plane.SOp ℝ)
    (hX : ∀ (N : Matrix (Fin 2) (Fin 2) ℝ) (χ : Plane.Euc →ᵇ ℝ), Plane.Vanishes χ →
      IsCompactOperator (Plane.tensorMat ℝ N (Plane.mulOp χ) * X : Plane.SOp ℝ)) :
    IsCompactOperator (atom M ψ ε * X : Plane.SOp ℝ) := by
  fin_cases ε
  · change IsCompactOperator (Plane.tensorMat ℝ M (Plane.mulOp ψ) * 1 * X : Plane.SOp ℝ)
    rw [mul_one]
    exact hX M ψ (Plane.compactSupport_vanishes ψ hψ)
  · change IsCompactOperator
      (Plane.tensorMat ℝ M (Plane.mulOp ψ) * Plane.reflection ℝ * X : Plane.SOp ℝ)
    rw [tensorMat_mulOp_reflection, mul_assoc]
    have h : HasCompactSupport (Plane.mirrored ℝ ψ) :=
      hψ.comp_homeomorph Plane.mirror.toContinuousLinearEquiv.toHomeomorph
    exact (hX M _ (Plane.compactSupport_vanishes _ h)).clm_comp (Plane.reflection ℝ)

def bcf (f : Plane.Euc → ℝ) (hf : Continuous f) (h : HasCompactSupport f) : Plane.Euc →ᵇ ℝ :=
  ofCompactSupport f hf h

def valueB (φ : CompactC1) : Plane.Euc →ᵇ ℝ := bcf φ.toFun φ.continuous φ.support

def coordB (j : Fin 2) (φ : CompactC1) : Plane.Euc →ᵇ ℝ :=
  bcf (fun x => x j * φ.toFun x) ((continuous_coord j).mul φ.continuous) φ.support.mul_left

def derivB (j : Fin 2) (φ : CompactC1) : Plane.Euc →ᵇ ℝ :=
  bcf (dF j φ.toFun) (φ.continuous_dF j) (φ.support_dF j)

def commutatorOp (ε : Fin 2) (φ : CompactC1) : Plane.SOp ℝ :=
  atom (Plane.lowerUnit ℝ) (derivB 0 φ) ε + sig ε • atom (Plane.lowerUnit ℝ) (derivB 1 φ) ε.rev +
    (-atom (Plane.upperUnit ℝ) (derivB 0 φ) ε +
      sig ε • atom (Plane.upperUnit ℝ) (derivB 1 φ) ε.rev)

def cliffordPart (i ε : Fin 2) (φ : CompactC1) : Plane.SOp ℝ :=
  atom 1 (coordB 0 φ) ε + (-(sig i) * sig ε) • atom 1 (coordB 1 φ) ε.rev

def connK (i ε : Fin 2) (φ : CompactC1) : Plane.HS ℝ →L[ℝ] HZ :=
  (productInj i.rev).comp (cliffordPart i ε φ) +
    sig i • (productInj i).comp (commutatorOp ε φ)

def connT (i ε : Fin 2) (φ : CompactC1) : Plane.HS ℝ →L[ℝ] HZ :=
  (productInj i).comp (atom 1 (valueB φ) ε)

theorem connK_compact (i ε : Fin 2) (φ : CompactC1) (X : Plane.SOp ℝ)
    (hX : ∀ (N : Matrix (Fin 2) (Fin 2) ℝ) (χ : Plane.Euc →ᵇ ℝ), Plane.Vanishes χ →
      IsCompactOperator (Plane.tensorMat ℝ N (Plane.mulOp χ) * X : Plane.SOp ℝ)) :
    IsCompactOperator ((connK i ε φ).comp X) := by
  have hc (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (δ : Fin 2) :
      IsCompactOperator (atom M (coordB j φ) δ * X : Plane.SOp ℝ) :=
    compact_atom_mul M (coordB j φ)
      (show HasCompactSupport (fun x : Plane.Euc => x j * φ.toFun x) from φ.support.mul_left) δ X hX
  have hd (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (δ : Fin 2) :
      IsCompactOperator (atom M (derivB j φ) δ * X : Plane.SOp ℝ) :=
    compact_atom_mul M (derivB j φ) (φ.support_dF j) δ X hX
  have h1 : IsCompactOperator (cliffordPart i ε φ * X : Plane.SOp ℝ) := by
    have e : (cliffordPart i ε φ * X : Plane.SOp ℝ) = atom 1 (coordB 0 φ) ε * X +
        (-(sig i) * sig ε) • (atom 1 (coordB 1 φ) ε.rev * X : Plane.SOp ℝ) :=
      ContinuousLinearMap.ext fun x => rfl
    rw [e]
    exact (hc 1 0 ε).add ((hc 1 1 ε.rev).smul (-(sig i) * sig ε))
  have h2 : IsCompactOperator (commutatorOp ε φ * X : Plane.SOp ℝ) := by
    have e : (commutatorOp ε φ * X : Plane.SOp ℝ) =
        atom (Plane.lowerUnit ℝ) (derivB 0 φ) ε * X +
          sig ε • (atom (Plane.lowerUnit ℝ) (derivB 1 φ) ε.rev * X : Plane.SOp ℝ) +
          (-(atom (Plane.upperUnit ℝ) (derivB 0 φ) ε * X : Plane.SOp ℝ) +
            sig ε • (atom (Plane.upperUnit ℝ) (derivB 1 φ) ε.rev * X : Plane.SOp ℝ)) :=
      ContinuousLinearMap.ext fun x => rfl
    rw [e]
    exact ((hd _ 0 ε).add ((hd _ 1 ε.rev).smul (sig ε))).add
      ((hd _ 0 ε).neg.add ((hd _ 1 ε.rev).smul (sig ε)))
  have h3 := h1.clm_comp (productInj i.rev)
  have h4 := (h2.clm_comp (productInj i)).smul (sig i)
  exact h3.add h4

def Parity (ε : Fin 2) (φ : CompactC1) : Prop := ∀ x, φ.toFun (Plane.mirror x) = sig ε * φ.toFun x

theorem deriv_mirror_zero (ε : Fin 2) (φ : CompactC1) (h : Parity ε φ) (x : Plane.Euc) :
    dF 0 φ.toFun (Plane.mirror x) = sig ε * dF 0 φ.toFun x := by
  have h1 : HasLineDerivAt ℝ (mirF φ.toFun) (dF 0 φ.toFun (Plane.mirror x)) x (axis 0) := by
    unfold HasLineDerivAt mirF
    simp only [mirror_axis_zero]
    exact φ.hasLineDerivAt 0 (Plane.mirror x)
  have e : mirF φ.toFun = fun y => sig ε * φ.toFun y := funext h
  have h2 : HasLineDerivAt ℝ (mirF φ.toFun) (sig ε * dF 0 φ.toFun x) x (axis 0) := by
    rw [e]
    exact HasDerivAt.const_mul (sig ε) (φ.hasLineDerivAt 0 x)
  exact HasDerivAt.unique h1 h2

theorem deriv_mirror_one (ε : Fin 2) (φ : CompactC1) (h : Parity ε φ) (x : Plane.Euc) :
    dF 1 φ.toFun (Plane.mirror x) = -(sig ε * dF 1 φ.toFun x) := by
  have h1 : HasLineDerivAt ℝ (mirF φ.toFun) (-dF 1 φ.toFun (Plane.mirror x)) x (axis 1) := by
    unfold HasLineDerivAt mirF
    simp only [mirror_axis_one]
    have h0 : HasDerivAt (fun t : ℝ => φ.toFun (Plane.mirror x + t • axis 1))
        (dF 1 φ.toFun (Plane.mirror x)) (-0) := by
      rw [neg_zero]
      exact φ.hasLineDerivAt 1 (Plane.mirror x)
    have h' := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [mul_neg, mul_one] at h'
    exact h'
  have e : mirF φ.toFun = fun y => sig ε * φ.toFun y := funext h
  have h2 : HasLineDerivAt ℝ (mirF φ.toFun) (sig ε * dF 1 φ.toFun x) x (axis 1) := by
    rw [e]
    exact HasDerivAt.const_mul (sig ε) (φ.hasLineDerivAt 1 x)
  have := HasDerivAt.unique h1 h2
  linarith

def signAxis (j ε : Fin 2) : ℝ := if j = 1 ∧ ε = 1 then -1 else 1

theorem mir_shift (j ε : Fin 2) (x : Plane.Euc) (t : ℝ) :
    mir ε (x + t • axis j) = mir ε x + (signAxis j ε * t) • axis j := by
  fin_cases ε
  · simp [mir, signAxis]
  · fin_cases j
    · change Plane.mirror (x + t • axis 0) = Plane.mirror x + (signAxis 0 1 * t) • axis 0
      rw [mirror_axis_zero]
      simp [signAxis]
    · change Plane.mirror (x + t • axis 1) = Plane.mirror x + (signAxis 1 1 * t) • axis 1
      rw [mirror_axis_one]
      simp [signAxis]

theorem deriv_comp_mir (j ε : Fin 2) {u : Plane.Euc → ℝ} (hu : ContDiff ℝ 1 u)
    (x : Plane.Euc) :
    HasLineDerivAt ℝ (fun y => u (mir ε y)) (signAxis j ε * dF j u (mir ε x)) x (axis j) := by
  unfold HasLineDerivAt
  simp only [mir_shift]
  have h : HasDerivAt (fun s : ℝ => u (mir ε x + s • axis j)) (dF j u (mir ε x))
      (signAxis j ε * 0) := by
    rw [mul_zero]
    exact (hu.differentiable one_ne_zero (mir ε x)).lineDifferentiableAt.hasLineDerivAt
  have h' := h.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul (signAxis j ε))
  rw [mul_one, mul_comm] at h'
  exact h'

theorem contDiff_mir (ε : Fin 2) : ContDiff ℝ 1 (mir ε) := by
  fin_cases ε
  · exact contDiff_id
  · exact Plane.mirror.toContinuousLinearEquiv.contDiff

def pieces (i ε : Fin 2) (φ : CompactC1) (u : Fin 2 → Plane.Euc → ℝ)
    (hu : ∀ b, ContDiff ℝ 1 (u b)) (a b : Fin 2) : CompactC1 :=
  if a = i then
    ⟨fun x => φ.toFun x * u b (mir ε x), φ.smooth.mul ((hu b).comp (contDiff_mir ε)),
      φ.support.mul_right⟩
  else ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero⟩

def alphaFun (w : Fin 2 → Plane.Euc → ℝ) : Fin 2 → Plane.Euc → ℝ :=
  ![fun x => -dF 0 (w 1) x - dF 1 (w 1) (Plane.mirror x),
    fun x => dF 0 (w 0) x - dF 1 (w 0) (Plane.mirror x)]

theorem diracFun_pieces (i : Fin 2) (v : Fin 2 → Fin 2 → Plane.Euc → ℝ) (w : Fin 2 → Plane.Euc → ℝ)
    (hv : ∀ a b, v a b = if a = i then w b else fun _ => 0) (a b : Fin 2) (x : Plane.Euc) :
    diracFun (v 0 0) (v 0 1) (v 1 0) (v 1 1) a b x =
      if a = i then sig i * alphaFun w b x
      else x 0 * w b x - sig i * (x 1 * w b (Plane.mirror x)) := by
  have h0 (j : Fin 2) (y : Plane.Euc) : dF j (fun _ : Plane.Euc => (0 : ℝ)) y = 0 := dF_zero j y
  simp only [hv]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [diracFun, alphaFun, mirF, sig, h0] <;> ring

theorem pieces_toFun (i ε : Fin 2) (φ : CompactC1) (u : Fin 2 → Plane.Euc → ℝ)
    (hu : ∀ b, ContDiff ℝ 1 (u b)) (a b : Fin 2) : (pieces i ε φ u hu a b).toFun =
      if a = i then (fun x => φ.toFun x * u b (mir ε x)) else fun _ => 0 := by
  unfold pieces
  split_ifs <;> rfl

theorem rep_connT (i ε : Fin 2) (φ : CompactC1) (u : Fin 2 → Plane.Euc → ℝ)
    (hu : ∀ b, ContDiff ℝ 1 (u b)) (U : Plane.HS ℝ) (hU : ∀ b, ⇑(U b) =ᵐ[volume] u b) :
    Rep (connT i ε φ U) fun a b => (pieces i ε φ u hu a b).toFun := by
  intro a b
  have e : connT i ε φ U a b = (if a = i then atom 1 (valueB φ) ε U else 0) b := by
    change productInj i (atom 1 (valueB φ) ε U) a b = _
    rw [productInj_apply]
  change ⇑(connT i ε φ U a b) =ᵐ[volume] (pieces i ε φ u hu a b).toFun
  rw [e, pieces_toFun]
  split_ifs with h
  · refine (atom_ae 1 (valueB φ) ε U u hU b).trans (Eventually.of_forall fun x => ?_)
    change ∑ c, (1 : Matrix (Fin 2) (Fin 2) ℝ) b c * (φ.toFun x * u c (mir ε x)) =
      φ.toFun x * u b (mir ε x)
    rw [Finset.sum_eq_single b]
    · rw [Matrix.one_apply_eq, one_mul]
    · intro c _ hc
      rw [Matrix.one_apply_ne (Ne.symm hc), zero_mul]
    · simp
  · exact Lp.coeFn_zero ℝ 2 (volume : Measure Plane.Euc)

theorem cliffordPart_ae (i ε : Fin 2) (φ : CompactC1) (h : Parity ε φ)
    (u : Fin 2 → Plane.Euc → ℝ) (U : Plane.HS ℝ) (hU : ∀ b, ⇑(U b) =ᵐ[volume] u b)
    (b : Fin 2) :
    ⇑(cliffordPart i ε φ U b) =ᵐ[volume] fun x =>
      x 0 * (φ.toFun x * u b (mir ε x)) -
        sig i * (x 1 * (φ.toFun (Plane.mirror x) * u b (mir ε (Plane.mirror x)))) := by
  have e : cliffordPart i ε φ U b = atom 1 (coordB 0 φ) ε U b +
      (-(sig i) * sig ε) • atom 1 (coordB 1 φ) ε.rev U b := rfl
  have hone (ψ : Plane.Euc →ᵇ ℝ) (δ : Fin 2) : ⇑(atom 1 ψ δ U b) =ᵐ[volume]
      fun x => ψ x * u b (mir δ x) := by
    refine (atom_ae 1 ψ δ U u hU b).trans (Eventually.of_forall fun x => ?_)
    change ∑ c, (1 : Matrix (Fin 2) (Fin 2) ℝ) b c * (ψ x * u c (mir δ x)) = ψ x * u b (mir δ x)
    rw [Finset.sum_eq_single b]
    · rw [Matrix.one_apply_eq, one_mul]
    · intro c _ hc
      rw [Matrix.one_apply_ne (Ne.symm hc), zero_mul]
    · simp
  rw [e]
  filter_upwards [Lp.coeFn_add (atom 1 (coordB 0 φ) ε U b)
      ((-(sig i) * sig ε) • atom 1 (coordB 1 φ) ε.rev U b),
    Lp.coeFn_smul (-(sig i) * sig ε) (atom 1 (coordB 1 φ) ε.rev U b),
    hone (coordB 0 φ) ε, hone (coordB 1 φ) ε.rev] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h x, mir_mirror]
  change x 0 * φ.toFun x * u b (mir ε x) +
    (-(sig i) * sig ε) * (x 1 * φ.toFun x * u b (mir ε.rev x)) = _
  ring

theorem commutator_ae (ε : Fin 2) (φ : CompactC1) (h : Parity ε φ)
    (u : Fin 2 → Plane.Euc → ℝ) (hu : ∀ b, ContDiff ℝ 1 (u b)) (U DU : Plane.HS ℝ)
    (hU : ∀ b, ⇑(U b) =ᵐ[volume] u b) (hDU : ∀ b, ⇑(DU b) =ᵐ[volume] alphaFun u b)
    (b : Fin 2) :
    ⇑((commutatorOp ε φ U + atom 1 (valueB φ) ε DU) b) =ᵐ[volume]
      alphaFun (fun c x => φ.toFun x * u c (mir ε x)) b := by
  have e : (commutatorOp ε φ U + atom 1 (valueB φ) ε DU) b =
      atom (Plane.lowerUnit ℝ) (derivB 0 φ) ε U b +
        sig ε • atom (Plane.lowerUnit ℝ) (derivB 1 φ) ε.rev U b +
        (-atom (Plane.upperUnit ℝ) (derivB 0 φ) ε U b +
          sig ε • atom (Plane.upperUnit ℝ) (derivB 1 φ) ε.rev U b) +
        atom 1 (valueB φ) ε DU b := rfl
  have hone : ⇑(atom 1 (valueB φ) ε DU b) =ᵐ[volume]
      fun x => φ.toFun x * alphaFun u b (mir ε x) := by
    refine (atom_ae 1 (valueB φ) ε DU (alphaFun u) hDU b).trans (Eventually.of_forall fun x => ?_)
    change ∑ c, (1 : Matrix (Fin 2) (Fin 2) ℝ) b c * (φ.toFun x * alphaFun u c (mir ε x)) =
      φ.toFun x * alphaFun u b (mir ε x)
    rw [Finset.sum_eq_single b]
    · rw [Matrix.one_apply_eq, one_mul]
    · intro c _ hc
      rw [Matrix.one_apply_ne (Ne.symm hc), zero_mul]
    · simp
  have hd (j c : Fin 2) (x : Plane.Euc) :
      HasLineDerivAt ℝ (fun y => φ.toFun y * u c (mir ε y))
        (dF j φ.toFun x * u c (mir ε x) + φ.toFun x * (signAxis j ε * dF j (u c) (mir ε x)))
        x (axis j) := by
    have h' := HasDerivAt.fun_mul (φ.hasLineDerivAt j x) (deriv_comp_mir j ε (hu c) x)
    simp only [zero_smul, add_zero] at h'
    exact h'
  have hdv (j c : Fin 2) (x : Plane.Euc) :
      dF j (fun y => φ.toFun y * u c (mir ε y)) x =
        dF j φ.toFun x * u c (mir ε x) + φ.toFun x * (signAxis j ε * dF j (u c) (mir ε x)) :=
    (hd j c x).lineDeriv
  have hmm (x : Plane.Euc) : mir ε (Plane.mirror x) = mir ε.rev x := mir_mirror ε x
  have hrr (x : Plane.Euc) : Plane.mirror (mir ε x) = mir ε.rev x := by
    fin_cases ε
    · rfl
    · exact Plane.mirror_mirror x
  have hsa0 : signAxis 0 ε = 1 := by simp [signAxis]
  have hsa1 : signAxis 1 ε = sig ε := by
    fin_cases ε <;> simp [signAxis, sig]
  rw [e]
  have hl (ψ : Plane.Euc →ᵇ ℝ) (δ : Fin 2) := atom_ae (Plane.lowerUnit ℝ) ψ δ U u hU b
  have hup (ψ : Plane.Euc →ᵇ ℝ) (δ : Fin 2) := atom_ae (Plane.upperUnit ℝ) ψ δ U u hU b
  filter_upwards [Lp.coeFn_add (atom (Plane.lowerUnit ℝ) (derivB 0 φ) ε U b +
        sig ε • atom (Plane.lowerUnit ℝ) (derivB 1 φ) ε.rev U b +
        (-atom (Plane.upperUnit ℝ) (derivB 0 φ) ε U b +
          sig ε • atom (Plane.upperUnit ℝ) (derivB 1 φ) ε.rev U b)) (atom 1 (valueB φ) ε DU b),
    Lp.coeFn_add (atom (Plane.lowerUnit ℝ) (derivB 0 φ) ε U b +
        sig ε • atom (Plane.lowerUnit ℝ) (derivB 1 φ) ε.rev U b)
      (-atom (Plane.upperUnit ℝ) (derivB 0 φ) ε U b +
        sig ε • atom (Plane.upperUnit ℝ) (derivB 1 φ) ε.rev U b),
    Lp.coeFn_add (atom (Plane.lowerUnit ℝ) (derivB 0 φ) ε U b)
      (sig ε • atom (Plane.lowerUnit ℝ) (derivB 1 φ) ε.rev U b),
    Lp.coeFn_add (-atom (Plane.upperUnit ℝ) (derivB 0 φ) ε U b)
      (sig ε • atom (Plane.upperUnit ℝ) (derivB 1 φ) ε.rev U b),
    Lp.coeFn_smul (sig ε) (atom (Plane.lowerUnit ℝ) (derivB 1 φ) ε.rev U b),
    Lp.coeFn_smul (sig ε) (atom (Plane.upperUnit ℝ) (derivB 1 φ) ε.rev U b),
    Lp.coeFn_neg (atom (Plane.upperUnit ℝ) (derivB 0 φ) ε U b),
    hl (derivB 0 φ) ε, hl (derivB 1 φ) ε.rev, hup (derivB 0 φ) ε, hup (derivB 1 φ) ε.rev, hone]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.add_apply, Pi.add_apply, h5, h6, h7,
    Pi.smul_apply, Pi.smul_apply, Pi.neg_apply, h8, h9, h10, h11, h12]
  have v0 (ψ : Plane.Euc) : (derivB 0 φ) ψ = dF 0 φ.toFun ψ := rfl
  have v1 (ψ : Plane.Euc) : (derivB 1 φ) ψ = dF 1 φ.toFun ψ := rfl
  fin_cases b
  all_goals
    simp [alphaFun, Plane.lowerUnit, Plane.upperUnit, Fin.sum_univ_two, v0, v1, hdv, hsa0, hsa1,
      deriv_mirror_one ε φ h, hmm, hrr, smul_eq_mul]
    rw [h x]
    have hs := sig_mul_self ε
    ring_nf
    rw [pow_two, hs]
    ring

theorem connection_mem (i ε : Fin 2) (φ : CompactC1) (h : Parity ε φ)
    (u : Fin 2 → Plane.Euc → ℝ) (hu : ∀ b, ContDiff ℝ 1 (u b)) (U DU : Plane.HS ℝ)
    (hU : ∀ b, ⇑(U b) =ᵐ[volume] u b) (hDU : ∀ b, ⇑(DU b) =ᵐ[volume] alphaFun u b) :
    (connT i ε φ U, connK i ε φ U + sig i • connT i ε φ DU) ∈
      closure (coreGraph : Set (HZ × HZ)) := by
  refine mem_closure_of_smooth (pieces i ε φ u hu) _ _ (rep_connT i ε φ u hu U hU) fun a b => ?_
  have hp := pieces_toFun i ε φ u hu
  have e : (connK i ε φ U + sig i • connT i ε φ DU) a b =
      (if a = i.rev then cliffordPart i ε φ U b else 0) +
        (if a = i then sig i • (commutatorOp ε φ U + atom 1 (valueB φ) ε DU) b else 0) := by
    change productInj i.rev (cliffordPart i ε φ U) a b +
        sig i • productInj i (commutatorOp ε φ U) a b +
        sig i • productInj i (atom 1 (valueB φ) ε DU) a b = _
    rw [productInj_apply, productInj_apply, productInj_apply, add_assoc]
    split_ifs
    all_goals simp only [PiLp.zero_apply, PiLp.add_apply, smul_zero, smul_add, add_zero, zero_add]
  have hfun : (fun x => diracFun (pieces i ε φ u hu 0 0).toFun (pieces i ε φ u hu 0 1).toFun
        (pieces i ε φ u hu 1 0).toFun (pieces i ε φ u hu 1 1).toFun a b x) =
      fun x => if a = i then sig i * alphaFun (fun c y => φ.toFun y * u c (mir ε y)) b x
        else x 0 * (φ.toFun x * u b (mir ε x)) -
          sig i * (x 1 * (φ.toFun (Plane.mirror x) * u b (mir ε (Plane.mirror x)))) :=
    funext fun x => diracFun_pieces i (fun a b => (pieces i ε φ u hu a b).toFun)
      (fun c y => φ.toFun y * u c (mir ε y)) hp a b x
  change ⇑((connK i ε φ U + sig i • connT i ε φ DU) a b) =ᵐ[volume]
    fun x => diracFun (pieces i ε φ u hu 0 0).toFun (pieces i ε φ u hu 0 1).toFun
      (pieces i ε φ u hu 1 0).toFun (pieces i ε φ u hu 1 1).toFun a b x
  rw [e, hfun]
  have hne (a : Fin 2) : a = i.rev ↔ ¬a = i := by
    fin_cases i <;> fin_cases a <;> decide
  by_cases ha : a = i
  · have ha' : ¬a = i.rev := fun h' => (hne a).mp h' ha
    simp only [ite_eq_left ha, ite_eq_right ha', zero_add]
    filter_upwards [Lp.coeFn_smul (sig i) ((commutatorOp ε φ U + atom 1 (valueB φ) ε DU) b),
      commutator_ae ε φ h u hu U DU hU hDU b] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  · have ha' : a = i.rev := (hne a).mpr ha
    simp only [ite_eq_right ha, ite_eq_left ha', add_zero]
    exact cliffordPart_ae i ε φ h u U hU b

end Bost.KK.Bott11.Osc
