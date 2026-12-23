module

public import Bost.Analytic.UnitHomotopyLifting

@[expose] public section

noncomputable section
open scoped unitInterval Topology
open Set

namespace Bost.Analytic

variable {Z E Q : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [NormedRing E] [NormedRing Q] [HasSummableGeomSeries E]

def idempotentIntertwiner (p q : Q) : Q := q*p + (1-q)*(1-p)

theorem idempotentIntertwiner_self {p : Q} (hp : p*p = p) : idempotentIntertwiner p p = 1 := by
  unfold idempotentIntertwiner
  calc
    p*p + (1-p)*(1-p) = 1 - p - p + (p*p + p*p) := by noncomm_ring
    _ = 1 := by rw [hp]; abel

theorem idempotentIntertwiner_mul {p q : Q} (hp : p*p = p) (hq : q*q = q) :
    idempotentIntertwiner p q * p = q * idempotentIntertwiner p q := by
  unfold idempotentIntertwiner
  calc
    _ = q*(p*p) + (1-q)*(p-p*p) := by noncomm_ring
    _ = (q*q)*p + (q-q*q)*(1-p) := by simp [hp,hq]
    _ = _ := by noncomm_ring

private theorem uniform_subdivision (U : Set (I × I × Z)) (hU : IsOpen U)
    (hdiag : ∀ t : I, ∀ z : Z, (t,t,z) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t : I, ∀ z : Z, |(s : ℝ) - t| < ε → (s,t,z) ∈ U := by
  let d (p : I × I × Z) := |(p.1 : ℝ) - (p.2.1 : ℝ)|
  have hd : Continuous d := (continuous_fst.subtype_val.sub continuous_snd.fst.subtype_val).abs
  by_cases hne : Uᶜ.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hd.continuousOn
    refine ⟨d p,abs_pos.mpr ?_,fun s t z hst => ?_⟩
    · intro hzero
      have he : p.1 = p.2.1 := Subtype.ext (sub_eq_zero.mp hzero)
      rcases p with ⟨s,t,z⟩
      change s = t at he
      subst s
      exact hp (hdiag t z)
    · by_contra h
      exact (not_lt_of_ge (hmin (show (s,t,z) ∈ Uᶜ from h))) hst
  · exact ⟨1,one_pos,fun s t z _ => by by_contra h; exact hne ⟨(s,t,z),h⟩⟩

theorem lift_compact_idempotent_homotopy
    (q : E →+* Q) (s : Q → E) (hs : Continuous s) (hs₀ : s 0 = 0)
    (hsq : ∀ v, q (s v) = v)
    (f : C(I × Z, Q)) (hf : ∀ w, f w * f w = f w)
    (a : C(Z,E)) (ha : ∀ z, a z * a z = a z) (haq : ∀ z, q (a z) = f (0,z)) :
    ∃ F : C(I × Z,E), (∀ z, F (0,z) = a z) ∧ (∀ w, F w * F w = F w) ∧
      (∀ w, q (F w) = f w) ∧
      (∀ z, (∀ t : I, f (t,z) = f (0,z)) → ∀ t : I, F (t,z) = a z) := by
  let C (p : I × I × Z) := idempotentIntertwiner (f (p.1,p.2.2)) (f (p.2.1,p.2.2))
  have hC : Continuous C := by
    unfold C idempotentIntertwiner
    have h₁ : Continuous (fun p : I × I × Z => f (p.1,p.2.2)) :=
      f.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
    have h₂ : Continuous (fun p : I × I × Z => f (p.2.1,p.2.2)) :=
      f.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd)
    exact (h₂.mul h₁).add ((continuous_const.sub h₂).mul (continuous_const.sub h₁))
  let U := {p | IsUnit (1 + s (C p - 1))}
  have hU : IsOpen U := Units.isOpen.preimage
    (continuous_const.add (hs.comp (hC.sub continuous_const)))
  have hdiag (t : I) (z : Z) : (t,t,z) ∈ U := by
    change IsUnit (1 + s (idempotentIntertwiner (f (t,z)) (f (t,z)) - 1))
    rw [idempotentIntertwiner_self (hf _), sub_self, hs₀, add_zero]
    exact isUnit_one
  obtain ⟨ε,hε,hstep⟩ := uniform_subdivision U hU hdiag
  let δ := ε/2
  have hd : 0 < δ := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  have hn' : 1 ≤ (n : ℝ) * δ := le_of_lt ((div_lt_iff₀ hd).mp hn)
  let τ := stepTime δ hd.le
  let v (k : ℕ) (w : I × Z) := C (τ k w.1,τ (k+1) w.1,w.2)
  have hv (k : ℕ) : Continuous (v k) := hC.comp
    (((continuous_stepTime δ hd.le k).comp continuous_fst).prodMk
      (((continuous_stepTime δ hd.le (k+1)).comp continuous_fst).prodMk continuous_snd))
  have hsmall (k : ℕ) (w : I × Z) : IsUnit (1 + s (v k w - 1)) :=
    hstep _ _ _ ((stepTime_dist δ hd.le k w.1).trans_lt (half_lt_self hε))
  let W (k : ℕ) (w : I × Z) : Eˣ := (hsmall k w).unit
  have hWval (k : ℕ) (w : I × Z) : (W k w).val = 1 + s (v k w - 1) := (hsmall k w).unit_spec
  have hW (k : ℕ) : Continuous (W k) := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def,hWval]
    exact continuous_const.add (hs.comp ((hv k).sub continuous_const))
  have hqW (k : ℕ) (w : I × Z) : q (W k w).val = v k w := by
    rw [hWval,map_add,map_one,hsq]
    abel
  let F : ℕ → C(I × Z,E) := Nat.rec (a.comp ⟨Prod.snd,continuous_snd⟩)
    (fun k F => ⟨fun w => (W k w).val * F w * ((W k w)⁻¹ : Eˣ).val,
      ((Units.continuous_val.comp (hW k)).mul F.continuous).mul
        (Units.continuous_val.comp ((hW k).inv))⟩)
  have Fsucc (k : ℕ) (w : I × Z) :
      F (k+1) w = (W k w).val * F k w * ((W k w)⁻¹ : Eˣ).val := rfl
  have hFid (k : ℕ) (w : I × Z) : F k w * F k w = F k w := by
    induction k with
    | zero => exact ha w.2
    | succ k hk =>
      rw [Fsucc]
      calc
        _ = (W k w).val * F k w * (((W k w)⁻¹ : Eˣ).val * (W k w).val) *
            F k w * ((W k w)⁻¹ : Eˣ).val := by noncomm_ring
        _ = _ := by rw [Units.inv_mul, mul_one, mul_assoc (W k w).val, hk]
  have hFq (k : ℕ) (w : I × Z) : q (F k w) = f (τ k w.1,w.2) := by
    induction k with
    | zero =>
      change q (a w.2) = f (τ 0 w.1,w.2)
      rw [haq]
      simp [τ]
    | succ k hk =>
      rw [Fsucc, map_mul, map_mul, hk]
      have hpop : q (W k w).val * f (τ k w.1,w.2) =
          f (τ (k+1) w.1,w.2) * q (W k w).val := by
        rw [hqW]
        exact idempotentIntertwiner_mul (hf _) (hf _)
      rw [hpop,mul_assoc]
      have hunit : q (W k w).val * q ((W k w)⁻¹ : Eˣ).val = 1 := by
        rw [← map_mul,Units.mul_inv,map_one]
      rw [hunit,mul_one]
  have hconst (z : Z) (t : I) (h : ∀ k : ℕ, f (τ k t,z) = f (0,z)) (k : ℕ) :
      F k (t,z) = a z := by
    induction k with
    | zero => rfl
    | succ k hk =>
      have hw : W k (t,z) = 1 := by
        apply Units.ext
        rw [hWval]
        change 1 + s (idempotentIntertwiner (f (τ k t,z)) (f (τ (k+1) t,z)) - 1) = 1
        rw [h,h,idempotentIntertwiner_self (hf _),sub_self,hs₀,add_zero]
      rw [Fsucc,hk,hw,inv_one,Units.val_one,mul_one,one_mul]
  refine ⟨F n,fun z => hconst z 0 (fun _ => by simp [τ]) n,hFid n,fun w => ?_,
    fun z h t => hconst z t (fun k => h _) n⟩
  rw [hFq]
  change f (stepTime δ hd.le n w.1,w.2) = f w
  rw [stepTime_eq_of_one_le δ hd.le n hn']

omit [NormedRing E] [HasSummableGeomSeries E] in
theorem exists_idempotent_transport_fixed [HasSummableGeomSeries Q]
    (f : C(I × Z, Q)) (hf : ∀ w, f w * f w = f w)
    (c : Q →+* Q) (S : Set Z)
    (hc : ∀ z ∈ S, ∀ t : I, c (f (t,z)) = f (t,z)) :
    ∃ U : C(I × Z, Qˣ),
      (∀ z, U (0,z) = 1) ∧
      (∀ w, (U w).val * f (0,w.2) = f w * (U w).val) ∧
      (∀ z, (∀ t : I, f (t,z) = f (0,z)) → ∀ t : I, U (t,z) = 1) ∧
      (∀ z ∈ S, ∀ t : I, c (U (t,z)).val = (U (t,z)).val) := by
  let C (p : I × I × Z) := idempotentIntertwiner (f (p.1,p.2.2)) (f (p.2.1,p.2.2))
  have hC : Continuous C := by
    unfold C idempotentIntertwiner
    have h₁ : Continuous (fun p : I × I × Z => f (p.1,p.2.2)) :=
      f.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
    have h₂ : Continuous (fun p : I × I × Z => f (p.2.1,p.2.2)) :=
      f.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd)
    exact (h₂.mul h₁).add ((continuous_const.sub h₂).mul (continuous_const.sub h₁))
  let V := {p | IsUnit (C p)}
  have hV : IsOpen V := Units.isOpen.preimage hC
  have hdiag (t : I) (z : Z) : (t,t,z) ∈ V := by
    change IsUnit (idempotentIntertwiner (f (t,z)) (f (t,z)))
    rw [idempotentIntertwiner_self (hf _)]
    exact isUnit_one
  obtain ⟨ε,hε,hstep⟩ := uniform_subdivision V hV hdiag
  let δ := ε/2
  have hd : 0 < δ := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  have hn' : 1 ≤ (n : ℝ) * δ := le_of_lt ((div_lt_iff₀ hd).mp hn)
  let τ := stepTime δ hd.le
  let v (k : ℕ) (w : I × Z) := C (τ k w.1,τ (k+1) w.1,w.2)
  have hv (k : ℕ) : Continuous (v k) := hC.comp
    (((continuous_stepTime δ hd.le k).comp continuous_fst).prodMk
      (((continuous_stepTime δ hd.le (k+1)).comp continuous_fst).prodMk continuous_snd))
  have hu (k : ℕ) (w : I × Z) : IsUnit (v k w) :=
    hstep _ _ _ ((stepTime_dist δ hd.le k w.1).trans_lt (half_lt_self hε))
  let W (k : ℕ) (w : I × Z) : Qˣ := (hu k w).unit
  have hWval (k : ℕ) (w : I × Z) : (W k w).val = v k w := (hu k w).unit_spec
  have hW (k : ℕ) : Continuous (W k) := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def,hWval]
    exact hv k
  let F : ℕ → C(I × Z,Qˣ) := Nat.rec (ContinuousMap.const _ 1)
    (fun k F => ⟨fun w => W k w * F w, (hW k).mul F.continuous⟩)
  have Fsucc (k : ℕ) (w : I × Z) : F (k+1) w = W k w * F k w := rfl
  have hF (k : ℕ) (w : I × Z) :
      (F k w).val * f (0,w.2) = f (τ k w.1,w.2) * (F k w).val := by
    induction k with
    | zero =>
      change 1 * f (0,w.2) = f (τ 0 w.1,w.2) * 1
      simp [τ]
    | succ k hk =>
      rw [Fsucc, Units.val_mul, mul_assoc, hk, ← mul_assoc, hWval]
      rw [show v k w * f (τ k w.1,w.2) = f (τ (k+1) w.1,w.2) * v k w from
        idempotentIntertwiner_mul (hf _) (hf _)]
      rw [mul_assoc]
  have hconst (z : Z) (t : I) (h : ∀ k : ℕ, f (τ k t,z) = f (0,z)) (k : ℕ) :
      F k (t,z) = 1 := by
    induction k with
    | zero => rfl
    | succ k hk =>
      have hw : W k (t,z) = 1 := by
        apply Units.ext
        rw [hWval]
        change idempotentIntertwiner (f (τ k t,z)) (f (τ (k+1) t,z)) = 1
        rw [h,h,idempotentIntertwiner_self (hf _)]
      rw [Fsucc,hw,hk,mul_one]
  have hfixed (z : Z) (hz : z∈S) (t : I) (k : ℕ) :
      c (F k (t,z)).val = (F k (t,z)).val := by
    induction k with
    | zero => exact map_one c
    | succ k hk =>
      rw [Fsucc,Units.val_mul,map_mul,hk]
      congr 1
      rw [hWval]
      change c (idempotentIntertwiner (f (τ k t,z)) (f (τ (k+1) t,z))) = _
      simp [idempotentIntertwiner,hc z hz,v,C]
  refine ⟨F n, fun z => hconst z 0 (fun _ => by simp [τ]) n, fun w => ?_,
    fun z h t => hconst z t (fun k => h _) n,fun z hz t => hfixed z hz t n⟩
  rw [hF]
  change f (stepTime δ hd.le n w.1,w.2) * _ = _
  rw [stepTime_eq_of_one_le δ hd.le n hn']

omit [NormedRing E] [HasSummableGeomSeries E] in
theorem exists_idempotent_transport [HasSummableGeomSeries Q]
    (f : C(I × Z, Q)) (hf : ∀ w, f w * f w = f w) :
    ∃ U : C(I × Z, Qˣ),
      (∀ z, U (0,z) = 1) ∧
      (∀ w, (U w).val * f (0,w.2) = f w * (U w).val) ∧
      (∀ z, (∀ t : I, f (t,z) = f (0,z)) → ∀ t : I, U (t,z) = 1) := by
  obtain ⟨U,h0,hU,hc,_⟩ := exists_idempotent_transport_fixed f hf (RingHom.id Q) ∅ (by simp)
  exact ⟨U,h0,hU,hc⟩

end Bost.Analytic
