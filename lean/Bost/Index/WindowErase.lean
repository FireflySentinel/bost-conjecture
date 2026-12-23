module

public import Bost.Index.WindowLocal

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact

theorem eraseClock_openCuts {k : ℤ} (hk : k < 0) {v : ℤ → ℝ} (hv : OpenCuts v) :
    OpenCuts (eraseClock k v) := by
  refine ⟨?_,?_⟩
  · intro i j hij
    unfold eraseClock
    split_ifs <;> exact hv.strict (by omega)
  · obtain ⟨j,hj⟩ := hv.past
    let i := min j k
    refine ⟨i,?_⟩
    change (if i ≤ k then v (i-1) else v i) < (if 0 ≤ k then v (0-1) else v 0)-1
    rw [ite_eq_left (min_le_right _ _),ite_eq_right hk.not_ge]
    exact (hv.strict.monotone (show i-1 ≤ j by dsimp [i]; omega)).trans_lt hj

theorem finiteJumps_eraseClock {X : Type*} {k : ℤ} {b : ℤ → X} (hb : FiniteJumps b) :
    FiniteJumps (eraseClock k b) := by
  refine ((hb.image (fun i => i+1)).union (hb.union (Set.finite_singleton k))).subset ?_
  intro i hi
  simp only [Set.mem_union,Set.mem_image,Set.mem_singleton_iff,Set.mem_ofPred_eq] at *
  rcases lt_trichotomy i k with h|rfl|h
  · left
    refine ⟨i-1,?_,by omega⟩
    simpa [eraseClock,show i ≤ k by omega,show i+1 ≤ k by omega] using hi
  · exact Or.inr (Or.inr rfl)
  · right; left
    simpa [eraseClock,h.not_ge,show ¬i+1 ≤ k by omega] using hi

theorem collapse_fixed_nonnegative {k : ℤ} (hk : k < 0) (i : ℤ) (hi : 0 ≤ i) : collapse k i = i :=
  collapse_of_ge (by omega)

theorem push_of_support {D : Type*} [Ring D] {π : Reidx} {U : Finset ℤ} (a : Gr D)
    (hπ : ∀ i ∈ U, π i = i) (ha : ∀ J i, i ∈ J → i ∉ U → a J = 0) : push π a = a := by
  ext I
  by_cases hI : I ⊆ U
  · have hi : I ∈ π.lifts I := Reidx.mem_lifts.mpr ⟨rfl,(Finset.image_congr (fun i hi => hπ i (hI hi))).trans Finset.image_id⟩
    rw [push_apply,Finset.sum_eq_single_of_mem _ hi]
    intro J hJ hJI
    by_contra hz
    have hs : J ⊆ U := fun i hi => Classical.byContradiction fun hn => hz (ha J i hi hn)
    have h := (Finset.image_congr (fun i hi => hπ i (hs hi))).trans Finset.image_id
    exact hJI (((Reidx.mem_lifts.mp hJ).2).symm.trans h).symm
  · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hI
    rw [ha I i hi hn,push_apply]
    refine Finset.sum_eq_zero fun J hJ => ?_
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (show i ∈ J.image π from (Reidx.mem_lifts.mp hJ).2.symm ▸ hi)
    exact ha J j hj (fun hj' => hn ((he.symm.trans (hπ j hj')) ▸ hj'))

end Bost.Index

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
  Bost.LocallyCompact Bost.LocallyCompact.HaarWords Bost.LocallyCompact.VectorKernelSampling

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem ext_eraseClock {k : ℤ} (hk : k < 0) (b : ℤ → X) {m : ℕ} (g : Fin (m+1) → Gh) :
    S.ext (eraseClock k b) g = eraseClock k (S.ext b g) := by
  funext i
  by_cases h : i ≤ k
  · simp only [eraseClock,ite_eq_left h,ext_nonpos S _ g (by omega : i ≤ 0),ext_nonpos S _ g (by omega : i-1 ≤ 0)]
  · by_cases h₀ : i ≤ 0
    · simp only [eraseClock,ite_eq_right h,ext_nonpos S _ g h₀]
    · simp only [eraseClock,ite_eq_right h,Setting.ext,extLabels,ite_eq_right h₀]

theorem lift_eraseClock {k : ℤ} (b : ℤ → X) :
    S.lift (eraseClock k b) = eraseClock k (S.lift b) := by
  funext i
  by_cases h : i ≤ k <;> simp [Setting.lift,eraseClock,h]

theorem residualCoeff_short (kind : ResidualKind) (m : ℕ) {L : ℤ → X} (hL : FiniteJumps L)
    {w : ℤ → ℝ} (hw : OpenCuts w) (h : w m < w 0+2) : residualCoeffForm S kind m L w = 0 := by
  rw [S.residualCoeffForm_eq_core kind m hL hw]
  have hh : len w 0 m < 2 := by change w (0+m)-w 0 < 2; rw [zero_add]; linarith
  cases kind
  · exact Kernel.R_off S.C _ (fun _ _ _ h => hw.strict.monotone h) (Or.inl hh)
  · exact Kernel.S_off S.C _ hw.strict.monotone (Or.inl hh)

theorem residual_integrand_eraseClock (kind : ResidualKind) (m : ℕ) {f : Form X D}
    (hf : WindowLocal f) (hRecent : RecentOnOpenCuts f)
    (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    {b : ℤ → X} (hb : FiniteJumps b) {k : ℤ} (hk : k < 0) (h : b k = b (k+1))
    (g : Fin (m+1) → Gh) {w : ℤ → ℝ} (hw : OpenCuts w) (I : Finset ℤ) :
    S.integrand m (residualCoeffForm S kind m) f b g w I =
      if k ∈ I then 0 else S.integrand m (residualCoeffForm S kind m) f (eraseClock k b) g
        (eraseClock k w) (I.image (collapse k)) := by
  let b' := eraseClock k b
  let w' := eraseClock k w
  have hb' := finiteJumps_eraseClock (k:=k) hb
  have hw' := eraseClock_openCuts hk hw
  let L := S.ext b g
  have hL := jumps_ext S hb g
  have hL' := jumps_ext S hb' g
  have hwEq (i : ℤ) (hi : 0 ≤ i) : w' i = w i := ite_eq_right (by omega)
  by_cases hLong : w 0+2 ≤ w m
  · have hm : 0 < m := by
      by_contra! hn
      have hh : m = 0 := by omega
      rw [hh,Nat.cast_zero] at hLong
      linarith
    let A := residualCore S.C kind (b:=S.lift L)
    let ht := tame_lift S hL
    have hJump : S.lift L k = S.lift L (k+1) := by
      change S.σ (S.ext b g k) = S.σ (S.ext b g (k+1))
      rw [ext_nonpos S b g hk.le,ext_nonpos S b g (by omega),h]
    let U := ht.toFinset ∪ Finset.Icc 0 (m:ℤ)
    have hU : k ∉ U := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hmem|hmem
      · exact (ht.mem_toFinset.mp hmem) hJump
      · exact hk.not_ge (Finset.mem_Icc.mp hmem).1
    have hA := residualCore_based S.C kind ht m
    let B := push (Reidx.shift (m:ℤ)) (f (S.col b g) (w ∘ Reidx.shift m))
    have hB : ∀ J i, i ∈ J → i ≤ 0 → B J = 0 := by
      intro J i hi hi₀
      rw [show B J = f (S.col b g) (w ∘ Reidx.shift m) (J.image (·-(m:ℤ))) from push_shift_apply _ _ _]
      apply hRecent _ _ _ (jumps_col S hb g) (openCuts_shift hw m (by omega)) (i-m) (Finset.mem_image_of_mem (·-(m:ℤ)) hi)
      change w (i-m+m) ≤ w (0+m)-1
      rw [sub_add_cancel,zero_add]
      linarith [hw.strict.monotone hi₀]
    have hF := hf (S.col b g) (S.col b' g) (w ∘ Reidx.shift m) (w' ∘ Reidx.shift m) (-(m:ℤ))
      (jumps_col S hb g) (jumps_col S hb' g) (openCuts_shift hw m (by omega)) (openCuts_shift hw' m (by omega))
      (by omega) (by change w (-(m:ℤ)+m) ≤ w (0+m)-1; rw [neg_add_cancel,zero_add]; linarith)
      (by change w' (-(m:ℤ)+m) ≤ w' (0+m)-1; rw [neg_add_cancel,zero_add,hwEq 0 le_rfl,hwEq m (by omega)]; linarith)
      (fun i hi _ => by simp only [Setting.col,Setting.ext,extLabels,ite_eq_right (by omega : ¬i+(m:ℤ) ≤ 0)])
      (fun i hi _ => (hwEq (i+m) (by omega)).symm)
    have hZ : S.transport (S.ext b g) m w = S.transport (S.ext b' g) m w' := by
      change S.C.z (S.lift L) 0 m w = S.C.z (S.lift (S.ext b' g)) 0 m w'
      rw [ext_eraseClock S hk,lift_eraseClock S,eraseClock_z S.C hk ht hJump]
    have hCore' : residualCoeffForm S kind m (S.ext b' g) w' = residualCore S.C kind (b:=eraseClock k (S.lift L)) w' m := by
      rw [S.residualCoeffForm_eq_core kind m hL' hw',ext_eraseClock S hk,lift_eraseClock S]
    let F := mapHom (algebraMap ℝ D) (S.transport (S.ext b g) m w • A w m) * B
    have hZero (J : Finset ℤ) (hJ : k ∈ J) : F J = 0 := by
      rw [Gr.mul_apply]
      refine Finset.sum_eq_zero fun P _ => ?_
      by_cases hP : k ∈ P
      · rw [Gr.mapHom_apply,Gr.smul_apply,hA.zero _ _ _ hP hU,smul_zero,map_zero,zero_mul,smul_zero]
      · rw [hB _ _ (Finset.mem_sdiff.mpr ⟨hJ,hP⟩) hk.le,mul_zero,smul_zero]
    have hEq : S.integrand m (residualCoeffForm S kind m) f b g w = F := by
      unfold integrand F A B
      rw [S.residualCoeffForm_eq_core kind m hL hw]
      rfl
    rw [hEq]
    by_cases hI : k ∈ I
    · rw [ite_eq_left hI,hZero I hI]
    · rw [ite_eq_right hI,← push_collapse_apply hI F hZero]
      have hFix : push (collapse k) (A w m) = residualCore S.C kind (b:=eraseClock k (S.lift L)) w' m := by
        have he : ∀ i ∈ U, w i = (w' ∘ collapse k) i :=
          fun i hi => (eraseClock_collapse k w (fun e => hU (e ▸ hi))).symm
        have hc := compatible_eraseClock (k:=k) S.C ht
        rw [show A w m = A (w' ∘ collapse k) m from hA.eq w (w' ∘ collapse k) he]
        cases kind
        · exact hc.kernelR (collapse_fixed_nonnegative hk) m 0 le_rfl w'
        · exact hc.kernelS (collapse_fixed_nonnegative hk) m w' (fun i => by rw [collapse_apply]; split <;> omega)
      have hFut : push (collapse k) B = B := by
        apply push_of_support (U:=future m) B (fun i hi => collapse_fixed_nonnegative hk i (Finset.mem_Ioc.mp hi).1.le)
        intro J i hi hn
        by_cases h₀ : i ≤ 0
        · exact hB J i hi h₀
        · have him : m < i := by by_contra! h; exact hn (Finset.mem_Ioc.mpr ⟨by omega,h⟩)
          rw [show B J = f (S.col b g) (w ∘ Reidx.shift m) (J.image (·-(m:ℤ))) from push_shift_apply _ _ _]
          exact hDeg _ _ _ ⟨i-m,Finset.mem_image_of_mem (·-(m:ℤ)) hi,by omega⟩
      unfold F
      rw [map_mul,push_mapHom,push_smul,hFix,hFut,hZ]
      change _ = S.integrand m (residualCoeffForm S kind m) f b' g w' (I.image (collapse k))
      simp only [integrand,hCore',B,pull,hF]
  · have hshort : w m < w 0+2 := lt_of_not_ge hLong
    have hshort' : w' m < w' 0+2 := by rw [hwEq 0 le_rfl,hwEq m (by omega)]; exact hshort
    simp only [integrand,S.residualCoeff_short kind m hL hw hshort,S.residualCoeff_short kind m hL' hw' hshort',
      smul_zero,map_zero,zero_mul,Gr.zero_apply,ite_self]

def ErasesWindowClock (f : Form X D) : Prop :=
  ∀ b v, FiniteJumps b → OpenCuts v → ∀ k < (0:ℤ), b k = b (k+1) → ∀ I,
    (∀ i ∈ I, i < 0) →
    f b v I = if k ∈ I then 0 else f (eraseClock k b) (eraseClock k v) (I.image (collapse k))

theorem residual_term_erasesWindowClock (kind : ResidualKind) (m : ℕ) {f : Form X D}
    (hf : WindowLocal f) (hRecent : RecentOnOpenCuts f)
    (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    (hPast : ∀ L v w, (∀ i ≤ (0:ℤ), v i = w i) → f L v = f L w) :
    ErasesWindowClock (oldPart (S.T m 9 (residualCoeffForm S kind m) f)) := by
  intro b v hb hv k hk h I hI
  rw [oldPart_eq _ _ _ _ (fun i hi => (hI i hi).le)]
  let b' := eraseClock k b
  let v' := eraseClock k v
  have hb' := finiteJumps_eraseClock (k:=k) hb
  have hEq0 : v' 0 = v 0 := ite_eq_right hk.not_ge
  change S.T m 9 (residualCoeffForm S kind m) f b v I = _
  by_cases hmark : k ∈ I
  · rw [ite_eq_left hmark]
    change (∫ᵛ g, simplex (v 0+9) m (S.integrand m (residualCoeffForm S kind m) f b g) v I
      ∂[rowMul; S.W.P (m+1)]) = 0
    rw [← (VectorMeasure.integral_zero (μ := S.W.P (m+1)) (B := rowMul) : _ = (0:D))]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    let F := S.integrand m (residualCoeffForm S kind m) f b g
    let H : (ℤ → ℝ) → Gr D := fun _ => 0
    change (-1:ℤ)^(m*I.card) • simplexRaw (v 0+9) m F v I = 0
    have he : simplexRaw (v 0+9) m F v I = simplexRaw (v 0+9) m H v I := by
      refine simplexRaw_same_cuts (by linarith) rfl I I m _ _ fun w w' hw hw' hs hs' hB he => ?_
      have ht := openCuts_tailFix_chain hv hw hs
      have heq : ∀ i ≤ (m:ℤ), w i = tailFix m w i := fun i hi => (ite_eq_left hi).symm
      rw [show F w = F (tailFix m w) from S.residual_integrand_low kind m hb g hPast _ _ heq]
      exact (S.residual_integrand_eraseClock kind m hf hRecent hDeg hb hk h g ht _).trans
        (ite_eq_left (Finset.mem_union_left _ hmark))
    rw [he,show simplexRaw (v 0+9) m H v = 0 from simplexRaw_eq_zero _ _ _ (fun _ _ _ => rfl) v,Gr.zero_apply,smul_zero]
  · rw [ite_eq_right hmark,oldPart_eq _ _ _ _ (fun i hi => by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      rw [collapse_apply]; split <;> linarith [hI j hj])]
    change (∫ᵛ g, simplex (v 0+9) m (S.integrand m (residualCoeffForm S kind m) f b g) v I
      ∂[rowMul; S.W.P (m+1)]) = ∫ᵛ g, simplex (v' 0+9) m (S.integrand m (residualCoeffForm S kind m) f b' g) v' (I.image (collapse k))
      ∂[rowMul; S.W.P (m+1)]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    let F := S.integrand m (residualCoeffForm S kind m) f b g
    let H := S.integrand m (residualCoeffForm S kind m) f b' g
    have hCard := Finset.card_image_of_injOn (s:=I) (f:=collapse k) (fun i hi j hj e =>
      collapse_injOn k (fun h => hmark (h ▸ hi)) (fun h => hmark (h ▸ hj)) e)
    change (-1:ℤ)^(m*I.card) • simplexRaw (v 0+9) m F v I =
      (-1:ℤ)^(m*(I.image (collapse k)).card) • simplexRaw (v' 0+9) m H v' (I.image (collapse k))
    rw [hCard,hEq0]
    congr 1
    refine simplexRaw_same_cuts (by linarith) hEq0 I (I.image (collapse k)) m _ _ fun w w' hw hw' hs _ hB he => ?_
    have ht := openCuts_tailFix_chain hv hw hs
    have heq : ∀ i ≤ (m:ℤ), w i = tailFix m w i := fun i hi => (ite_eq_left hi).symm
    have heq' : ∀ i ≤ (m:ℤ), w' i = eraseClock k (tailFix m w) i := by
      intro i hi
      by_cases h₀ : i ≤ 0
      · rw [hw'.1 i (Or.inl h₀)]
        unfold v' eraseClock
        split_ifs with h'
        · rw [← heq (i-1) (by omega),hw.1 (i-1) (Or.inl (by omega))]
        · rw [← heq i (by omega),hw.1 i (Or.inl h₀)]
      · rw [show eraseClock k (tailFix m w) i = tailFix m w i from ite_eq_right (by omega),← heq i hi]
        exact he i (by omega) hi
    have hFuture : (future m).image (collapse k) = future m :=
      (Finset.image_congr (fun i hi => collapse_fixed_nonnegative hk i (Finset.mem_Ioc.mp hi).1.le)).trans Finset.image_id
    have hK : k ∉ I ∪ future m := by
      simp only [Finset.mem_union,not_or]
      exact ⟨hmark,fun h => hk.not_ge (Finset.mem_Ioc.mp h).1.le⟩
    rw [show F w = F (tailFix m w) from S.residual_integrand_low kind m hb g hPast _ _ heq,
      show H w' = H (eraseClock k (tailFix m w)) from S.residual_integrand_low kind m hb' g hPast _ _ heq']
    have hd := S.residual_integrand_eraseClock kind m hf hRecent hDeg hb hk h g ht (I ∪ future m)
    rw [ite_eq_right hK,Finset.image_union,hFuture] at hd
    exact hd

end Bost.Index.Setting
