module

public import Bost.LocallyCompact.HaarEquivariantQuasicentral
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra

namespace Bost.LocallyCompact

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ]


private theorem sqrtOneSub_sub_one_mem_ideal (J : OAI.Pureness.ClosedStarIdeal A)
    {p : A} (hp : p ∈ J.ideal) (hp₁ : p ≤ 1) : CFC.sqrt (1-p)-1 ∈ J.ideal := by
  let s := CFC.sqrt (1-p)
  obtain ⟨u,hu⟩ := (IsStrictlyPositive.of_le isStrictlyPositive_one
    (le_add_of_nonneg_right (CFC.sqrt_nonneg (1-p)))).isUnit
  have h : (u : A)*(s-1)= -p := by
    rw [show (u : A)=1+s from hu]
    calc
      _ = s*s-1 := by noncomm_ring
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hp₁)]; abel
  have h' : (↑u⁻¹ : A)*((u : A)*(s-1)) ∈ J.ideal :=
    J.ideal.mul_mem_left _ _ (h.symm ▸ J.ideal.neg_mem hp)
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using h'

omit [PartialOrder A] [StarOrderedRing A] in
private theorem norm_mul_le_of_norm_left_le_one (x y : A) (hx : ‖x‖ ≤ 1) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _))

omit [PartialOrder A] [StarOrderedRing A] in
private theorem norm_mul_le_of_norm_right_le_one (x y : A) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_one _))

omit [T2Space G] in
include μ in
theorem exists_haarEquivariantQuasicentralContraction_above (J : OAI.Pureness.ClosedStarIdeal A)
    (hJ : ∀ g a, a ∈ J.ideal → α g a ∈ J.ideal)
    {K : Set G} (hK : IsCompact K) (F W : Finset A) (hW : ∀ x ∈ W, x ∈ J.ideal)
    {p : A} (hp : p ∈ J.ideal) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ J.ideal, p ≤ v ∧ v ≤ 1 ∧
      (∀ g ∈ K, ‖α g v-v‖ < ε) ∧ (∀ b ∈ F, ‖b*v-v*b‖ < ε) ∧ (∀ x ∈ W, ‖x-v*x‖ < ε) := by
  classical
  let s := CFC.sqrt (1-p)
  let δ := ε/6
  let k (b : A) := b*s-s*b
  let d (g : G) := α g s-s
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hs₀ : 0 ≤ s := CFC.sqrt_nonneg _
  have hs₁ : ‖s‖ ≤ 1 := by
    rw [show s=CFC.sqrt (1-p) from rfl,CFC.norm_sqrt _ (sub_nonneg.mpr hp₁)]
    exact Real.sqrt_le_one.mpr
      ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr hp₁)).mpr (sub_le_self _ hp₀))
  have hs₂ : s*s = 1-p := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hp₁)
  have hsJ : s-1 ∈ J.ideal := sqrtOneSub_sub_one_mem_ideal J hp hp₁
  have hk (b : A) : k b ∈ J.ideal := by
    have he : k b = b*(s-1)-(s-1)*b := by unfold k; noncomm_ring
    rw [he]
    exact J.ideal.sub_mem (J.ideal.mul_mem_left _ _ hsJ) (J.ideal.mul_mem_right _ _ hsJ)
  have hd (g : G) : d g ∈ J.ideal := by
    simpa only [map_sub,map_one,sub_sub_sub_cancel_right] using J.ideal.sub_mem (hJ g _ hsJ) hsJ
  have hds (g : G) : star (d g)=d g := by
    simp only [d,star_sub,← IsometricAction.PreservesStar.map_star (α := α), (IsSelfAdjoint.of_nonneg hs₀).star_eq]
  have hS : IsCompact (d '' K) :=
    hK.image ((IsometricAction.StronglyContinuous.continuous_orbit (α := α) s).sub continuous_const)
  obtain ⟨D,hD,hDf,hCover⟩ := hS.finite_cover_balls hδ
  let W₀ := W.image (s * ·) ∪ F.image k ∪ F.image (star ∘ k)
  let W' := W₀ ∪ hDf.toFinset
  have hW' (x : A) (hx : x ∈ W') : x ∈ J.ideal := by
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
          exact J.ideal.mul_mem_left _ _ (hW y hy)
        · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
          exact hk b
      · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
        exact J.star_mem (hk b)
    · obtain ⟨g,_,rfl⟩ := hD (hDf.mem_toFinset.mp h)
      exact hd g
  obtain ⟨a,ha,ha₀,ha₁,hαa,hComm,hApprox⟩ :=
    exists_haarEquivariantQuasicentralContraction α μ J hJ hK F W' hW' hδ
  let v := p+s*a*s
  have hV : 1-v=s*(1-a)*s := by
    change 1-(p+s*a*s) = _
    rw [show s*(1-a)*s=s*s-s*a*s by noncomm_ring,hs₂]
    abel
  have hv : v ∈ J.ideal := J.ideal.add_mem hp (J.ideal.mul_mem_right _ _ (J.ideal.mul_mem_left _ _ ha))
  have hA : ‖1-a‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr ha₁)).mpr (sub_le_self _ ha₀)
  have hApproxLeft (x : A) (hx : x ∈ W') : ‖(1-a)*x‖ < δ := by
    rw [sub_mul,one_mul]
    exact hApprox x hx
  refine ⟨v,hv,le_add_of_nonneg_right (conjugate_nonneg_of_nonneg ha₀ hs₀),
    sub_nonneg.mp (hV.symm ▸ conjugate_nonneg_of_nonneg (sub_nonneg.mpr ha₁) hs₀),?_,?_,?_⟩
  · intro g hg
    have hg' : d g ∈ d '' K := ⟨g,hg,rfl⟩
    obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hCover hg')
    have hdy : ‖d g-y‖ < δ := by simpa only [Metric.mem_ball,dist_eq_norm] using hy'
    have hE : ‖(1-a)*d g‖ < δ+δ := by
      rw [show (1-a)*d g=(1-a)*(d g-y)+(1-a)*y by noncomm_ring]
      exact (norm_add_le _ _).trans_lt (add_lt_add
        ((norm_mul_le_of_norm_left_le_one _ _ hA).trans_lt hdy)
        (hApproxLeft _ (Finset.mem_union_right _ (hDf.mem_toFinset.mpr hy))))
    have hE' : ‖d g*(1-a)‖ < δ+δ := by
      rw [← norm_star,star_mul,star_sub,star_one,(IsSelfAdjoint.of_nonneg ha₀).star_eq,hds]
      exact hE
    let r := α g s
    have hr : ‖r‖ ≤ 1 := (α.norm_apply g s).trans_le hs₁
    have hErr : α g v-v = -(d g*(1-a)*r+r*(a-α g a)*r+s*((1-a)*d g)) := by
      calc
        _ = -(α g (1-v)-(1-v)) := by rw [map_sub,map_one]; abel
        _ = _ := by rw [hV,map_mul,map_mul,map_sub,map_one]; unfold r d; noncomm_ring
    rw [hErr,norm_neg]
    have h₁ := (norm_mul_le_of_norm_right_le_one _ r hr).trans_lt hE'
    have h₂ : ‖r*(a-α g a)*r‖ < δ :=
      (norm_mul_le_of_norm_right_le_one _ _ hr).trans_lt ((norm_mul_le_of_norm_left_le_one _ _ hr).trans_lt
        (by rw [norm_sub_rev]; exact hαa g hg))
    have h₃ := (norm_mul_le_of_norm_left_le_one s _ hs₁).trans_lt hE
    exact ((norm_add_le _ _).trans_lt (add_lt_add ((norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)) h₃)).trans
      (by unfold δ; linarith)
  · intro b hb
    have h₁ : k b ∈ W' := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)))
    have h₂ : star (k b) ∈ W' := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (star ∘ k) hb))
    have hleft := hApproxLeft _ h₁
    have hright : ‖k b*(1-a)‖ < δ := by
      rw [← norm_star,star_mul,star_sub,star_one,(IsSelfAdjoint.of_nonneg ha₀).star_eq]
      exact hApproxLeft _ h₂
    have hB : b*v-v*b = -((k b*(1-a))*s - (s*(b*a-a*b))*s + s*((1-a)*k b)) := by
      calc
        _ = -(b*(1-v)-(1-v)*b) := by noncomm_ring
        _ = _ := by rw [hV]; unfold k; noncomm_ring
    rw [hB,norm_neg]
    have h₃ := (norm_mul_le_of_norm_right_le_one _ s hs₁).trans_lt hright
    have h₄ := (norm_mul_le_of_norm_right_le_one (s*(b*a-a*b)) s hs₁).trans_lt
      ((norm_mul_le_of_norm_left_le_one s _ hs₁).trans_lt (hComm b hb))
    have h₅ := (norm_mul_le_of_norm_left_le_one s _ hs₁).trans_lt hleft
    exact ((norm_add_le _ _).trans_lt (add_lt_add ((norm_sub_le _ _).trans_lt (add_lt_add h₃ h₄)) h₅)).trans
      (by unfold δ; linarith)
  · intro x hx
    have h : s*x ∈ W' := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
    rw [show x-v*x=(1-v)*x by noncomm_ring,hV,mul_assoc,mul_assoc]
    exact ((norm_mul_le_of_norm_left_le_one s _ hs₁).trans_lt (hApproxLeft _ h)).trans (by unfold δ; linarith)

omit [T2Space G] in
include μ in
theorem exists_haarMonotoneQuasicentralSequence (J : OAI.Pureness.ClosedStarIdeal A)
    (hJ : ∀ g a, a ∈ J.ideal → α g a ∈ J.ideal) (K : ℕ → Set G) (hK : ∀ n, IsCompact (K n))
    (F W : ℕ → Finset A) (hW : ∀ n x, x ∈ W n → x ∈ J.ideal) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ u : ℕ → A, u 0=0 ∧ Monotone u ∧ (∀ n, u n ∈ J.ideal ∧ 0 ≤ u n ∧ u n ≤ 1) ∧
      (∀ n g, g ∈ K n → ‖α g (u (n+1))-u (n+1)‖ < δ n) ∧
      (∀ n b, b ∈ F n → ‖b*u (n+1)-u (n+1)*b‖ < δ n) ∧
      (∀ n x, x ∈ W n → ‖x-u (n+1)*x‖ < δ n) := by
  let V := {p : A // p ∈ J.ideal ∧ 0 ≤ p ∧ p ≤ 1}
  have hNext (n : ℕ) (p : V) : ∃ v : V, p.val ≤ v.val ∧
      (∀ g ∈ K n, ‖α g v.val-v.val‖ < δ n) ∧
      (∀ b ∈ F n, ‖b*v.val-v.val*b‖ < δ n) ∧ (∀ x ∈ W n, ‖x-v.val*x‖ < δ n) := by
    obtain ⟨v,hv,hpv,hv₁,hα,hF,hW'⟩ := exists_haarEquivariantQuasicentralContraction_above α μ J hJ
      (hK n) (F n) (W n) (hW n) p.property.1 p.property.2.1 p.property.2.2 (hδ n)
    exact ⟨⟨v,hv,p.property.2.1.trans hpv,hv₁⟩,hpv,hα,hF,hW'⟩
  let U : ℕ → V := Nat.rec ⟨0,J.ideal.zero_mem,le_rfl,zero_le_one⟩ (fun n p => (hNext n p).choose)
  have hStep (n : ℕ) := (hNext n (U n)).choose_spec
  exact ⟨fun n => (U n).val,rfl,monotone_nat_of_le_succ (fun n => (hStep n).1),
    fun n => (U n).property,fun n => (hStep n).2.1,fun n => (hStep n).2.2.1,fun n => (hStep n).2.2.2⟩

end Bost.LocallyCompact
