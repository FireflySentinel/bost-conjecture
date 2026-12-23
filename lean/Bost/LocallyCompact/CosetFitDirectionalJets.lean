module

public import Bost.LocallyCompact.CosetFitJets
public import Bost.LocallyCompact.CosetFittedField
public import Bost.LocallyCompact.CosetFieldVelocity

@[expose] public section

noncomputable section
open Set Filter Function Metric
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An

variable {G : Type*} [Group G]

omit [Group G] in
theorem dirD_comp_scoreLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (hF : ContDiff ℝ ∞ F) (L : (G →₀ ℝ) →ₗ[ℝ] E)
    (J : List (G →₀ ℝ)) (P : G →₀ ℝ) :
    dirD (fun P (_ : Unit) => F (L P)) J P () =
      iteratedFDeriv ℝ J.length F (L P) (fun j => L (J.get j)) := by
  induction J generalizing P with
  | nil => simp only [dirD,List.length_nil,iteratedFDeriv_zero_apply]
  | cons u J ih =>
    simp only [dirD,ih,List.length_cons]
    let H := fun z => iteratedFDeriv ℝ J.length F z (fun j => L (J.get j))
    have hlen : (J.length:ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top J.length)
    have Hd : Differentiable ℝ (iteratedFDeriv ℝ J.length F) := ContDiff.differentiable_iteratedFDeriv hlen hF
    have hdiff : Differentiable ℝ H := Hd.continuousMultilinear_apply_const _
    have he : (fun t : ℝ => iteratedFDeriv ℝ J.length F (L (P+t • u)) (fun j => L (J.get j))) =
        H ∘ (fun t : ℝ => L P+t • L u) := by
      funext t
      simp only [map_add,map_smul,Function.comp_apply,H]
    rw [he]
    have hline : HasDerivAt (fun t : ℝ => L P+t • L u) (L u) 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (L u)).const_add (L P)
    have hd := (hdiff (L P)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [hd.deriv,DifferentiableAt.iteratedFDeriv_succ_apply_left' (Hd (L P))]
    rfl

variable {X : Type*} [PseudoMetricSpace X] [MulAction G X]

def centreScoreLinear (r : ℝ) (o : X) (S : Finset X) : (G →₀ ℝ) →ₗ[ℝ] (S → ℝ) :=
  (Finsupp.linearCombination ℝ (fun x : X => fun y : S => centreWindow r x y.1)) ∘ₗ
    Finsupp.lmapDomain ℝ ℝ (fun g : G => g • o)

theorem centreScoreLinear_apply (r : ℝ) (o : X) (S : Finset X) (P : G →₀ ℝ) (y : S) :
    centreScoreLinear r o S P y = centreScore r (P.mapDomain (fun g => g • o)) y.1 := by
  simp only [centreScoreLinear,LinearMap.comp_apply,Finsupp.lmapDomain_apply,Finsupp.linearCombination_apply,centreScore,
    Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem norm_centreScoreLinear_jump_le (r : ℝ) (o : X) (S : Finset X) (g h : G) :
    ‖centreScoreLinear r o S (jump g h)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y => ?_
  simp only [centreScoreLinear,jump,map_sub,Pi.sub_apply,LinearMap.comp_apply,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Finsupp.linearCombination_single,one_smul,Real.norm_eq_abs]
  exact centreWindow_diff_le_one r _ _ _

private theorem scoreTable_norm_one_bound (r : ℝ) (S C : Finset X) (v : Option C → ℝ) (i : S) :
    |scoreTable r S C v i| ≤ ∑ j, |v j| := by
  unfold scoreTable
  change |∑ j : C, v (some j) * centreWindow r j.1 i.1| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun j => |v (some j)|) ?_).trans ?_)
  · intro j _
    rw [abs_mul,abs_of_nonneg (centreWindow_nonneg _ _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (centreWindow_le_one _ _ _)
  · rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (abs_nonneg _)

theorem exists_cosetLocalFit_directionalJet_bound (m : ℕ) :
    ∃ C : ℝ, ∃ d : ℕ, 1 ≤ C ∧ ∀ {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
      {r Λ : ℝ} (hr : 0 < r), 1 ≤ Λ →
      ∀ (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
      (o : X) (z : X) (P : G →₀ ℝ) (js : List (G × G)), js.length = m →
      ∀ i : Option (finiteScoreBall h₆ z),
        |dirD (fun P i => cosetLocalFit hr Λ h₄ h₆
          (P.mapDomain (· • o)) z i) (js.map fun j => jump j.1 j.2) P i| ≤
          C*(1+Λ)^d*cosetLocalFit hr Λ h₄ h₆ (P.mapDomain (· • o)) z i := by
  obtain ⟨C,d,hC,hfit⟩ := exists_entropyMinimizer_relative_jet_bound m
  refine ⟨C,d,hC,fun {G X} _ _ _ {r Λ} hr hΛ h₄ h₆ o z P js hm i => ?_⟩
  subst m
  let S := finiteScoreBall h₄ z
  let C₆ := finiteScoreBall h₆ z
  let : Fact (0 < 4*r) := ⟨by positivity⟩
  let T := scoreTable r S C₆
  let L := centreScoreLinear (G := G) r o S
  let J := js.map (fun j => jump j.1 j.2)
  let x := L P
  let F := fun s => entropyMinimizer Λ T s i
  have hΛ' := zero_lt_one.trans_le hΛ
  have hF := (contDiff_pi.mp (contDiff_entropyMinimizer hΛ' T)) i
  have hq : 0 < F x := entropy_fit_pos hΛ' T x (entropyMinimizer Λ T x)
    (entropyMinimizer_mem Λ T x) (entropyMinimizer_isMinOn Λ T x) i
  have he (P : G →₀ ℝ) : cosetLocalFit hr Λ h₄ h₆ (P.mapDomain (· • o)) z i = F (L P) := by
    have he' : (fun j : S => centreScore r (P.mapDomain (· • o)) j.1) = L P :=
      funext fun j => (centreScoreLinear_apply r o S P j).symm
    change entropyMinimizer Λ T (fun j : S => centreScore r (P.mapDomain (· • o)) j.1) i = entropyMinimizer Λ T (L P) i
    rw [he']
  have hE : ∀ P, dirD (fun P i => cosetLocalFit hr Λ h₄ h₆ (P.mapDomain (· • o)) z i) J P i =
      dirD (fun P (_ : Unit) => F (L P)) J P () := by
    intro P
    induction J generalizing P with
    | nil => exact he P
    | cons a J ih => simp only [dirD,ih]
  rw [hE,dirD_comp_scoreLinear F hF L J P,he]
  have hn : ‖iteratedFDeriv ℝ J.length (fun s => F s/F x) x‖ ≤ C*(1+Λ)^d := by
    have hlen : J.length = js.length := List.length_map _
    rw [hlen]
    exact hfit hΛ T (scoreTable_norm_one_bound r S C₆) x i
  have hv (j : Fin J.length) : ‖L (J.get j)‖ ≤ 1 := by
    let a := js.get ⟨j.val,by simpa [J] using j.isLt⟩
    simpa only [J,List.get_eq_getElem,List.getElem_map,a,L] using norm_centreScoreLinear_jump_le r o S a.1 a.2
  have hprod : (∏ j, ‖L (J.get j)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hv j)
  have hd := ContinuousMultilinearMap.le_of_opNorm_le hn (fun j => L (J.get j))
  have ha : iteratedFDeriv ℝ J.length (fun s => F s/F x) x = (F x)⁻¹ • iteratedFDeriv ℝ J.length F x := by
    have he' : (fun s => F s/F x) = fun s => (F x)⁻¹ • F s := funext fun s => div_eq_inv_mul _ _
    rw [he',iteratedFDeriv_const_smul_apply' (hF.of_le (by simp : (J.length:ℕ∞ω) ≤ ∞)).contDiffAt]
  rw [ha] at hd
  change |(F x)⁻¹*iteratedFDeriv ℝ J.length F x (fun j => L (J.get j))| ≤ _ at hd
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hq.le),← div_eq_inv_mul] at hd
  exact ((div_le_iff₀ hq).mp (hd.trans (mul_le_of_le_one_right (by positivity) hprod))).trans_eq (by ring)

end Bost.LocallyCompact
