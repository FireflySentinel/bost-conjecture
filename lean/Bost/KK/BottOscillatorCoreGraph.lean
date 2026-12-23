module
public import Bost.KK.BottOscillatorLadder
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Set Topology
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]

abbrev GraphIndex := Level × Occupation

def coreGraph : Submodule 𝕜 (ActualSpace 𝕜 × ActualSpace 𝕜) :=
  Submodule.span 𝕜 (Set.range fun a : GraphIndex => (actualTensor 𝕜 a.1 (spinVector 𝕜 a.2),coreB 𝕜 a.1 a.2))

theorem coreGraph_basis (α : Level) (s : Occupation) :
    (actualTensor 𝕜 α (spinVector 𝕜 s),coreB 𝕜 α s) ∈ coreGraph 𝕜 :=
  Submodule.subset_span ⟨(α,s),rfl⟩

theorem coreGraph_readout {p : ActualSpace 𝕜 × ActualSpace 𝕜} (hp : p ∈ coreGraph 𝕜) (n : Level) :
    actualEquiv 𝕜 p.2 n=blockOperator 𝕜 n (actualEquiv 𝕜 p.1 n) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨⟨α,s⟩,rfl⟩ := hp
    rw [actualEquiv_coreB,actualEquiv_basis]
    by_cases h : n=excitation α s
    · subst n; rw [oscVector,lp.single_apply_self,lp.single_apply_self]
    · rw [oscVector,lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,map_zero]
  | zero => simp
  | add p q hp hq ih ih' => simp only [Prod.snd_add,Prod.fst_add,map_add,lp.coeFn_add,Pi.add_apply,ih,ih']
  | smul a p hp ih =>
    change actualEquiv 𝕜 (a • p.2) n = blockOperator 𝕜 n (actualEquiv 𝕜 (a • p.1) n)
    rw [map_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_smul,Pi.smul_apply,map_smul,ih]

theorem coreGraph_second_basis (α : Level) (s : Occupation) :
    (coreB 𝕜 α s, (energy (excitation α s):𝕜) • actualTensor 𝕜 α (spinVector 𝕜 s)) ∈ coreGraph 𝕜 := by
  have he (i : Fin 8) := eigenSign_span 𝕜 (eigenSign_Xop 𝕜 s i _ (eigenSign_spinVector 𝕜 s))
  choose k hk using he
  let v : ActualSpace 𝕜 := ∑ i : Fin 8, (weight 𝕜 (excitation α s) i * k i) • coreB 𝕜 (ladderLevel α s i) (toggle s i)
  have h : (coreB 𝕜 α s,v) ∈ coreGraph 𝕜 := by
    have hmem : (∑ i : Fin 8, (weight 𝕜 (excitation α s) i * k i) •
        (actualTensor 𝕜 (ladderLevel α s i) (spinVector 𝕜 (toggle s i)),coreB 𝕜 (ladderLevel α s i) (toggle s i))) ∈ coreGraph 𝕜 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coreGraph_basis 𝕜 _ _)
    have heq : (∑ i : Fin 8, (weight 𝕜 (excitation α s) i * k i) •
        (actualTensor 𝕜 (ladderLevel α s i) (spinVector 𝕜 (toggle s i)),coreB 𝕜 (ladderLevel α s i) (toggle s i))) = (coreB 𝕜 α s,v) := by
      apply Prod.ext
      · simp only [Prod.fst_sum,coreB]
        apply Finset.sum_congr rfl
        intro i _
        rw [hk i,actualTensor_smul,smul_smul]
        rfl
      · rw [Prod.snd_sum]
        exact Finset.sum_congr rfl fun _ _ => rfl
    rwa [heq] at hmem
  have hv : v=(energy (excitation α s):𝕜) • actualTensor 𝕜 α (spinVector 𝕜 s) := by
    apply (actualEquiv 𝕜).injective
    rw [map_smul,actualEquiv_basis]
    apply lp.ext
    funext n
    rw [lp.coeFn_smul,Pi.smul_apply]
    have hr := coreGraph_readout 𝕜 h n
    change actualEquiv 𝕜 v n=blockOperator 𝕜 n (actualEquiv 𝕜 (coreB 𝕜 α s) n) at hr
    rw [hr,actualEquiv_coreB]
    by_cases hn : n=excitation α s
    · subst n; rw [lp.single_apply_self,oscVector,lp.single_apply_self,blockOperator_square]
    · rw [lp.single_apply_ne _ _ _ hn,oscVector,lp.single_apply_ne _ _ _ hn,map_zero,smul_zero]
  rwa [← hv]

theorem coreGraph_QR_basis (a : ℝ) (ha : 0<a) (α : Level) (s : Occupation) :
    (actualQ 𝕜 a ha (actualTensor 𝕜 α (spinVector 𝕜 s)),actualR 𝕜 a ha (actualTensor 𝕜 α (spinVector 𝕜 s))) ∈ coreGraph 𝕜 := by
  rw [actualQ_core,actualR_core,RCLike.real_smul_eq_coe_smul (K:=𝕜),RCLike.real_smul_eq_coe_smul (K:=𝕜)]
  exact Submodule.smul_mem _ _ (coreGraph_basis 𝕜 α s)

theorem coreGraph_RB_basis (a : ℝ) (ha : 0<a) (α : Level) (s : Occupation) :
    (actualR 𝕜 a ha (actualTensor 𝕜 α (spinVector 𝕜 s)),
      ((1 : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜)-a^2 • actualQ 𝕜 a ha) (actualTensor 𝕜 α (spinVector 𝕜 s))) ∈ coreGraph 𝕜 := by
  let z := actualTensor 𝕜 α (spinVector 𝕜 s)
  let E := energy (excitation α s)
  have hd : 0<a^2+E := by linarith [sq_pos_of_pos ha,energy_nonneg (excitation α s)]
  have he : ((1:ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜)-a^2 • actualQ 𝕜 a ha) z =
      (((a^2+E)⁻¹:ℝ):𝕜) • ((E:𝕜) • z) := by
    change z-a^2 • actualQ 𝕜 a ha z=_
    rw [show actualQ 𝕜 a ha z=(a^2+E)⁻¹ • z from actualQ_core 𝕜 a ha α s]
    rw [smul_smul,RCLike.real_smul_eq_coe_smul (K:=𝕜),smul_smul]
    calc
      _ = ((1:𝕜)-((a^2*(a^2+E)⁻¹:ℝ):𝕜)) • z := by rw [sub_smul,one_smul]
      _ = _ := by
        congr 1
        exact_mod_cast (show 1-a^2*(a^2+E)⁻¹=(a^2+E)⁻¹*E by field_simp; ring)
  change (actualR 𝕜 a ha z,((1:ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜)-a^2 • actualQ 𝕜 a ha) z) ∈ _
  rw [he,show actualR 𝕜 a ha z=(a^2+E)⁻¹ • coreB 𝕜 α s from actualR_core 𝕜 a ha α s,RCLike.real_smul_eq_coe_smul (K:=𝕜)]
  exact Submodule.smul_mem _ _ (coreGraph_second_basis 𝕜 α s)

end Bost.KK.BottOscillator

namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]

theorem coreGraph_closure_of_basis (T : ActualSpace 𝕜 →L[𝕜] (ActualSpace 𝕜 × ActualSpace 𝕜))
    (hb : ∀ α s,T (actualTensor 𝕜 α (spinVector 𝕜 s)) ∈ coreGraph 𝕜) (x : ActualSpace 𝕜) :
    T x ∈ closure (coreGraph 𝕜 : Set (ActualSpace 𝕜 × ActualSpace 𝕜)) := by
  have hs : ∀ z ∈ Submodule.span 𝕜 (Set.range (actualBasis 𝕜)), T z ∈ coreGraph 𝕜 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨α,s⟩,rfl⟩ := hz
      rw [actualBasis_apply]
      exact hb α s
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul a x hx hh => rw [map_smul]; exact Submodule.smul_mem _ _ hh
  have hc : IsClosed (T ⁻¹' closure (coreGraph 𝕜 : Set (ActualSpace 𝕜 × ActualSpace 𝕜))) := isClosed_closure.preimage T.continuous
  have hsub : (Submodule.span 𝕜 (Set.range (actualBasis 𝕜)) : Set (ActualSpace 𝕜)) ⊆ T ⁻¹' closure (coreGraph 𝕜 : Set _) :=
    fun z hz => subset_closure (hs z hz)
  have hx : x∈closure (Submodule.span 𝕜 (Set.range (actualBasis 𝕜)) : Set (ActualSpace 𝕜)) := by
    rw [← Submodule.topologicalClosure_coe,(actualBasis 𝕜).dense_span]
    exact Submodule.mem_top
  exact closure_minimal hsub hc hx

theorem actualQR_mem_coreGraph_closure (a : ℝ) (ha : 0<a) (x : ActualSpace 𝕜) :
    (actualQ 𝕜 a ha x,actualR 𝕜 a ha x) ∈ closure (coreGraph 𝕜 : Set (ActualSpace 𝕜 × ActualSpace 𝕜)) :=
  coreGraph_closure_of_basis 𝕜 ((actualQ 𝕜 a ha).prod (actualR 𝕜 a ha)) (coreGraph_QR_basis 𝕜 a ha) x

theorem actualRB_mem_coreGraph_closure (a : ℝ) (ha : 0<a) (x : ActualSpace 𝕜) :
    (actualR 𝕜 a ha x,((1 : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜)-a^2 • actualQ 𝕜 a ha) x) ∈
      closure (coreGraph 𝕜 : Set (ActualSpace 𝕜 × ActualSpace 𝕜)) :=
  coreGraph_closure_of_basis 𝕜 ((actualR 𝕜 a ha).prod (1-a^2 • actualQ 𝕜 a ha)) (coreGraph_RB_basis 𝕜 a ha) x

end Bost.KK.BottOscillator
