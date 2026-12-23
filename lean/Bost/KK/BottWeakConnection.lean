module

public import Bost.KK.BottWeakConnectionBase
public import Bost.KK.BottWeakConnectionIntegral
public import Bost.KK.BottConnectionCorrection
public import Bost.KK.BottConnectionAnalytic

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.L2Operator Kronecker SchwartzMap ContDiff BoundedContinuousFunction
namespace Bost.KK.BottConnection
open BottDirac BottOscillator BottClifford Amenable BottResolvent
variable (𝕜 : Type) [RCLike 𝕜]

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem inputPotential_memLp (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜)
    (hf : HasCompactSupport f) (u : SpinSC 𝕜) :
    MemLp (fun x : Euc=>potential 𝕜 x (inputValue 𝕜 w f u x)) 2 volume := by
  have hc : Continuous (fun x : Euc=>potential 𝕜 x (inputValue 𝕜 w f u x)) := by
    unfold potential
    exact continuous_finsetSum _ fun i _=>(continuous_coord i).smul ((Xop 𝕜 i).continuous.comp (inputValue_continuous 𝕜 w f u))
  have hs : HasCompactSupport (fun x : Euc=>potential 𝕜 x (inputValue 𝕜 w f u x)) := by
    apply (inputValue_compactSupport 𝕜 w f hf u).mono
    intro x hx
    by_contra hn
    have he : inputValue 𝕜 w f u x=0 := Function.notMem_support.mp hn
    apply hx
    change potential 𝕜 x (inputValue 𝕜 w f u x)=0
    rw [he]
    simp [potential]
  exact hc.memLp_of_hasCompactSupport hs

theorem weak_pairing_finite (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜)
    (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) (ε : 𝕜)
    (hw : betaGamma 𝕜 w=ε • w) (u : SpinSC 𝕜)
    (S : Finset CoreIndex) (c : CoreIndex→𝕜) :
    WeakGraph (inject 𝕜 w f) (correctionOperator 𝕜 w f hf hs ε)
      (spinEmbed 𝕜 u,(-ε) • spinEmbed 𝕜 (spinDeriv 𝕜 u))
      (coreVector 𝕜 S c,coreBVector 𝕜 S c) := by
  let v := inputValue 𝕜 w f u
  let dv (i : Fin 8) := inputPartial 𝕜 w f (derivativeBCF 𝕜 f hf hs i) u i
  let t := inputValue 𝕜 w f (spinDeriv 𝕜 u)
  let k := correctionValue 𝕜 w f hf hs ε u
  let b (x : Eu 8) := potential 𝕜 x (v x)+∑ i : Fin 8,Yop 𝕜 i (dv i x)
  have hv : MemLp v 2 volume := inputValue_memLp 𝕜 w f hf u
  have hdv (i : Fin 8) : MemLp (dv i) 2 volume := inputPartial_memLp 𝕜 w f _ hf (derivativeBCF_compactSupport 𝕜 f hf hs i) u i
  have hV (i : Fin 8) (x : Eu 8) : HasLineDerivAt ℝ v (dv i x) x (EuclideanSpace.single i 1) :=
    by
      rw [← EuclideanSpace.basisFun_apply]
      exact inputValue_hasLineDerivAt 𝕜 w f _ u i x (derivativeBCF_hasLineDerivAt 𝕜 f hf hs i x)
  have hpv : MemLp (fun x : Eu 8=>potential 𝕜 x (v x)) 2 volume := inputPotential_memLp 𝕜 w f hf u
  have ht : MemLp t 2 volume := inputValue_memLp 𝕜 w f hf (spinDeriv 𝕜 u)
  have hb : MemLp b 2 volume := hpv.add (memLp_finsetSum _ (fun i _=>memLp_Yop 𝕜 (hdv i) i))
  have he (x : Eu 8) : b x=k x+(-ε) • t x := inputPointB 𝕜 w f hf hs ε hw u x
  have hkt : MemLp (fun x=> (-ε) • t x) 2 volume := by
    change MemLp ((-ε) • t) 2 volume
    exact ht.const_smul (-ε)
  have hk : MemLp k 2 volume := (hb.sub hkt).ae_eq (ae_of_all _ fun x=>by
    change b x-(-ε) • t x=k x
    rw [he,add_sub_cancel_right])
  have hB : (∫ x,⟪pointB 𝕜 S c x,v x⟫_𝕜)=∫ x,⟪coreSection 𝕜 S c x,b x⟫_𝕜 :=
    core_weak_integral 𝕜 S c v dv hv hdv hV hpv
  have h1 : ⟪coreBVector 𝕜 S c,inject 𝕜 w f (spinEmbed 𝕜 u)⟫_𝕜 =
      ∫ x,⟪pointB 𝕜 S c x,v x⟫_𝕜 :=
    fullInner_integral 𝕜 (coreBVector_ae 𝕜 S c) (inputValue_ae 𝕜 w f u)
  have h2 : ⟪coreVector 𝕜 S c,inject 𝕜 w f (spinEmbed 𝕜 (spinDeriv 𝕜 u))⟫_𝕜 =
      ∫ x,⟪coreSection 𝕜 S c x,t x⟫_𝕜 :=
    fullInner_integral 𝕜 (coreVector_ae 𝕜 S c) (inputValue_ae 𝕜 w f (spinDeriv 𝕜 u))
  have h3 : ⟪coreVector 𝕜 S c,correctionOperator 𝕜 w f hf hs ε (spinEmbed 𝕜 u)⟫_𝕜 =
      ∫ x,⟪coreSection 𝕜 S c x,k x⟫_𝕜 :=
    fullInner_integral 𝕜 (coreVector_ae 𝕜 S c) (correctionOperator_ae 𝕜 w f hf hs ε u)
  have hki := inner_integrable_spin 𝕜 (coreSection_memLp 𝕜 S c) hk
  have hti := inner_integrable_spin 𝕜 (coreSection_memLp 𝕜 S c) ht
  have hsplit : (∫ x,⟪coreSection 𝕜 S c x,b x⟫_𝕜) =
      (∫ x,⟪coreSection 𝕜 S c x,k x⟫_𝕜) + (-ε)*(∫ x,⟪coreSection 𝕜 S c x,t x⟫_𝕜) := by
    rw [show (fun x=>⟪coreSection 𝕜 S c x,b x⟫_𝕜) =
        (fun x=>⟪coreSection 𝕜 S c x,k x⟫_𝕜+(-ε)*⟪coreSection 𝕜 S c x,t x⟫_𝕜) from
      funext fun x=>by rw [he,inner_add_right,inner_smul_right]]
    rw [integral_add hki (hti.const_mul _),integral_const_mul]
  change ⟪coreBVector 𝕜 S c,inject 𝕜 w f (spinEmbed 𝕜 u)⟫_𝕜 -
      ⟪coreVector 𝕜 S c,inject 𝕜 w f ((-ε) • spinEmbed 𝕜 (spinDeriv 𝕜 u))⟫_𝕜 =
      ⟪coreVector 𝕜 S c,correctionOperator 𝕜 w f hf hs ε (spinEmbed 𝕜 u)⟫_𝕜
  rw [map_smul,inner_smul_right,h1,h2,h3,hB,hsplit,add_sub_cancel_right]

theorem weak_pairing (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜)
    (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) (ε : 𝕜) (_hε : ε=1 ∨ ε=-1)
    (hw : betaGamma 𝕜 w=ε•w) :
    ∃ K : HS 𝕜 →L[𝕜] ActualSpace 𝕜,
      ∀ u∈signedSpinGraph 𝕜 (-ε),∀ p∈(coreGraph 𝕜 : Set (ActualSpace 𝕜 × ActualSpace 𝕜)),
        WeakGraph (inject 𝕜 w f) K u p := by
  refine ⟨correctionOperator 𝕜 w f hf hs ε,?_⟩
  intro u hu p hp
  obtain ⟨v,rfl⟩ := hu
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨⟨α,s⟩,rfl⟩ := hp
    simpa only [coreVector,coreBVector,Finset.sum_singleton,one_smul] using
      weak_pairing_finite 𝕜 w f hf hs ε hw v {(α,s)} (fun _=>1)
  | zero => simp [WeakGraph]
  | add p q hp hq hp' hq' =>
    simp only [WeakGraph,Prod.fst_add,Prod.snd_add,inner_add_left] at hp' hq' ⊢
    rw [show ∀ a b c d : 𝕜,a+b-(c+d)=(a-c)+(b-d) by intros; ring,hp',hq']
  | smul a p hp hp' =>
    simp only [WeakGraph] at hp' ⊢
    change ⟪a • p.2,_⟫_𝕜-⟪a • p.1,_⟫_𝕜=⟪a • p.1,_⟫_𝕜
    rw [inner_smul_left,inner_smul_left,inner_smul_left,← mul_sub,hp']

theorem inject_connection_compact (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜)
    (hf : Vanishes f) : IsCompactOperator (connectionDifference 𝕜 w f) :=
  compact_from_weak_pairing 𝕜 (weak_pairing 𝕜) w f hf

end Bost.KK.BottConnection
