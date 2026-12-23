module

public import Bost.KK.Associativity.CreationGram
public import Bost.KK.Associativity.WeightNormalizer
public import Bost.KK.RealCStar.API

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.RealCStar TopologicalSpace
open scoped CStarAlgebra

theorem commute_of_complement_sub_eq_zero {R : Type*} [Ring R] {m x : R}
    (h : (1-m)*x-x*(1-m)=0) : Commute m x := by
  change m*x=x*m
  apply sub_eq_zero.mp
  calc m*x-x*m = -((1-m)*x-x*(1-m)) := by noncomm_ring
    _ = 0 := by rw [h,neg_zero]

private theorem half_add_self {R : Type*} [Ring R] [Algebra ℝ R] (x : R) :
    (1/2 : ℝ) • (x+x)=x := by
  rw [smul_add,← add_smul]
  norm_num

variable {D R G : Type*} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [StarModule ℝ D] [ContinuousStar D] [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [TopologicalSpace G] [NormedAlgebra ℝ R]

omit [StarModule ℝ D] [ContinuousStar D] in
private theorem q_nonneg (q : D →⋆ₐ[ℝ] R) (x : D) (hx : IsPos x) : 0 ≤ q x := by
  obtain ⟨y,rfl⟩ := hx
  rw [map_mul,map_star]
  exact star_mul_self_nonneg _

def WeightSupply (q : D →⋆ₐ[ℝ] R) (σ : G → D →⋆ₐ[ℝ] D)
    (K L : ClosedRightIdeal R) : Prop :=
    ∀ (F V S : Set D), IsSeparable F → IsSeparable V → IsSeparable S →
    F.Nonempty → V.Nonempty → S.Nonempty →
    (∀ x ∈ F, Continuous fun g : G => σ g x) →
    (∀ x ∈ V, Continuous fun g : G => σ g x) →
    (∀ x ∈ S, Continuous fun g : G => σ g x) →
    (∀ x ∈ F, q x ∈ K.submodule ∧ star (q x) ∈ K.submodule) →
    (∀ x ∈ F, q x ∈ L.normalizer) →
    (∀ x ∈ V, q x ∈ K.normalizer ∧ q x ∈ L.normalizer) →
    (∀ x ∈ S, ∀ y ∈ K.submodule, star (q x)*y=0) →
    ∃ m n : D, IsPos m ∧ IsPos n ∧ m+n=1 ∧
      Continuous (fun g : G => σ g m) ∧ Continuous (fun g : G => σ g n) ∧
      (∀ g, q (σ g m-m)=0 ∧ q (σ g n-n)=0) ∧
      (∀ x ∈ F, q (m*x)=0) ∧ (∀ x ∈ S, q (n*x)=0) ∧
      (∀ x ∈ V, q (n*x-x*n)=0)

omit [StarModule ℝ D] in
private theorem squareOrbitContinuous {I : Type*} (σ : G → D →⋆ₐ[ℝ] D) (T : I → D) (hNC : ∀ i, Continuous fun g : G => σ g (T i))
    (x : D) (hx : x ∈ Set.range (fun i => T i*star (T i))) : Continuous fun g : G => σ g x := by
  obtain ⟨i,rfl⟩ := hx
  exact ((hNC i).mul (hNC i).star).congr fun g => by
    change σ g (T i)*star (σ g (T i))=σ g (T i*star (T i))
    rw [map_mul,map_star]
omit [StarModule ℝ D] [ContinuousStar D] [PartialOrder R] [StarOrderedRing R] in
private theorem squareMemIdeal {I : Type*} (q : D →⋆ₐ[ℝ] R) (T : I → D) (x : D) (hx : x ∈ Set.range (fun i => T i*star (T i))) :
    q x ∈ (creationRightIdeal (q ∘ T)).submodule ∧
    star (q x) ∈ (creationRightIdeal (q ∘ T)).submodule := by
  obtain ⟨i,rfl⟩ := hx
  rw [map_mul,map_star,star_mul,star_star]
  exact ⟨(creationRightIdeal (q ∘ T)).mul_mem_right (mem_creationRightIdeal (q ∘ T) i) _,
    (creationRightIdeal (q ∘ T)).mul_mem_right (mem_creationRightIdeal (q ∘ T) i) _⟩

variable {I₀ I₁ A : Type*} [TopologicalSpace I₀] [TopologicalSpace I₁] [TopologicalSpace A]
  [SeparableSpace I₀] [SeparableSpace I₁] [SeparableSpace A] [Nonempty I₀] [Nonempty I₁] [Nonempty A]


theorem exists_skandalisWeights_core (q : D →⋆ₐ[ℝ] R) (σ : G → D →⋆ₐ[ℝ] D)
    (neg : D → D) (hNegC : Continuous (fun x : {x : D // IsSelfAdjoint x} => neg x.val))
    (hNegQ : ∀ x, IsSelfAdjoint x → q (neg x)=(q x)⁻)
    (hNegG : ∀ x, IsSelfAdjoint x → ∀ g, σ g (neg x)=neg (σ g x))
    (T₀ : I₀ → D) (T₁ : I₁ → D) (p : A → D) (Y Z W : D)
    (hT₀C : Continuous T₀) (hT₁C : Continuous T₁) (hpC : Continuous p)
    (hT₀NC : ∀ i, Continuous fun g : G => σ g (T₀ i))
    (hT₁NC : ∀ i, Continuous fun g : G => σ g (T₁ i))
    (hpNC : ∀ a, Continuous fun g : G => σ g (p a))
    (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z) (hW : IsSelfAdjoint W)
    (hYc : Continuous fun g : G => σ g Y) (hZc : Continuous fun g : G => σ g Z)
    (V : Set D) (hVC : IsSeparable V) (hVN : ∀ x ∈ V, Continuous fun g : G => σ g x)
    (hYV : Y ∈ V) (hZV : Z ∈ V) (hpV : ∀ a, p a ∈ V)
    (hSelectKL : WeightSupply q σ (creationRightIdeal (q ∘ T₁)) (creationRightIdeal (q ∘ T₀)))
    (hSelectLK : WeightSupply q σ (creationRightIdeal (q ∘ T₀)) (creationRightIdeal (q ∘ T₁)))
    (hIncl : (creationRightIdeal (q ∘ T₁)).submodule ≤ (creationRightIdeal (q ∘ T₀)).submodule)
    (hVNorm : ∀ x ∈ V, q x ∈ (creationRightIdeal (q ∘ T₁)).normalizer ∧
      q x ∈ (creationRightIdeal (q ∘ T₀)).normalizer)
    (hSqNorm : ∀ i, q (T₀ i*star (T₀ i)) ∈ (creationRightIdeal (q ∘ T₁)).normalizer)
    (hAnti : ∀ i, (q Y*q Z+q Z*q Y)*(q (T₁ i))=0)
    (hInt : ∀ i, (q Y*q Z+q Z*q Y)*q (T₀ i)-q (T₀ i)*q W ∈
      (creationRightIdeal (q ∘ T₁)).submodule)
    (g : I₀ → D) (hg : ∀ i, 0 ≤ q (g i))
    (hGram : ∀ i, star (q (T₀ i))*q (T₀ i) ≤ q (g i))
    (hPos : ∀ i, 0 ≤ q (g i)*q W*q (g i)) :
    ∃ m u : D, IsPos m ∧ IsPos (1-m) ∧ IsPos u ∧ IsPos (1-u) ∧
      Continuous (fun g : G => σ g m) ∧ Continuous (fun g : G => σ g u) ∧
      (∀ g, q (σ g m-m)=0 ∧ q (σ g u-u)=0) ∧
      (∀ x ∈ (creationRightIdeal (q ∘ T₁)).submodule, q m*x=0) ∧
      (∀ x ∈ (creationRightIdeal (q ∘ T₀)).submodule, q u*x=0) ∧
      (∀ x ∈ V, Commute (q m) (q x) ∧ Commute (q u) (q x)) ∧
      Commute (q m) (q u) ∧
      (1-q m)*(q Y*q Z+q Z*q Y)=0 ∧
      (∀ a, (1-q u)*(q (p a)*(q m*(q Y*q Z+q Z*q Y))*star (q (p a)))⁻=0) := by
  let K := creationRightIdeal (q ∘ T₁)
  let L := creationRightIdeal (q ∘ T₀)
  let F₀ := Set.range (fun i => T₀ i*star (T₀ i))
  let F₁ := Set.range (fun i => T₁ i*star (T₁ i))
  let V₀ := V ∪ F₀
  let S := Y*Z+Z*Y
  have hF₀C : IsSeparable F₀ := isSeparable_range (hT₀C.mul hT₀C.star)
  have hF₁C : IsSeparable F₁ := isSeparable_range (hT₁C.mul hT₁C.star)
  have hV₀C : IsSeparable V₀ := hVC.union hF₀C
  have hV₀NC : ∀ x ∈ V₀, Continuous fun g : G => σ g x := by
    intro x hx
    rcases hx with hx|hx
    · exact hVN x hx
    · exact squareOrbitContinuous σ T₀ hT₀NC x hx
  have hV₀N : ∀ x ∈ V₀, q x ∈ K.normalizer ∧ q x ∈ L.normalizer := by
    intro x hx
    rcases hx with hx|hx
    · exact hVNorm x hx
    · obtain ⟨i,rfl⟩ := hx
      have hJ := squareMemIdeal q T₀ (T₀ i*star (T₀ i)) (Set.mem_range_self i)
      exact ⟨hSqNorm i,L.normalizes_of_mem hJ.1,L.normalizes_of_mem hJ.2⟩
  have hSS : IsSelfAdjoint S := by
    change star (Y*Z+Z*Y)=_
    rw [star_add,star_mul,star_mul,hY.star_eq,hZ.star_eq,add_comm]
  have hSC : Continuous fun g : G => σ g S := by
    exact ((hYc.mul hZc).add (hZc.mul hYc)).congr fun g => by
      change σ g Y*σ g Z+σ g Z*σ g Y =
        σ g (Y*Z+Z*Y)
      simp only [map_add,map_mul]
  have hSAnn (x : D) (hx : x ∈ ({S} : Set D)) (z : R) (hz : z ∈ K.submodule) : star (q x)*z=0 := by
    obtain rfl : x=S := Set.mem_singleton_iff.mp hx
    rw [(hSS.map q).star_eq]
    apply creationRightIdeal_annihilated (q ∘ T₁) _ hz
    intro i
    simpa only [Function.comp_apply,S,map_add,map_mul] using hAnti i
  obtain ⟨m,n,hm,hn,hmn,hmC,hnC,hEq,hKill,hS,hComm⟩ :=
    hSelectKL
      F₁ V₀ {S} hF₁C hV₀C (Set.finite_singleton _).isSeparable
      (Set.range_nonempty _) ⟨Y,Or.inl hYV⟩ ⟨S,rfl⟩
      (squareOrbitContinuous σ T₁ hT₁NC) hV₀NC
      (by intro x hx; obtain rfl : x=S := Set.mem_singleton_iff.mp hx; exact hSC)
      (squareMemIdeal q T₁) (fun x hx => let h := squareMemIdeal q T₁ x hx; ⟨L.normalizes_of_mem (hIncl h.1),L.normalizes_of_mem (hIncl h.2)⟩)
      hV₀N hSAnn
  have hnEq : n=1-m := by rw [← hmn,add_sub_cancel_left]
  have hmQ : 0 ≤ q m := q_nonneg q m hm
  have hmQ₁ : q m ≤ 1 := by
    have hh := q_nonneg q n hn
    rw [hnEq,map_sub,map_one] at hh
    exact sub_nonneg.mp hh
  have hKillK : ∀ x ∈ K.submodule, q m*x=0 := by
    intro x hx
    have hx' : x ∈ (creationRightIdeal (fun i => (q ∘ T₁) i*star ((q ∘ T₁) i))).submodule := by
      rwa [creationRightIdeal_square_eq]
    apply creationRightIdeal_annihilated _ _ hx'
    intro i
    have hh := hKill _ (Set.mem_range_self i)
    simpa only [map_mul,map_star,Function.comp_apply] using hh
  have hCommM (x : D) (hx : x ∈ V₀) : Commute (q m) (q x) := by
    have hh := hComm x hx
    rw [map_sub,map_mul,map_mul,hnEq,map_sub,map_one] at hh
    exact commute_of_complement_sub_eq_zero hh
  have hAnnS : (1-q m)*q S=0 := by
    have hh := hS S rfl
    simpa only [map_mul,hnEq,map_sub,map_one] using hh
  have hNormM : q m ∈ L.normalizer := by
    let square (i : I₀) := (q ∘ T₀) i*star ((q ∘ T₀) i)
    have hcSq (i : I₀) : Commute (q m) (square i) := by
      have hh := hCommM (T₀ i*star (T₀ i)) (Or.inr (Set.mem_range_self i))
      simpa only [square,Function.comp_apply,map_mul,map_star] using hh
    have hh := normalizer_of_commutes_generators square (q m) hmQ.isSelfAdjoint hcSq
    have he : (creationRightIdeal square).submodule=L.submodule := creationRightIdeal_square_eq (q ∘ T₀)
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩
    · have hx' : x ∈ (creationRightIdeal square).submodule := he.symm ▸ hx
      exact he ▸ hh.1 x hx'
    · have hx' : x ∈ (creationRightIdeal square).submodule := he.symm ▸ hx
      exact he ▸ hh.2 x hx'
  have hNormK : q m ∈ K.normalizer := ⟨fun x hx => by rw [hKillK x hx]; exact K.submodule.zero_mem,
    fun x hx => by rw [hmQ.isSelfAdjoint.star_eq,hKillK x hx]; exact K.submodule.zero_mem⟩
  have hSN : q S ∈ L.normalizer := by
    rw [show S=Y*Z+Z*Y from rfl,map_add,map_mul,map_mul]
    exact L.normalizer.add_mem (L.normalizer.mul_mem (hVNorm Y hYV).2 (hVNorm Z hZV).2)
      (L.normalizer.mul_mem (hVNorm Z hZV).2 (hVNorm Y hYV).2)
  have hCommS : Commute (q m) (q S) := by
    rw [show S=Y*Z+Z*Y from rfl,map_add,map_mul,map_mul]
    exact ((hCommM Y (Or.inl hYV)).mul_right (hCommM Z (Or.inl hZV))).add_right
      ((hCommM Z (Or.inl hZV)).mul_right (hCommM Y (Or.inl hYV)))
  have hPosL : ∀ z ∈ L.submodule, 0 ≤ star z*(q m*q S)*z := by
    apply creation_weighted_positive_from_gram (q ∘ T₀) (q S) (q W) (q m)
      (hSS.map q) (hW.map q) hmQ hmQ₁ _ _ (q ∘ g) hg hGram hPos
    · exact hCommS
    · intro i
      apply hKillK
      simpa only [S,map_add,map_mul,Function.comp_apply] using hInt i
  let Uraw (a : A) := p a*(m*S)*star (p a)
  let U (a : A) := (1/2 : ℝ) • (Uraw a+star (Uraw a))
  let S₀ := Set.range fun a => neg (U a)
  let V₁ := V₀ ∪ {m}
  have hUCraw : Continuous Uraw := (hpC.mul continuous_const).mul hpC.star
  have hUC : Continuous U := (hUCraw.add hUCraw.star).const_smul (1/2 : ℝ)
  have hUSA (a : A) : IsSelfAdjoint (U a) := by
    change star ((1/2 : ℝ) • (Uraw a+star (Uraw a)))=_
    rw [star_smul,star_trivial,star_add,star_star,add_comm]
  have hUQSA (a : A) : IsSelfAdjoint (q (Uraw a)) := by
    rw [show Uraw a=p a*(m*S)*star (p a) from rfl,map_mul,map_mul,map_mul,map_star]
    change star (q (p a)*(q m*q S)*star (q (p a)))=_
    simp only [star_mul,star_star,hmQ.isSelfAdjoint.star_eq,(hSS.map q).star_eq]
    rw [← hCommS.eq]
    noncomm_ring
  have hUQ (a : A) : q (U a)=q (Uraw a) := by
    rw [show U a=(1/2 : ℝ) • (Uraw a+star (Uraw a)) from rfl,map_smul,map_add,map_star,(hUQSA a).star_eq]
    exact half_add_self (q (Uraw a))
  have hS₀C : IsSeparable S₀ := isSeparable_range (hNegC.comp (hUC.subtype_mk hUSA))
  have hUrawNC (a : A) : Continuous fun g : G => σ g (Uraw a) := by
    exact (((hpNC a).mul (hmC.mul hSC)).mul (hpNC a).star).congr fun g => by
      change σ g (p a)*(σ g m*σ g S)*star (σ g (p a)) =
        σ g (p a*(m*S)*star (p a))
      simp only [map_mul,map_star]
  have hUNC (a : A) : Continuous fun g : G => σ g (U a) := by
    exact (((hUrawNC a).add (hUrawNC a).star).const_smul (1/2 : ℝ)).congr fun g => by
      change (1/2 : ℝ) • (σ g (Uraw a)+star (σ g (Uraw a))) =
        σ g ((1/2 : ℝ) • (Uraw a+star (Uraw a)))
      simp only [map_smul,map_add,map_star]
  have hS₀NC : ∀ x ∈ S₀, Continuous fun g : G => σ g x := by
    intro x hx
    obtain ⟨a,rfl⟩ := hx
    have hSa (g : G) : IsSelfAdjoint (σ g (U a)) := (hUSA a).map (σ g)
    exact (hNegC.comp ((hUNC a).subtype_mk hSa)).congr fun g =>
      (hNegG _ (hUSA a) g).symm
  have hS₀Ann : ∀ x ∈ S₀, ∀ z ∈ L.submodule, star (q x)*z=0 := by
    intro x hx z hz
    obtain ⟨a,rfl⟩ := hx
    rw [hNegQ _ (hUSA a),hUQ,(CFC.negPart_nonneg (q (Uraw a))).isSelfAdjoint.star_eq]
    change (q (p a*(m*S)*star (p a)))⁻*z=0
    rw [map_mul,map_mul,map_mul,map_star]
    apply creation_local_negative_annihilated (q ∘ T₀) (q m*q S) (q (p a)) _ 
      (L.normalizer.mul_mem hNormM hSN) (hVNorm _ (hpV a)).2 hPosL z hz
    change star (q m*q S)=q m*q S
    rw [star_mul,(hSS.map q).star_eq,hmQ.isSelfAdjoint.star_eq]
    exact hCommS.symm.eq
  have hV₁N : ∀ x ∈ V₁, q x ∈ L.normalizer ∧ q x ∈ K.normalizer := by
    intro x hx
    rcases hx with hx|hx
    · exact (hV₀N x hx).symm
    · obtain rfl : x=m := Set.mem_singleton_iff.mp hx
      exact ⟨hNormM,hNormK⟩
  obtain ⟨u,v,hu,hv,huv,huC,hvC,hEq',hKill',hS',hComm'⟩ :=
    hSelectLK
      F₀ V₁ S₀ hF₀C (hV₀C.union (Set.finite_singleton _).isSeparable) hS₀C
      (Set.range_nonempty _) ⟨m,Or.inr rfl⟩ (Set.range_nonempty _)
      (squareOrbitContinuous σ T₀ hT₀NC)
      (by intro x hx; rcases hx with hx|hx; exact hV₀NC x hx; obtain rfl : x=m := Set.mem_singleton_iff.mp hx; exact hmC)
      hS₀NC (squareMemIdeal q T₀)
      (by rintro _ ⟨i,rfl⟩; exact hSqNorm i) hV₁N hS₀Ann
  have hvEq : v=1-u := by rw [← huv,add_sub_cancel_left]
  have hKillL : ∀ x ∈ L.submodule, q u*x=0 := by
    intro x hx
    have hx' : x ∈ (creationRightIdeal (fun i => (q ∘ T₀) i*star ((q ∘ T₀) i))).submodule := by
      rwa [creationRightIdeal_square_eq]
    apply creationRightIdeal_annihilated _ _ hx'
    intro i
    have hh := hKill' _ (Set.mem_range_self i)
    simpa only [map_mul,map_star,Function.comp_apply] using hh
  have hCommU (x : D) (hx : x ∈ V₁) : Commute (q u) (q x) := by
    have hh := hComm' x hx
    rw [map_sub,map_mul,map_mul,hvEq,map_sub,map_one] at hh
    exact commute_of_complement_sub_eq_zero hh
  refine ⟨m,u,hm,hnEq ▸ hn,hu,hvEq ▸ hv,hmC,huC,fun g => ⟨(hEq g).1,(hEq' g).1⟩,
    hKillK,hKillL,fun x hx => ⟨hCommM x (Or.inl hx),hCommU x (Or.inl (Or.inl hx))⟩,
    (hCommU m (Or.inr rfl)).symm,?_,?_⟩
  · simpa only [S,map_mul,map_add] using hAnnS
  · intro a
    have hh := hS' _ (Set.mem_range_self a)
    rw [map_mul,hvEq,map_sub,map_one,hNegQ _ (hUSA a),hUQ] at hh
    simpa only [Uraw,S,map_mul,map_add,map_star] using hh

structure SkandalisRelations {X₀ X₁ : Type*} (q : D →⋆ₐ[ℝ] R) (T₀ : X₀ → D) (T₁ : X₁ → D) (Y Z W : D)
    (V : Set D) : Prop where
  ideal_le : (creationRightIdeal (q ∘ T₁)).submodule ≤ (creationRightIdeal (q ∘ T₀)).submodule
  normalizer : ∀ x ∈ V, q x ∈ (creationRightIdeal (q ∘ T₁)).normalizer ∧
    q x ∈ (creationRightIdeal (q ∘ T₀)).normalizer
  square_normalizer : ∀ i, q (T₀ i*star (T₀ i)) ∈ (creationRightIdeal (q ∘ T₁)).normalizer
  anticommutator_mul : ∀ i, (q Y*q Z+q Z*q Y)*(q (T₁ i))=0
  intertwining : ∀ i, (q Y*q Z+q Z*q Y)*q (T₀ i)-q (T₀ i)*q W ∈ (creationRightIdeal (q ∘ T₁)).submodule
  positive : ∀ i, 0 ≤ q (star (T₀ i)*T₀ i)*q W*q (star (T₀ i)*T₀ i)

structure SkandalisPair {X₀ X₁ X : Type*} (q : D →⋆ₐ[ℝ] R) (T₀ : X₀ → D) (T₁ : X₁ → D) (p : X → D) (Y Z : D)
    (V : Set D) (m u : D) : Prop where
  left_zero : ∀ x ∈ (creationRightIdeal (q ∘ T₁)).submodule, q m*x=0
  right_zero : ∀ x ∈ (creationRightIdeal (q ∘ T₀)).submodule, q u*x=0
  commute : ∀ x ∈ V, Commute (q m) (q x) ∧ Commute (q u) (q x)
  commute_pair : Commute (q m) (q u)
  anticommutator : (1-q m)*(q Y*q Z+q Z*q Y)=0
  negative : ∀ a, (1-q u)*(q (p a)*(q m*(q Y*q Z+q Z*q Y))*star (q (p a)))⁻=0

theorem SkandalisRelations.exists_pair {q : D →⋆ₐ[ℝ] R} {T₀ : I₀ → D} {T₁ : I₁ → D} {Y Z W : D} {V : Set D}
    (h : SkandalisRelations q T₀ T₁ Y Z W V) (σ : G → D →⋆ₐ[ℝ] D)
    (neg : D → D) (hNegC : Continuous (fun x : {x : D // IsSelfAdjoint x} => neg x.val))
    (hNegQ : ∀ x, IsSelfAdjoint x → q (neg x)=(q x)⁻)
    (hNegG : ∀ x, IsSelfAdjoint x → ∀ g, σ g (neg x)=neg (σ g x)) (p : A → D)
    (hT₀C : Continuous T₀) (hT₁C : Continuous T₁) (hpC : Continuous p)
    (hT₀NC : ∀ i, Continuous fun g : G => σ g (T₀ i))
    (hT₁NC : ∀ i, Continuous fun g : G => σ g (T₁ i))
    (hpNC : ∀ a, Continuous fun g : G => σ g (p a))
    (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z) (hW : IsSelfAdjoint W)
    (hYc : Continuous fun g : G => σ g Y) (hZc : Continuous fun g : G => σ g Z)
    (hVC : IsSeparable V) (hVN : ∀ x ∈ V, Continuous fun g : G => σ g x)
    (hYV : Y ∈ V) (hZV : Z ∈ V) (hpV : ∀ a, p a ∈ V)
    (hSelectKL : WeightSupply q σ (creationRightIdeal (q ∘ T₁)) (creationRightIdeal (q ∘ T₀)))
    (hSelectLK : WeightSupply q σ (creationRightIdeal (q ∘ T₀)) (creationRightIdeal (q ∘ T₁))) :
    ∃ m u : D, (IsPos m ∧ IsPos (1-m) ∧ IsPos u ∧ IsPos (1-u) ∧
      Continuous (fun g : G => σ g m) ∧ Continuous (fun g : G => σ g u) ∧
      (∀ g, q (σ g m-m)=0 ∧ q (σ g u-u)=0)) ∧ SkandalisPair q T₀ T₁ p Y Z V m u := by
  obtain ⟨m,u,hm,hm₁,hu,hu₁,hmC,huC,hEq,hK,hL,hCom,hMU,hAnn,hNeg⟩ :=
    exists_skandalisWeights_core q σ neg hNegC hNegQ hNegG T₀ T₁ p Y Z W
      hT₀C hT₁C hpC hT₀NC hT₁NC hpNC hY hZ hW hYc hZc V hVC hVN hYV hZV hpV hSelectKL hSelectLK
      h.ideal_le h.normalizer h.square_normalizer h.anticommutator_mul h.intertwining
      (fun i => star (T₀ i)*T₀ i) (fun i => by rw [map_mul,map_star]; exact star_mul_self_nonneg _)
      (fun i => by rw [map_mul,map_star]) h.positive
  exact ⟨m,u,⟨hm,hm₁,hu,hu₁,hmC,huC,hEq⟩,⟨hK,hL,hCom,hMU,hAnn,hNeg⟩⟩

end Bost.KK.Associativity
