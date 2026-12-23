module

public import Bost.KK.Graded.TensorPositive
public import Mathlib.Data.Nat.Pairing

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCorrespondence

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCorrespondence β γ)
  (M : HilbertModule 𝕜 B)


abbrev tensorHilbert : HilbertModule 𝕜 C := (c.rawTensorPreHilbert M).toModule

local notation "P" => c.rawTensorPreHilbert M
local notation "H" => c.tensorHilbert M
local notation "N" => c.E.hilbert

private theorem norm_tmul_embed (x : M.V) (y : (N).V) : ‖(P).embed (c.rawInternalTmul M x y)‖ ≤ ‖x‖*‖y‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hnorm := (P).norm_embed_sq (c.rawInternalTmul M x y)
  refine hnorm.le.trans ?_
  change ‖c.rawInternalPairing M (c.rawInternalTmul M x y) (c.rawInternalTmul M x y)‖ ≤ _
  rw [rawInternalPairing_tmul_left,rawInternalPairingOn_tmul]
  calc ‖(N).inner y (c.representation (M.inner x x) y)‖ ≤ ‖y‖*‖c.representation (M.inner x x) y‖ := (N).inner_bound _ _
    _ ≤ ‖y‖*(‖c.representation (M.inner x x)‖*‖y‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖y‖*(‖M.inner x x‖*‖y‖) := by gcongr; exact c.representation_bound _
    _ = (‖x‖*‖y‖)^2 := by rw [M.inner_norm]; ring

def generalTensorCreation : M.V →L[𝕜] ((N).V →L[𝕜] (H).V) :=
  ((TensorProduct.mk 𝕜 M.V (N).V).compr₂ (P).embed).mkContinuous₂ 1 (fun x y => by
    rw [one_mul]
    exact norm_tmul_embed c M x y)

local notation "T" => c.generalTensorCreation M

theorem generalTensorCreation_apply (x : M.V) (y : (N).V) : T x y=(P).embed (c.rawInternalTmul M x y) := rfl

theorem generalTensorCreation_inner (x x' : M.V) (y y' : (N).V) :
    (H).inner (T x y) (T x' y')=(N).inner y (c.representation (M.inner x x') y') := by
  calc (H).inner (T x y) (T x' y') = c.rawInternalPairing M (c.rawInternalTmul M x y) (c.rawInternalTmul M x' y') :=
      (P).inner_embed _ _
    _ = _ := by rw [rawInternalPairing_tmul_left,rawInternalPairingOn_tmul]

theorem generalTensorCreation_right (x : M.V) (y : (N).V) (b : C) :
    T x ((N).right b y)=(H).right b (T x y) := by
  exact ((P).right_embed b (c.rawInternalTmul M x y)).symm

theorem generalTensorCreation_dense : Dense (Submodule.span 𝕜
    (Set.range fun p : M.V × (N).V => T p.1 p.2) : Set (H).V) := by
  let S := Submodule.span 𝕜 (Set.range fun p : M.V × (N).V => T p.1 p.2)
  intro z
  apply closure_mono _ ((P).denseRange_embed z)
  rintro _ ⟨u,rfl⟩
  obtain ⟨n,x,y,rfl⟩ := TensorProduct.exists_sum_tmul_eq u
  have hsum := map_sum (P).embed (fun i => c.rawInternalTmul M (x i) (y i)) Finset.univ
  have hp : (∑ i, (P).embed (c.rawInternalTmul M (x i) (y i))) ∈ S :=
    S.sum_mem fun i _ => Submodule.subset_span ⟨(x i,y i),generalTensorCreation_apply c M (x i) (y i)⟩
  exact hsum.symm ▸ hp

theorem generalTensorCreation_balanced (b : B) (x : M.V) (y : (N).V) :
    T (M.right b x) y=T x (c.representation b y) := by
  let u := T (M.right b x) y
  let v := T x (c.representation b y)
  have he (e : M.V) (η : (N).V) : (H).inner (T e η) u=(H).inner (T e η) v := by
    dsimp only [u,v]
    rw [generalTensorCreation_inner,generalTensorCreation_inner,M.inner_right,map_mul]
    rfl
  have h₁ : (H).inner u u=(H).inner u v := he _ _
  have h₂ : (H).inner v u=(H).inner v v := he _ _
  have hn : ‖u-v‖^2=0 := by
    have hh : (H).inner (u-v) (u-v)=(H).inner u (u-v)-(H).inner v (u-v) := by
      rw [← (H).inner_star,(H).inner_sub_right,star_sub,(H).inner_star,(H).inner_star]
    rw [← (H).inner_norm,hh,(H).inner_sub_right,(H).inner_sub_right,h₁,h₂,sub_self,sub_self,sub_self,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u-v)]))

theorem tensor_countablyGenerated (hM : M.CountablyGenerated) : (H).CountablyGenerated := by
  obtain ⟨x,hx⟩ := hM
  obtain ⟨y,hy⟩ := c.countablyGenerated
  let w (n : ℕ) := T (x (Nat.unpair n).1) (y (Nat.unpair n).2)
  let S := Submodule.span 𝕜 {z : (H).V | ∃ n b, (H).right b (w n)=z}
  let Scl := S.topologicalClosure
  have h₁ (i : ℕ) (v : (N).V) : T (x i) v ∈ Scl := by
    have hs : Submodule.span 𝕜 {z : (N).V | ∃ n b, (N).right b (y n)=z} ≤
        Scl.comap (T (x i)).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨j,b,rfl⟩
      change T (x i) ((N).right b (y j)) ∈ Scl
      rw [generalTensorCreation_right]
      apply Submodule.le_topologicalClosure S
      apply Submodule.subset_span
      exact ⟨Nat.pair i j,b,by simp [w,Nat.unpair_pair]⟩
    exact closure_minimal hs (S.isClosed_topologicalClosure.preimage (T (x i)).continuous) (hy v)
  have h₂ (u : M.V) (v : (N).V) : T u v ∈ Scl := by
    have hs : Submodule.span 𝕜 {z : M.V | ∃ n b, M.right b (x n)=z} ≤
        Scl.comap ((T).flip v).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i,b,rfl⟩
      change T (M.right b (x i)) v ∈ Scl
      rw [generalTensorCreation_balanced]
      exact h₁ i _
    exact closure_minimal hs (S.isClosed_topologicalClosure.preimage ((T).flip v).continuous) (hx u)
  refine ⟨w,fun z => ?_⟩
  change z ∈ closure (S : Set (H).V)
  rw [← Submodule.topologicalClosure_coe]
  have hs : Submodule.span 𝕜 (Set.range fun p : M.V × (N).V => T p.1 p.2) ≤ Scl := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact h₂ u v
  exact closure_minimal hs S.isClosed_topologicalClosure (generalTensorCreation_dense c M z)

end Bost.Analytic.KasparovCorrespondence
