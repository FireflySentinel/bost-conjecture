module

public import Bost.KK.ScalarIndex.FreeCorner
public import Bost.KK.Descent.Factorization.Matrix2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basis

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped Classical Matrix.Norms.Operator

namespace Bost.KK.ScalarIndex

open Analytic Statement Criterion.Universal Factorization

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B] (ι : Type) [Fintype ι]

local notation "H" => freeModule (𝕜 := 𝕜) B ι
local notation "E" => copies (𝕜 := 𝕜) B ι
local notation "K" => GAlgebra.carrier (Obj.alg (freeCompactObj (𝕜 := 𝕜) (G := G) B ι))

def matrixInclude (a : Matrix ι ι B) : Matrix ι ι (Unitization 𝕜 B) :=
  a.map (Unitization.inrNonUnitalStarAlgHom 𝕜 B)

omit [TopologicalSpace G] [Group G] [SeparableSpace B] in
theorem matrixInclude_inj (a : Matrix ι ι B) (j : ι) (b : B) :
    (matrixAdjHom B ι (matrixInclude B ι a)).val (Coproduct.inj E j b) =
      ∑ i : ι,Coproduct.inj E i (a i j*b) := by
  change (matrixAdj B ι (matrixInclude B ι a)).val (Coproduct.inj E j b)=_
  rw [matrixAdj_inj]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitizedAdj_apply]
  change Coproduct.inj E i (0 • b+a i j*b)=_
  rw [zero_smul,zero_add]

def compactOfMatrix (a : Matrix ι ι B) : K :=
  ⟨matrixAdjHom B ι (matrixInclude B ι a),matrixAdj_mem_compact B ι _ (fun _ _ => rfl)⟩

theorem compactOfMatrix_inj (a : Matrix ι ι B) (j : ι) (b : B) :
    (compactOfMatrix (G := G) B ι a).val.val (Coproduct.inj E j b) =
      ∑ i : ι,Coproduct.inj E i (a i j*b) := matrixInclude_inj B ι a j b

theorem compactOfMatrix_single (i : ι) (b : B) :
    compactOfMatrix (G := G) B ι (Matrix.single i i b) = (freeCorner (𝕜 := 𝕜) (G := G) B ι i).corner.toHom b := by
  apply Subtype.ext
  apply Subtype.ext
  apply Coproduct.ext E
  intro j a
  change (compactOfMatrix (G := G) B ι (Matrix.single i i b)).val.val (Coproduct.inj E j a) =
    Coproduct.inj E i (b*Coproduct.proj E i (Coproduct.inj E j a))
  rw [compactOfMatrix_inj]
  by_cases h : i=j
  · subst j
    rw [Coproduct.proj_inj,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Matrix.single_apply_same]
    · intro k _ hk
      simp only [Matrix.single_apply,Ne.symm hk,false_and,ite_false,zero_mul,map_zero]
  · rw [Coproduct.proj_inj_ne E h,mul_zero,map_zero]
    simp only [Matrix.single_apply,h,and_false,ite_false,zero_mul,map_zero,Finset.sum_const_zero]

omit [TopologicalSpace G] [Group G] [Fintype ι] [SeparableSpace B] in
theorem freeProj_right (i : ι) (x : (H).V) (b : B) :
    Coproduct.proj E i ((H).right b x)=Coproduct.proj E i x*b := by
  let d := Coproduct.proj E i ((H).right b x)-Coproduct.proj E i x*b
  have h := (H).inner_right (Coproduct.inj E i d) x b
  rw [Coproduct.inner_inj,Coproduct.inner_inj] at h
  change star d*Coproduct.proj E i ((H).right b x)=
    (star d*Coproduct.proj E i x)*b at h
  have hd : star d*d=0 := by
    change star d*(Coproduct.proj E i ((H).right b x)-Coproduct.proj E i x*b)=0
    rw [mul_sub,h,mul_assoc,sub_self]
  have hn : ‖d‖*‖d‖=0 := by
    rw [← CStarRing.norm_star_mul_self,hd,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))

def freeEntryOp (i j : ι) : ((H).V →L[𝕜] (H).V) →L[𝕜] (B →L[𝕜] B) :=
  (compL 𝕜 B (H).V B (Coproduct.proj E i)).comp
    ((compL 𝕜 B (H).V (H).V).flip (Coproduct.inj E j))

omit [TopologicalSpace G] [Group G] [Fintype ι] [SeparableSpace B] in
private theorem freeEntryOp_rankOne (i j : ι) (x y : (H).V) :
    freeEntryOp B ι i j ((H).rankOne x y) =
      selfLeft (Coproduct.proj E i x * star (Coproduct.proj E j y)) := by
  apply ContinuousLinearMap.ext
  intro b
  change Coproduct.proj E i ((H).rankOne x y (Coproduct.inj E j b)) = _
  have hh : (H).inner y (Coproduct.inj E j b)=star (Coproduct.proj E j y)*b := by
    rw [← (H).inner_star, Coproduct.inner_inj]
    change star (star b * Coproduct.proj E j y) = _
    rw [star_mul,star_star]
  rw [(H).rankOne_apply,freeProj_right,hh,selfLeft_apply,mul_assoc]

theorem freeEntryOp_range (T : K) (i j : ι) :
    ∃ b : B, selfLeft b = freeEntryOp B ι i j T.val.val := by
  let W : Submodule 𝕜 (B →L[𝕜] B) := LinearMap.range (selfLeft (𝕜 := 𝕜) (B := B) : B →ₗ[𝕜] (B →L[𝕜] B))
  let X := trivialCoeffObj (𝕜 := 𝕜) (G := G) B
  have hW : IsClosed (W : Set (B →L[𝕜] B)) := (Matrix2.selfLeft_isometry X).isClosedEmbedding.isClosed_range
  have hspan : Submodule.span 𝕜 (Set.range fun p : (H).V × (H).V => (H).rankOne p.1 p.2) ≤
      W.comap (freeEntryOp B ι i j).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change freeEntryOp B ι i j ((H).rankOne x y) ∈ W
    rw [freeEntryOp_rankOne]
    exact ⟨_,rfl⟩
  exact closure_minimal (fun z hz => hspan hz) (hW.preimage (freeEntryOp B ι i j).continuous) T.property

def compactMatrixEntry (T : K) : Matrix ι ι B :=
  fun i j => Classical.choose (freeEntryOp_range B ι T i j)

private theorem selfLeft_compactMatrixEntry (T : K) (i j : ι) :
    selfLeft (compactMatrixEntry B ι T i j) = freeEntryOp B ι i j T.val.val :=
  Classical.choose_spec (freeEntryOp_range B ι T i j)

theorem compactMatrixEntry_action (T : K) (i j : ι) (b : B) :
    Coproduct.proj E i (T.val.val (Coproduct.inj E j b))=compactMatrixEntry B ι T i j*b := by
  exact (DFunLike.congr_fun (selfLeft_compactMatrixEntry B ι T i j) b).symm

theorem compactMatrixEntry_of (a : Matrix ι ι B) (i j : ι) :
    compactMatrixEntry (𝕜 := 𝕜) (G := G) B ι (compactOfMatrix (𝕜 := 𝕜) (G := G) B ι a) i j=a i j := by
  apply Matrix2.selfLeft_injective (trivialCoeffObj (𝕜 := 𝕜) (G := G) B)
  apply ContinuousLinearMap.ext
  intro b
  rw [selfLeft_apply,selfLeft_apply,←compactMatrixEntry_action,compactOfMatrix_inj,map_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Coproduct.proj_inj]
  · intro k _ hk
    exact Coproduct.proj_inj_ne E (Ne.symm hk) _

theorem compactOfMatrix_entry (T : K) :
    compactOfMatrix (G := G) B ι (compactMatrixEntry B ι T)=T := by
  apply Subtype.ext
  apply Subtype.ext
  apply Coproduct.ext E
  intro j b
  rw [compactOfMatrix_inj]
  calc
    _ = ∑ i : ι,Coproduct.inj E i (Coproduct.proj E i (T.val.val (Coproduct.inj E j b))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [compactMatrixEntry_action]
    _ = _ := freeExpansion B ι _

theorem compactMatrix_injective : Function.Injective (compactOfMatrix (𝕜 := 𝕜) (G := G) B ι) := by
  intro a b h
  apply Matrix.ext
  intro i j
  rw [←compactMatrixEntry_of (𝕜 := 𝕜) (G := G) B ι a i j,h,compactMatrixEntry_of]

theorem compactMatrix_surjective : Function.Surjective (compactOfMatrix (𝕜 := 𝕜) (G := G) B ι) :=
  fun T => ⟨compactMatrixEntry B ι T,compactOfMatrix_entry B ι T⟩

def compactMatrixHom : Matrix ι ι B →⋆ₙₐ[𝕜] K where
  toFun := compactOfMatrix B ι
  map_zero' := by
    apply Subtype.ext
    change matrixAdjHom B ι (matrixInclude (𝕜 := 𝕜) B ι 0)=0
    rw [show matrixInclude (𝕜 := 𝕜) B ι 0=0 from Matrix.ext fun _ _ =>
      map_zero (Unitization.inrNonUnitalStarAlgHom 𝕜 B), map_zero]
  map_add' a b := by
    apply Subtype.ext
    change matrixAdjHom B ι (matrixInclude B ι (a+b))=
      matrixAdjHom B ι (matrixInclude B ι a)+matrixAdjHom B ι (matrixInclude B ι b)
    have h : matrixInclude (𝕜 := 𝕜) B ι (a+b)=matrixInclude B ι a+matrixInclude B ι b :=
      Matrix.ext fun i j => by
        change Unitization.inrNonUnitalStarAlgHom 𝕜 B (a i j + b i j) =
          Unitization.inrNonUnitalStarAlgHom 𝕜 B (a i j) + Unitization.inrNonUnitalStarAlgHom 𝕜 B (b i j)
        exact map_add _ _ _
    rw [h, map_add]
  map_mul' a b := by
    apply Subtype.ext
    change matrixAdjHom B ι (matrixInclude B ι (a*b))=
      matrixAdjHom B ι (matrixInclude B ι a)*matrixAdjHom B ι (matrixInclude B ι b)
    rw [show matrixInclude B ι (a*b)=matrixInclude B ι a*matrixInclude B ι b from Matrix.map_mul,map_mul]
  map_smul' r a := by
    apply Subtype.ext
    apply Subtype.ext
    apply Coproduct.ext E
    intro j b
    change (compactOfMatrix (G := G) B ι (r • a)).val.val (Coproduct.inj E j b)=
      r • (compactOfMatrix (G := G) B ι a).val.val (Coproduct.inj E j b)
    rw [compactOfMatrix_inj,compactOfMatrix_inj,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.smul_apply,smul_mul_assoc,map_smul]
  map_star' a := by
    apply Subtype.ext
    change matrixAdj B ι (matrixInclude B ι (star a))=star (matrixAdj B ι (matrixInclude B ι a))
    rw [←matrixAdj_star]
    congr 1
    exact Matrix.ext fun i j => map_star (Unitization.inrNonUnitalStarAlgHom 𝕜 B) (a j i)

def compactMatrixEquiv : Matrix ι ι B ≃⋆ₐ[𝕜] K :=
  StarAlgEquiv.ofBijective (compactMatrixHom B ι)
    ⟨compactMatrix_injective B ι,compactMatrix_surjective B ι⟩

theorem compactMatrixEquiv_symm (T : K) :
    (compactMatrixEquiv (𝕜 := 𝕜) (G := G) B ι).symm T=compactMatrixEntry B ι T := by
  apply (compactMatrixEquiv (𝕜 := 𝕜) (G := G) B ι).injective
  exact (StarAlgEquiv.apply_symm_apply _ T).trans (compactOfMatrix_entry B ι T).symm

theorem continuous_compactMatrixEntry : Continuous (compactMatrixEntry (𝕜 := 𝕜) (G := G) B ι) := by
  apply continuous_matrix
  intro i j
  apply (Matrix2.selfLeft_isometry (trivialCoeffObj (𝕜 := 𝕜) (G := G) B)).isEmbedding.continuous_iff.mpr
  have he : selfLeft ∘ (fun T : K => compactMatrixEntry B ι T i j) =
      fun T : K => freeEntryOp B ι i j T.val.val := funext fun T => selfLeft_compactMatrixEntry B ι T i j
  rw [he]
  exact (freeEntryOp B ι i j).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

end Bost.KK.ScalarIndex
