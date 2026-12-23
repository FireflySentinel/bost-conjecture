module

public import Bost.KK.Excision.Diagonal

@[expose] public noncomputable section

open ContinuousLinearMap TensorProduct
open scoped InnerProductSpace CStarAlgebra Matrix.Norms.L2Operator

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement Criterion Criterion.Universal BottMatrix BottTensor BottCycle Family

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local notation "H" => EuclideanSpace ℂ (Fin 2 × Fin 8)
local notation "M₀" => selfHilbertModule (𝕜 := ℂ) (B := J.alg.carrier)
local notation "L₁" => HilbertTensor.hilb (𝕜 := ℂ) M₀ H
local notation "L₂" => HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert H

local instance embeddingOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance embeddingStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance embeddingCStar : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩
local instance : (selfEquivariantModule J.alg.action).StronglyContinuous :=
  ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := J.alg.action) x⟩
local instance embeddingStarRing₁ : StarRing (L₁).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _
local instance embeddingStarRing₂ : StarRing (L₂).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

def rawEmbedding : H ⊗[ℂ] J.alg.carrier →ₗ[ℂ] (L₂).V :=
  TensorProduct.lift ((HilbertTensor.tmulLin E.dilation.hilbert H).compl₂ E.core.incJ.toLinearMap)

theorem rawEmbedding_tmul (v : H) (j : J.alg.carrier) :
    E.rawEmbedding (v ⊗ₜ j) = HilbertTensor.tmul E.dilation.hilbert H v (E.core.incJ j) := rfl

theorem inner_add_first {M : HilbertModule ℂ J.alg.carrier} (a b c : M.V) :
    M.inner (a + b) c = M.inner a c + M.inner b c := by
  rw [← M.inner_star, M.inner_add, star_add, M.inner_star, M.inner_star]

theorem inner_rawEmbedding (x y : H ⊗[ℂ] J.alg.carrier) :
    (L₂).inner (E.rawEmbedding x) (E.rawEmbedding y) =
      (HilbertTensor.pre (𝕜 := ℂ) M₀ H).pair x y := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, inner_add_first, ha, hb]
    change HilbertTensor.pairSL (𝕜 := ℂ) M₀ H a y + HilbertTensor.pairSL (𝕜 := ℂ) M₀ H b y =
      HilbertTensor.pairSL (𝕜 := ℂ) M₀ H (a + b) y
    rw [map_add, LinearMap.add_apply]
  | tmul v j =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, (L₂).inner_add, ha, hb]
    | tmul w k =>
      rw [rawEmbedding_tmul, rawEmbedding_tmul, HilbertTensor.inner_tmul]
      change ⟪v, w⟫_ℂ • E.core.module.inner (E.core.incJ j) (E.core.incJ k) =
        HilbertTensor.pairSL (𝕜 := ℂ) M₀ H (v ⊗ₜ j) (w ⊗ₜ k)
      rw [HilbertTensor.pairSL_tmul, E.core.inner_incJ, E.core.adjJ_incJ]

theorem norm_rawEmbedding (x : H ⊗[ℂ] J.alg.carrier) :
    ‖E.rawEmbedding x‖ ≤ 1 * ‖(HilbertTensor.pre (𝕜 := ℂ) M₀ H).embed x‖ := by
  rw [one_mul]
  have h : ‖E.rawEmbedding x‖ ^ 2 = ‖(HilbertTensor.pre (𝕜 := ℂ) M₀ H).embed x‖ ^ 2 := by
    rw [← (L₂).inner_norm, E.inner_rawEmbedding, (HilbertTensor.pre (𝕜 := ℂ) M₀ H).norm_embed_sq]
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h).le

def embedding : (L₁).V →L[ℂ] (L₂).V :=
  E.rawEmbedding.extendOfNorm (HilbertTensor.pre (𝕜 := ℂ) M₀ H).embed

theorem embedding_embed (x : H ⊗[ℂ] J.alg.carrier) :
    E.embedding ((HilbertTensor.pre (𝕜 := ℂ) M₀ H).embed x) = E.rawEmbedding x :=
  LinearMap.extendOfNorm_eq (f := E.rawEmbedding)
    (e := (HilbertTensor.pre (𝕜 := ℂ) M₀ H).embed)
    (HilbertTensor.pre (𝕜 := ℂ) M₀ H).denseRange_embed ⟨1, E.norm_rawEmbedding⟩ x

theorem embedding_tmul (v : H) (j : J.alg.carrier) :
    E.embedding (HilbertTensor.tmul M₀ H v j) =
      HilbertTensor.tmul E.dilation.hilbert H v (E.core.incJ j) :=
  E.embedding_embed (v ⊗ₜ j)

theorem embedding_inner (x y : (L₁).V) :
    (L₂).inner (E.embedding x) (E.embedding y) = (L₁).inner x y := by
  refine (HilbertTensor.pre (𝕜 := ℂ) M₀ H).denseRange_embed.induction_on₂
    (p := fun x y => (L₂).inner (E.embedding x) (E.embedding y) = (L₁).inner x y)
    (isClosed_eq ((HilbertTensor.pre (𝕜 := ℂ) E.dilation.hilbert H).continuous_pairing.comp
      ((E.embedding.continuous.comp continuous_fst).prodMk
        (E.embedding.continuous.comp continuous_snd)))
      (HilbertTensor.pre (𝕜 := ℂ) M₀ H).continuous_pairing) (fun a b => ?_) x y
  rw [embedding_embed, embedding_embed, inner_rawEmbedding,
    (HilbertTensor.pre (𝕜 := ℂ) M₀ H).inner_embed]

theorem embedding_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {S T : (L₁).V →L[ℂ] W}
    (h : ∀ v j, S (HilbertTensor.tmul M₀ H v j) = T (HilbertTensor.tmul M₀ H v j)) : S = T :=
  ContinuousLinearMap.ext_on (HilbertTensor.dense_span_tmul M₀ H) (by
    rintro _ ⟨⟨v, j⟩, rfl⟩
    exact h v j)

theorem embedding_right (b : J.alg.carrier) (x : (L₁).V) :
    E.embedding ((L₁).right b x) = (L₂).right b (E.embedding x) := by
  have h : E.embedding.comp ((L₁).right b) = ((L₂).right b).comp E.embedding :=
    embedding_ext fun v j => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        HilbertTensor.right_tmul_eq, embedding_tmul, embedding_tmul, HilbertTensor.right_tmul_eq]
      change HilbertTensor.tmul E.dilation.hilbert H v (E.core.incJ (j * b)) =
        HilbertTensor.tmul E.dilation.hilbert H v (E.core.module.right b (E.core.incJ j))
      rw [E.core.right_incJ]
  exact DFunLike.congr_fun h x

theorem embedding_matrix (T : BottClifford.Mat ℂ) (x : (L₁).V) :
    E.embedding ((BottCycle.matrixAmp J T).val x) =
      (Family.matrixAmp E.dilation T).val (E.embedding x) := by
  have h : E.embedding.comp (BottCycle.matrixAmp J T).val =
      (Family.matrixAmp E.dilation T).val.comp E.embedding :=
    embedding_ext fun v j => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        BottCycle.matrixAmp_tmul, embedding_tmul, embedding_tmul, Family.matrixAmp_tmul]
  exact DFunLike.congr_fun h x

theorem embedding_rep (a : J.alg.carrier) (x : (L₁).V) :
    E.embedding ((BottCycle.repBase J a).val x) =
      (coeff E.dilation (E.idealRep a)).val (E.embedding x) := by
  have h : E.embedding.comp (BottCycle.repBase J a).val =
      (coeff E.dilation (E.idealRep a)).val.comp E.embedding :=
    embedding_ext fun v j => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        BottCycle.repBase_tmul, embedding_tmul, embedding_tmul, coeff_tmul]
      refine congrArg (HilbertTensor.tmul E.dilation.hilbert H v) ?_
      change E.core.incJ (a * j) = (E.core.rep (i.toHom a, 0)).val (E.core.incJ j)
      rw [E.core.rep_incJ]
      exact congrArg E.core.incJ (E.core.act_incl a j).symm
  exact DFunLike.congr_fun h x

theorem embedding_block (t : ℝ) (x : (L₁).V) :
    (coeff E.dilation (E.blockSymm t)).val (E.embedding x) = (t : ℂ) • E.embedding x := by
  have h : (coeff E.dilation (E.blockSymm t)).val.comp E.embedding = (t : ℂ) • E.embedding :=
    embedding_ext fun v j => by
      rw [ContinuousLinearMap.comp_apply, _root_.smul_apply, embedding_tmul, coeff_tmul,
        blockSymm_incJ, map_smul]
  exact DFunLike.congr_fun h x

theorem embedding_act (g : G) (x : (L₁).V) :
    E.embedding ((BottCycle.tensorModule J).act g x) =
      (tensorN E.dilation).act g (E.embedding x) := by
  have h : E.embedding.comp ((BottCycle.tensorModule J).act g).toLinearIsometry.toContinuousLinearMap =
      ((tensorN E.dilation).act g).toLinearIsometry.toContinuousLinearMap.comp E.embedding :=
    embedding_ext fun v j => by
      change E.embedding ((BottCycle.tensorModule J).act g (HilbertTensor.tmul M₀ H v j)) =
        (tensorN E.dilation).act g (E.embedding (HilbertTensor.tmul M₀ H v j))
      rw [BottCycle.tensor_act_tmul, embedding_tmul, embedding_tmul]
      change _ = HilbertTensor.actionCLM (spinorSpace ℂ G) E.dilation g
        (HilbertTensor.tmul E.dilation.hilbert H v (E.core.incJ j))
      rw [HilbertTensor.actionCLM_tmul]
      exact congrArg (HilbertTensor.tmul E.dilation.hilbert H v) (E.core.actCLM_incJ E.actions g j).symm
  exact DFunLike.congr_fun h x

theorem embedding_range_rep (a : J.alg.carrier) (w : (L₂).V) :
    (coeff E.dilation (E.idealRep a)).val w ∈ Set.range E.embedding := by
  have hi : Isometry E.embedding := AddMonoidHomClass.isometry_of_norm _ fun x => by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [← (L₂).inner_norm, E.embedding_inner, (L₁).inner_norm]
  have hc : IsClosed (Set.range E.embedding) := hi.isClosedEmbedding.isClosed_range
  have hs : Submodule.span ℂ (Set.range fun p : H × E.dilation.hilbert.V =>
      HilbertTensor.tmul E.dilation.hilbert H p.1 p.2) ≤
      (LinearMap.range E.embedding.toLinearMap).comap
        (coeff E.dilation (E.idealRep a)).val.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨v, n⟩, rfl⟩
    refine ⟨HilbertTensor.tmul M₀ H v (a * E.core.adjJ n), ?_⟩
    change E.embedding (HilbertTensor.tmul M₀ H v (a * E.core.adjJ n)) =
      (coeff E.dilation (E.idealRep a)).val (HilbertTensor.tmul E.dilation.hilbert H v n)
    rw [embedding_tmul, coeff_tmul, idealRep_val]
    rfl
  exact closure_minimal (fun y hy => hs hy) (hc.preimage (coeff E.dilation (E.idealRep a)).val.continuous)
    (HilbertTensor.dense_span_tmul E.dilation.hilbert H w)

end Bost.KK.Excision.SemiSplit
