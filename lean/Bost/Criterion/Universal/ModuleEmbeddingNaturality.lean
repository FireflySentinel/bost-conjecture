module

public import Bost.Criterion.Universal.HilbertTensorEmbedding
public import Bost.Criterion.Universal.HilbertTensorScalar
public import Bost.Criterion.Universal.HilbertTensorCorner

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal.ModuleEmbedding

open KK Statement Analytic

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} {E N L : EquivariantHilbertModule.{u} X.alg.action}
  [E.StronglyContinuous] [N.StronglyContinuous] [L.StronglyContinuous]
  [SeparableSpace E.hilbert.V] [SeparableSpace N.hilbert.V] [SeparableSpace L.hilbert.V]
  (i j : ModuleEmbedding E N)

local instance embeddingNaturalityCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

theorem corner_eq_of_map_eq (h : i.map=j.map) : i.corner=j.corner := by
  have ha : i.adjoint=j.adjoint := by
    ext y
    apply E.hilbert.eq_of_inner_eq
    intro x
    rw [← i.adjoint_inner,← j.adjoint_inner,h]
  apply EquivHom.ext
  intro T
  apply Subtype.ext
  apply Subtype.ext
  ext x
  change i.map (T.val.val (i.adjoint x))=j.map (T.val.val (j.adjoint x))
  rw [h,ha]

variable (V W : GHilbertSpace 𝕜 G) (f : V.H →ₗᵢ[𝕜] W.H) (hf : ∀ g x, f (V.U g x)=W.U g (f x))

theorem tensorEmbedding_scalar_comm :
    ((i.tensorEmbedding V).corner).comp (HilbertTensorScalar.tensorEmbedding N V W f hf).corner =
      ((HilbertTensorScalar.tensorEmbedding E V W f hf).corner).comp (i.tensorEmbedding W).corner := by
  rw [← corner_comp,← corner_comp]
  apply corner_eq_of_map_eq
  apply ContinuousLinearMap.ext
  intro x
  refine closure_minimal (s := (Submodule.span 𝕜 (Set.range fun p : V.H × E.hilbert.V =>
    HilbertTensor.tmul E.hilbert V.H p.1 p.2) : Set (HilbertTensor.hilb E.hilbert V.H).V)) ?_
    (isClosed_eq ((HilbertTensorScalar.tensorMap N V W f).continuous.comp (tensorMap i V).continuous)
      ((tensorMap i W).continuous.comp (HilbertTensorScalar.tensorMap E V W f).continuous))
    (HilbertTensor.dense_span_tmul E.hilbert V.H x)
  intro z hz
  change HilbertTensorScalar.tensorMap N V W f (tensorMap i V z) =
    tensorMap i W (HilbertTensorScalar.tensorMap E V W f z)
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨⟨v,a⟩,rfl⟩
    rw [tensorMap_tmul,HilbertTensorScalar.tensorMap_tmul,HilbertTensorScalar.tensorMap_tmul,tensorMap_tmul]
  | zero => simp only [map_zero]
  | add _ _ _ _ ha hb => simp only [map_add,ha,hb]
  | smul _ _ _ ha => simp only [map_smul,ha]

theorem tensorEmbedding_fixed_comm (v : V.H) (hv : ‖v‖=1) (hfix : ∀ g, V.U g v=v) :
    (HilbertTensor.scalarEmbedding E V v hv hfix).corner.comp (i.tensorEmbedding V).corner =
      i.corner.comp (HilbertTensor.scalarEmbedding N V v hv hfix).corner := by
  rw [← corner_comp,← corner_comp]
  apply corner_eq_of_map_eq
  apply ContinuousLinearMap.ext
  intro x
  change tensorMap i V (HilbertTensor.tmul E.hilbert V.H v x)=
    HilbertTensor.tmul N.hilbert V.H v (i.map x)
  exact tensorMap_tmul i V v x

end Bost.Criterion.Universal.ModuleEmbedding
