module

public import Bost.KK.Gluing.Equivariant

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C D L : Obj.{u} 𝕜 G}

variable {M : HilbertModule.{_,_,u} 𝕜 B.alg.carrier} {N : HilbertModule.{_,_,u} 𝕜 C.alg.carrier}
  {R : HilbertModule.{_,_,u} 𝕜 L.alg.carrier} {P : Diagram D B C L}

theorem Matching.adj_sa (H : Matching P M N R) (T : M.adjointable) (U : N.adjointable)
    (h : H.Good T.val U.val) (ht : star T = T) (hu : star U = U)
    (h' : H.Good (star T).val (star U).val) : star (H.adj T U h h') = H.adj T U h h' := by
  apply Subtype.ext
  apply (H.moduleObj.isAdjoint_star _).unique
  exact H.op_adjoint h h (by simpa only [ht] using M.isAdjoint_star T)
    (by simpa only [hu] using N.isAdjoint_star U)

namespace Agreement

variable {x : A.Cycle B} {y : A.Cycle C} {H : Matching P x.E.hilbert y.E.hilbert R}
  (K : Agreement x y H)

def grading : H.moduleObj.adjointable :=
  H.adj x.grading y.grading K.grad (by rw [x.grading_star,y.grading_star]; exact K.grad)

theorem grading_star : star K.grading = K.grading :=
  H.adj_sa _ _ _ x.grading_star y.grading_star _

theorem grading_square : K.grading * K.grading = 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro p
  apply H.ext_vec
  · exact congrArg (fun T : x.E.hilbert.adjointable => T.val (H.left p)) (x.grading_square)
  · exact congrArg (fun T : y.E.hilbert.adjointable => T.val (H.rightProj p)) (y.grading_square)

theorem grading_equivariant (g : G) : K.E.translate g K.grading = K.grading := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro p
  apply H.ext_vec
  · exact congrArg (fun T : x.E.hilbert.adjointable => T.val (H.left p)) (x.grading_equivariant g)
  · exact congrArg (fun T : y.E.hilbert.adjointable => T.val (H.rightProj p)) (y.grading_equivariant g)

def operator : H.moduleObj.adjointable :=
  H.adj x.operator y.operator K.op (by rw [K.sa₁,K.sa₂]; exact K.op)

theorem operator_star : star K.operator = K.operator :=
  H.adj_sa _ _ _ K.sa₁ K.sa₂ _

theorem operator_odd : K.grading * K.operator = -(K.operator * K.grading) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro p
  apply H.ext_vec
  · exact congrArg (fun T : x.E.hilbert.adjointable => T.val (H.left p)) (x.operator_odd)
  · exact congrArg (fun T : y.E.hilbert.adjointable => T.val (H.rightProj p)) (y.operator_odd)

def representation : A.alg.carrier →ₙₐ[𝕜] (H.moduleObj.V →L[𝕜] H.moduleObj.V) where
  toFun a := H.op (x.representation a) (y.representation a) (K.rep a)
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro p
    apply H.ext_vec
    · exact DFunLike.congr_fun (map_zero x.representation) (H.left p)
    · exact DFunLike.congr_fun (map_zero y.representation) (H.rightProj p)
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro p
    apply H.ext_vec
    · exact DFunLike.congr_fun (map_add x.representation a b) (H.left p)
    · exact DFunLike.congr_fun (map_add y.representation a b) (H.rightProj p)
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro p
    apply H.ext_vec
    · exact DFunLike.congr_fun (map_mul x.representation a b) (H.left p)
    · exact DFunLike.congr_fun (map_mul y.representation a b) (H.rightProj p)
  map_smul' r a := by
    apply ContinuousLinearMap.ext
    intro p
    apply H.ext_vec
    · exact DFunLike.congr_fun (map_smul x.representation r a) (H.left p)
    · exact DFunLike.congr_fun (map_smul y.representation r a) (H.rightProj p)

theorem representation_star (a : A.alg.carrier) :
    H.moduleObj.IsAdjoint (K.representation a) (K.representation (star a)) :=
  H.op_adjoint _ _ (x.representation_star a) (y.representation_star a)

theorem representation_mem (a : A.alg.carrier) :
    K.representation a ∈ H.moduleObj.adjointable :=
  ⟨_, K.representation_star a⟩

theorem representation_bound (a : A.alg.carrier) : ‖K.representation a‖ ≤ ‖a‖ :=
  H.norm_bound (norm_nonneg a) (x.representation_bound a) (y.representation_bound a) (K.rep a)

theorem representation_even (a : A.alg.carrier) : K.grading.val * K.representation a = K.representation a * K.grading.val := by
  apply ContinuousLinearMap.ext
  intro p
  apply H.ext_vec
  · exact congrArg (fun T : x.E.hilbert.V →L[𝕜] x.E.hilbert.V => T (H.left p)) (x.representation_even a)
  · exact congrArg (fun T : y.E.hilbert.V →L[𝕜] y.E.hilbert.V => T (H.rightProj p)) (y.representation_even a)

theorem representation_equivariant (g : G) (a : A.alg.carrier) : K.E.translateMap g (K.representation a) = K.representation (A.alg.action g a) := by
  apply ContinuousLinearMap.ext
  intro p
  apply H.ext_vec
  · exact congrArg (fun T : x.E.hilbert.V →L[𝕜] x.E.hilbert.V => T (H.left p)) (x.representation_equivariant g a)
  · exact congrArg (fun T : y.E.hilbert.V →L[𝕜] y.E.hilbert.V => T (H.rightProj p)) (y.representation_equivariant g a)

end Agreement
end Bost.KK.Gluing
