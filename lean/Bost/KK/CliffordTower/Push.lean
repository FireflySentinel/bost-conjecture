module

public import Bost.KK.CliffordTower.Product

@[expose] public section

noncomputable section
open TopologicalSpace Filter Topology Set ContinuousLinearMap CategoryTheory
open scoped InnerProductSpace

namespace Bost.KK.CliffordTower

open Analytic Statement Criterion.Universal

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] {Z Z' : Obj.{u} ℝ G} (φ : EquivHom Z Z')

def homCLM : Z.alg.carrier →L[ℝ] Z'.alg.carrier :=
  LinearMap.mkContinuous
    { toFun := φ.toHom
      map_add' := map_add φ.toHom
      map_smul' := fun r f => map_smul φ.toHom r f }
    1 fun f => by
      rw [one_mul]
      exact φ.norm_le f

theorem homCLM_apply (f : Z.alg.carrier) : homCLM φ f = φ.toHom f := rfl

local instance : Fact (IsCStar ℝ Z.alg.carrier) := ⟨Z.admissible.2.1⟩

local instance : Fact (IsCStar ℝ Z'.alg.carrier) := ⟨Z'.admissible.2.1⟩

def pushTerm (i : Fin 2) : (thilb Z (Fin 2)).V →L[ℝ]
    Z'.alg.carrier →L[ℝ] (thilb Z' (Fin 2)).V :=
  (ContinuousLinearMap.compL ℝ Z'.alg.carrier Z'.alg.carrier (thilb Z' (Fin 2)).V
      (HilbertTensor.tmul (Self Z') (Coord (Fin 2)) (EuclideanSpace.single i 1))).comp
    ((ContinuousLinearMap.mul ℝ Z'.alg.carrier).comp ((homCLM φ).comp (ann Z i)))

def pushT : (thilb Z (Fin 2)).V →L[ℝ] Z'.alg.carrier →L[ℝ] (thilb Z' (Fin 2)).V :=
  ∑ i, pushTerm φ i

theorem pushT_apply (e : (thilb Z (Fin 2)).V) (c : Z'.alg.carrier) :
    pushT φ e c = ∑ i : Fin 2, tm Z' (Fin 2) (EuclideanSpace.single i 1)
      (φ.toHom (ann Z i e) * c) := by
  rw [pushT, _root_.sum_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem pushT_tm (w : Coord (Fin 2)) (f : Z.alg.carrier) (c : Z'.alg.carrier) :
    pushT φ (tm Z (Fin 2) w f) c = tm Z' (Fin 2) w (φ.toHom f * c) := by
  have h (i : Fin 2) : φ.toHom (ann Z i (tm Z (Fin 2) w f)) * c = w i • (φ.toHom f * c) := by
    rw [ann_tm, ← homCLM_apply, map_smul, smul_mul_assoc]
    rfl
  rw [pushT_apply]
  conv_rhs => rw [← sum_single w, tm_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h]
  exact map_smul (HilbertTensor.tmul (Self Z') (Coord (Fin 2)) (EuclideanSpace.single i 1)) _ _

theorem pushT_inner (e e' : (thilb (Z) (Fin 2)).V) (c c' : Z'.alg.carrier) :
    (thilb Z' (Fin 2)).inner (pushT φ e c) (pushT φ e' c') =
      star c * (φ.toHom ((thilb (Z) (Fin 2)).inner e e') * c') := by
  have base (w w' : Coord (Fin 2)) (f f' : (Z).alg.carrier)
      (c c' : Z'.alg.carrier) :
      (thilb Z' (Fin 2)).inner (pushT φ (tm (Z) (Fin 2) w f) c)
          (pushT φ (tm (Z) (Fin 2) w' f') c') =
        star c * (φ.toHom ((thilb (Z) (Fin 2)).inner
          (tm (Z) (Fin 2) w f) (tm (Z) (Fin 2) w' f')) * c') := by
    have h : (thilb (Z) (Fin 2)).inner (tm (Z) (Fin 2) w f)
        (tm (Z) (Fin 2) w' f') = ⟪w, w'⟫_ℝ • (star f * f') :=
      HilbertTensor.inner_tmul (Self (Z)) (Coord (Fin 2)) w w' f f'
    rw [pushT_tm, pushT_tm, h, ← homCLM_apply, map_smul, homCLM_apply, map_mul, map_star]
    refine (HilbertTensor.inner_tmul (Self Z') (Coord (Fin 2)) w w' _ _).trans ?_
    change ⟪w, w'⟫_ℝ • (star (φ.toHom f * c) * (φ.toHom f' * c')) =
      star c * ((⟪w, w'⟫_ℝ • (star (φ.toHom f) * φ.toHom f')) * c')
    rw [star_mul, smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc]
  have half (w : Coord (Fin 2)) (f : (Z).alg.carrier)
      (e' : (thilb (Z) (Fin 2)).V) (c c' : Z'.alg.carrier) :
      (thilb Z' (Fin 2)).inner (pushT φ (tm (Z) (Fin 2) w f) c) (pushT φ e' c') =
        star c * (φ.toHom ((thilb (Z) (Fin 2)).inner
          (tm (Z) (Fin 2) w f) e') * c') := by
    have h : ((thilb Z' (Fin 2)).innerCLM (pushT φ (tm (Z) (Fin 2) w f) c)).comp
          ((pushT φ).flip c') =
        (ContinuousLinearMap.mul ℝ Z'.alg.carrier (star c)).comp
          (((ContinuousLinearMap.mul ℝ Z'.alg.carrier).flip c').comp
            ((homCLM φ).comp ((thilb (Z) (Fin 2)).innerCLM
              (tm (Z) (Fin 2) w f)))) :=
      ext_dense fun w' f' => base w w' f f' c c'
    exact DFunLike.congr_fun h e'
  have other (c c' : Z'.alg.carrier) :
      (thilb Z' (Fin 2)).inner (pushT φ e' c') (pushT φ e c) =
        star c' * (φ.toHom ((thilb (Z) (Fin 2)).inner e' e) * c) := by
    have h : ((thilb Z' (Fin 2)).innerCLM (pushT φ e' c')).comp ((pushT φ).flip c) =
        (ContinuousLinearMap.mul ℝ Z'.alg.carrier (star c')).comp
          (((ContinuousLinearMap.mul ℝ Z'.alg.carrier).flip c).comp
            ((homCLM φ).comp ((thilb (Z) (Fin 2)).innerCLM e'))) := by
      refine ext_dense fun w f => ?_
      have h₁ := congrArg star (half w f e' c c')
      rw [(thilb Z' (Fin 2)).inner_star, star_mul, star_mul, star_star, ← map_star,
        (thilb (Z) (Fin 2)).inner_star, mul_assoc] at h₁
      exact h₁
    exact DFunLike.congr_fun h e
  have h := congrArg star (other c c')
  rw [(thilb Z' (Fin 2)).inner_star, star_mul, star_mul, star_star, ← map_star,
    (thilb (Z) (Fin 2)).inner_star, mul_assoc] at h
  exact h

theorem pushT_right (e : (thilb (Z) (Fin 2)).V) (c c' : Z'.alg.carrier) :
    pushT φ e (c * c') = (thilb Z' (Fin 2)).right c' (pushT φ e c) := by
  have h : (pushT φ).flip (c * c') =
      ((thilb Z' (Fin 2)).right c').comp ((pushT φ).flip c) := by
    refine ext_dense fun w f => ?_
    change pushT φ (tm (Z) (Fin 2) w f) (c * c') =
      (thilb Z' (Fin 2)).right c' (pushT φ (tm (Z) (Fin 2) w f) c)
    rw [pushT_tm, pushT_tm, ← mul_assoc]
    exact (HilbertTensor.right_tmul_eq (Self Z') (Coord (Fin 2)) c' w _).symm
  exact DFunLike.congr_fun h e

theorem dense_pushT (hd : DenseRange φ.toHom) : Dense (Submodule.span ℝ (range fun p :
      (thilb Z (Fin 2)).V × Z'.alg.carrier => pushT φ p.1 p.2) : Set (thilb Z' (Fin 2)).V) := by
  let S := (Submodule.span ℝ (range fun p :
    (thilb Z (Fin 2)).V × Z'.alg.carrier => pushT φ p.1 p.2)).topologicalClosure
  have htm (w : Coord (Fin 2)) (g : Z'.alg.carrier) : tm Z' (Fin 2) w g ∈ S := by
    let L := HilbertTensor.tmul (Self Z') (Coord (Fin 2)) w
    have hcl : IsClosed (L ⁻¹' (S : Set (thilb Z' (Fin 2)).V)) :=
      (Submodule.isClosed_topologicalClosure _).preimage L.continuous
    have hmul (a c : Z'.alg.carrier) : L (a * star c) ∈ S := by
      have h : ∀ b, L (b * star c) ∈ S := by
        refine fun b => hd.induction_on (p := fun b => L (b * star c) ∈ S) b
          (hcl.preimage (continuous_mul_const (star c))) fun f => ?_
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span
          ⟨(tm Z (Fin 2) w f, star c), ?_⟩)
        change pushT φ (tm Z (Fin 2) w f) (star c) = L (φ.toHom f * star c)
        rw [pushT_tm]
      exact h a
    have hle : Submodule.span ℝ (range fun p : Z'.alg.carrier × Z'.alg.carrier =>
        p.1 * star p.2) ≤ S.comap L.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨a, c⟩, rfl⟩
      exact hmul a c
    exact closure_minimal (fun a ha => hle ha) hcl
      (RealCStar.mem_closure_span_mul_star_rclike Z'.admissible.2.1 g)
  intro x
  have hle : Submodule.span ℝ (range fun p : Coord (Fin 2) × Z'.alg.carrier =>
      tm Z' (Fin 2) p.1 p.2) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨w, g⟩, rfl⟩
    exact htm w g
  change x ∈ (S : Set (thilb Z' (Fin 2)).V)
  exact closure_minimal (fun a ha => hle ha) (Submodule.isClosed_topologicalClosure _)
    (dense_tm x)

end Bost.KK.CliffordTower
