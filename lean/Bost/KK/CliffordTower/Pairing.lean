module

public import Bost.KK.CliffordTower.Frame
public import Bost.KK.CliffordTower.Tensor

@[expose] public section

noncomputable section
open TopologicalSpace Filter Topology Set ContinuousLinearMap CategoryTheory
open scoped ZeroAtInfty BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace
  Kronecker

namespace Bost.KK.CliffordTower

open Analytic Statement Factorization.Kernel BottScalarCycle BottTensor Criterion.Universal
  Suspension

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

section Product

variable {X : Obj.{u} ℝ G} (T : Tower X) {κ κ₂ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype κ₂] [DecidableEq κ₂] [Nonempty κ₂] {n : ℕ} (F : Frame κ n) (F₂ : Frame κ₂ 1)
  (m : Fin n → (T.E →ᵇ ℝ)) (w : Fin 1 → ((base T.Z).step.E →ᵇ ℝ))
  (M : Fin (n + 1) → (T.E × ℝ →ᵇ ℝ))

local notation "B" => T.Z.alg.carrier
local instance : Fact (IsCStar ℝ T.Z.alg.carrier) := ⟨T.Z.admissible.2.1⟩

local instance : Fact (IsCStar ℝ T.Z.susp.alg.carrier) := ⟨T.Z.susp.admissible.2.1⟩

local instance : StarRing (thilb T.Z.susp (κ × κ₂)).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable
    (thilb T.Z.susp (κ × κ₂))

local instance : StarRing (Self T.Z.susp).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (Self T.Z.susp)

def outer : (T.E × ℝ →ᵇ ℝ) :=
  (w 0).compContinuous ⟨fun p => (PUnit.unit, p.2), continuous_const.prodMk continuous_snd⟩

def inner (i : Fin n) : (T.E × ℝ →ᵇ ℝ) :=
  (m i).compContinuous ⟨Prod.fst, continuous_fst⟩

def term (p : κ × κ₂) : (thilb T.Z κ).V →L[ℝ] (thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp (κ × κ₂)).V :=
  (ContinuousLinearMap.compL ℝ (thilb T.Z.susp κ₂).V T.Z.susp.alg.carrier (thilb T.Z.susp (κ × κ₂)).V
      (HilbertTensor.tmul (Self T.Z.susp) (Coord (κ × κ₂)) (EuclideanSpace.single p 1))).comp
    ((inc T).bilinearComp (ann T.Z p.1) (ann T.Z.susp p.2))

def Tmap : (thilb T.Z κ).V →L[ℝ] (thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp (κ × κ₂)).V := ∑ p, term T p

theorem Tmap_apply (x : (thilb T.Z κ).V) (y : (thilb T.Z.susp κ₂).V) : Tmap T x y =
    ∑ p : κ × κ₂, tm T.Z.susp (κ × κ₂) (EuclideanSpace.single p 1)
      (inc T (ann T.Z p.1 x) (ann T.Z.susp p.2 y)) := by
  rw [Tmap, _root_.sum_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun p _ => rfl

theorem tm_sum {Y : Obj.{u} ℝ G} {ι κ' : Type} [Fintype ι] [Fintype κ'] (c : ι → ℝ)
    (e : ι → Coord κ') (g : Y.alg.carrier) :
    tm Y κ' (∑ i, c i • e i) g = ∑ i, c i • tm Y κ' (e i) g := by
  change (HilbertTensor.tmul (Self Y) (Coord κ')) (∑ i, c i • e i) g = _
  rw [map_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, _root_.smul_apply]

theorem Tmap_tm (v : Coord κ) (z : B) (u : Coord κ₂) (f : T.Z.susp.alg.carrier) :
    Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f) = tm T.Z.susp (κ × κ₂) (cross v u) (inc T z f) := by
  rw [Tmap_apply, ← sum_cross, tm_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ann_tm, ann_tm]
  have h : inc T (v p.1 • z) (u p.2 • (show T.Z.susp.alg.carrier from f)) =
      (v p.1 * u p.2) • inc T z f := by
    change inc T (v p.1 • z) (u p.2 • f) = _
    rw [map_smul, map_smul, _root_.smul_apply, smul_smul, mul_comm]
  rw [h]
  exact map_smul (HilbertTensor.tmul (Self T.Z.susp) (Coord (κ × κ₂))
    (EuclideanSpace.single p 1)) _ _

variable (hm : Tendsto (1 - ∑ i, m i * m i : T.E →ᵇ ℝ) (cocompact T.E) (𝓝 0))
  (hw : Tendsto (1 - ∑ i, w i * w i : (base T.Z).step.E →ᵇ ℝ)
    (cocompact (base T.Z).step.E) (𝓝 0))
  (hM : Tendsto (1 - ∑ i, M i * M i : T.E × ℝ →ᵇ ℝ) (cocompact (T.E × ℝ)) (𝓝 0))
  (hin : ∀ i : Fin n, Decays T (M i.castSucc))
  (hout : Decays T (outer T w - M (Fin.last n)))
  (q : T.E × ℝ →ᵇ ℝ) (hq : ∑ i : Fin n, inner T m i * M i.castSucc = q * q)

local notation "c₁" => cycle T F m hm
set_option quotPrecheck false in
local notation "c₂" => cycle (base T.Z).step F₂ w hw
local notation "c₃" => cycle T.step (F.product F₂) M hM

def outerOp : (thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp κ₂).V :=
  (operator (base T.Z).step F₂ w).val

def fullOp : (thilb T.Z.susp (κ × κ₂)).adjointable := operator T.step (F.product F₂) M

def fullRep (a : X.alg.carrier) : (thilb T.Z.susp (κ × κ₂)).adjointable := repAdj T.step a

omit [DecidableEq κ] [Nonempty κ] in
theorem Tmap_inner_tm (v v' : Coord κ) (z z' : B) (u u' : Coord κ₂) (f f' : T.Z.susp.alg.carrier) :
    (thilb T.Z.susp (κ × κ₂)).inner (tm T.Z.susp (κ × κ₂) (cross v u) (inc T z f))
        (tm T.Z.susp (κ × κ₂) (cross v' u') (inc T z' f')) =
      (thilb T.Z.susp κ₂).inner (tm T.Z.susp κ₂ u f)
        ((c₂).representation ((thilb T.Z κ).inner (tm T.Z κ v z) (tm T.Z κ v' z'))
          (tm T.Z.susp κ₂ u' f')) := by
  have h₁ : (thilb T.Z κ).inner (tm T.Z κ v z) (tm T.Z κ v' z') = ⟪v, v'⟫_ℝ • (star z * z') :=
    HilbertTensor.inner_tmul (Self T.Z) (Coord κ) v v' z z'
  have h₂ : (c₂).representation (⟪v, v'⟫_ℝ • (star z * z')) (tm T.Z.susp κ₂ u' f') =
      tm T.Z.susp κ₂ u' (inc T (⟪v, v'⟫_ℝ • (star z * z')) f') :=
    representation_tm (base T.Z).step (⟪v, v'⟫_ℝ • (star z * z')) u' f'
  rw [h₁, h₂]
  erw [HilbertTensor.inner_tmul, HilbertTensor.inner_tmul]
  rw [inner_cross]
  refine ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t => ?_
  change (⟪v, v'⟫_ℝ * ⟪u, u'⟫_ℝ) • (star (z * values T f t) * (z' * values T f' t)) =
    ⟪u, u'⟫_ℝ • (star (values T f t) * ((⟪v, v'⟫_ℝ • (star z * z')) * values T f' t))
  rw [star_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  simp only [mul_assoc]

def repLinear : B →L[ℝ] ((thilb T.Z.susp κ₂).V →L[ℝ] (thilb T.Z.susp κ₂).V) :=
  LinearMap.mkContinuous
    { toFun := fun a => (c₂).representation a
      map_add' := fun a b => map_add (c₂).representation a b
      map_smul' := fun r a => map_smul (c₂).representation r a }
    1 fun a => by
      rw [one_mul]
      exact (c₂).representation_bound a

theorem Tmap_inner (x x' : (thilb T.Z κ).V) (y y' : (thilb T.Z.susp κ₂).V) :
    (thilb T.Z.susp (κ × κ₂)).inner (Tmap T x y) (Tmap T x' y') =
      (thilb T.Z.susp κ₂).inner y ((c₂).representation ((thilb T.Z κ).inner x x') y') := by
  have half (v : Coord κ) (z : B) (u : Coord κ₂) (f : T.Z.susp.alg.carrier) (x' : (thilb T.Z κ).V) (y' : (thilb T.Z.susp κ₂).V) :
      (thilb T.Z.susp (κ × κ₂)).inner (Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f)) (Tmap T x' y') =
        (thilb T.Z.susp κ₂).inner (tm T.Z.susp κ₂ u f)
          ((c₂).representation ((thilb T.Z κ).inner (tm T.Z κ v z) x') y') := by
    have h : (((thilb T.Z.susp (κ × κ₂)).innerCLM
          (Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f))).comp ((Tmap T).flip y')) =
        ((thilb T.Z.susp κ₂).innerCLM (tm T.Z.susp κ₂ u f)).comp
          (((ContinuousLinearMap.apply ℝ (thilb T.Z.susp κ₂).V y').comp
            (repLinear T F₂ w hw)).comp
            ((thilb T.Z κ).innerCLM (tm T.Z κ v z))) := by
      refine ext_dense fun v' z' => ?_
      have h' : ((thilb T.Z.susp (κ × κ₂)).innerCLM
            (Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f))).comp (Tmap T (tm T.Z κ v' z')) =
          ((thilb T.Z.susp κ₂).innerCLM (tm T.Z.susp κ₂ u f)).comp
            ((c₂).representation ((thilb T.Z κ).inner (tm T.Z κ v z) (tm T.Z κ v' z'))) := by
        refine ext_dense fun u' f' => ?_
        change (thilb T.Z.susp (κ × κ₂)).inner (Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f))
            (Tmap T (tm T.Z κ v' z') (tm T.Z.susp κ₂ u' f')) =
          (thilb T.Z.susp κ₂).inner (tm T.Z.susp κ₂ u f)
            ((c₂).representation ((thilb T.Z κ).inner (tm T.Z κ v z) (tm T.Z κ v' z'))
              (tm T.Z.susp κ₂ u' f'))
        rw [Tmap_tm, Tmap_tm]
        exact Tmap_inner_tm T F₂ w hw v v' z z' u u' f f'
      exact DFunLike.congr_fun h' y'
    exact DFunLike.congr_fun h x'
  have other : (thilb T.Z.susp (κ × κ₂)).inner (Tmap T x' y') (Tmap T x y) =
      (thilb T.Z.susp κ₂).inner y' ((c₂).representation ((thilb T.Z κ).inner x' x) y) := by
    have h : (((thilb T.Z.susp (κ × κ₂)).innerCLM (Tmap T x' y')).comp ((Tmap T).flip y)) =
        ((thilb T.Z.susp κ₂).innerCLM y').comp
          (((ContinuousLinearMap.apply ℝ (thilb T.Z.susp κ₂).V y).comp
            (repLinear T F₂ w hw)).comp
            ((thilb T.Z κ).innerCLM x')) := by
      refine ext_dense fun v z => ?_
      have h' : ((thilb T.Z.susp (κ × κ₂)).innerCLM (Tmap T x' y')).comp (Tmap T (tm T.Z κ v z)) =
          ((thilb T.Z.susp κ₂).innerCLM y').comp
            ((c₂).representation ((thilb T.Z κ).inner x' (tm T.Z κ v z))) := by
        refine ext_dense fun u f => ?_
        change (thilb T.Z.susp (κ × κ₂)).inner (Tmap T x' y')
            (Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f)) =
          (thilb T.Z.susp κ₂).inner y'
            ((c₂).representation ((thilb T.Z κ).inner x' (tm T.Z κ v z)) (tm T.Z.susp κ₂ u f))
        have ha := (c₂).representation_star ((thilb T.Z κ).inner (tm T.Z κ v z) x') y'
          (tm T.Z.susp κ₂ u f)
        have hs : star ((thilb T.Z κ).inner (tm T.Z κ v z) x') =
            (thilb T.Z κ).inner x' (tm T.Z κ v z) := (thilb T.Z κ).inner_star _ _
        rw [hs] at ha
        exact ((thilb T.Z.susp (κ × κ₂)).inner_star _ _).symm.trans
          ((congrArg star (half v z u f x' y')).trans
            (((thilb T.Z.susp κ₂).inner_star _ _).trans ha))
      exact DFunLike.congr_fun h' y
    exact DFunLike.congr_fun h x
  have hs := congrArg star other
  rw [(thilb T.Z.susp (κ × κ₂)).inner_star] at hs
  refine hs.trans ?_
  have ha := (c₂).representation_star ((thilb T.Z κ).inner x' x) y y'
  have h₁ : star ((thilb T.Z κ).inner x' x) = (thilb T.Z κ).inner x x' :=
    (thilb T.Z κ).inner_star _ _
  rw [h₁] at ha
  refine ((c₂).E.hilbert.inner_star _ _).trans ?_
  exact ha

theorem dense_Tmap : Dense (Submodule.span ℝ (range fun p : (thilb T.Z κ).V × (thilb T.Z.susp κ₂).V => Tmap T p.1 p.2) :
    Set (thilb T.Z.susp (κ × κ₂)).V) := by
  let S := (Submodule.span ℝ (range fun p : (thilb T.Z κ).V × (thilb T.Z.susp κ₂).V => Tmap T p.1 p.2)).topologicalClosure
  have hs (p : κ × κ₂) (g : T.Z.susp.alg.carrier) :
      tm T.Z.susp (κ × κ₂) (EuclideanSpace.single p 1) g ∈ S := by
    let L := HilbertTensor.tmul (Self T.Z.susp) (Coord (κ × κ₂)) (EuclideanSpace.single p 1)
    have hle : Submodule.span ℝ (range fun r : B × T.Z.susp.alg.carrier => inc T r.1 r.2) ≤
        S.comap L.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨z, f⟩, rfl⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨(tm T.Z κ (EuclideanSpace.single p.1 1) z,
          tm T.Z.susp κ₂ (EuclideanSpace.single p.2 1) f), ?_⟩)
      change Tmap T (tm T.Z κ (EuclideanSpace.single p.1 1) z)
        (tm T.Z.susp κ₂ (EuclideanSpace.single p.2 1) f) = L (inc T z f)
      rw [Tmap_tm, cross_single]
    have hcl : IsClosed (L ⁻¹' (S : Set (thilb T.Z.susp (κ × κ₂)).V)) :=
      (Submodule.isClosed_topologicalClosure _).preimage L.continuous
    exact closure_minimal (fun a ha => hle ha) hcl (dense_inc T g)
  have htm (u : Coord (κ × κ₂)) (g : T.Z.susp.alg.carrier) : tm T.Z.susp (κ × κ₂) u g ∈ S := by
    have h : tm T.Z.susp (κ × κ₂) u g =
        ∑ p, u p • tm T.Z.susp (κ × κ₂) (EuclideanSpace.single p 1) g := by
      conv_lhs => rw [← sum_single u]
      exact tm_sum _ _ _
    rw [h]
    exact S.sum_mem fun p _ => S.smul_mem _ (hs p g)
  intro x
  have hle : Submodule.span ℝ (range fun p : Coord (κ × κ₂) × T.Z.susp.alg.carrier =>
      tm T.Z.susp (κ × κ₂) p.1 p.2) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨u, g⟩, rfl⟩
    exact htm u g
  change x ∈ (S : Set (thilb T.Z.susp (κ × κ₂)).V)
  exact closure_minimal (fun a ha => hle ha) (Submodule.isClosed_topologicalClosure _)
    (dense_tm x)

theorem Tmap_rep (a : X.alg.carrier) (x : (thilb T.Z κ).V) (y : (thilb T.Z.susp κ₂).V) :
    (c₃).representation a (Tmap T x y) = Tmap T ((c₁).representation a x) y := by
  have h : ((c₃).representation a).comp ((Tmap T).flip y) =
      ((Tmap T).flip y).comp ((c₁).representation a) := by
    refine ext_dense fun v z => ?_
    have h' : ((c₃).representation a).comp (Tmap T (tm T.Z κ v z)) =
        Tmap T ((c₁).representation a (tm T.Z κ v z)) := by
      refine ext_dense fun u f => ?_
      have h₁ : (c₁).representation a (tm T.Z κ v z) = tm T.Z κ v ((T.rep a).val z) :=
        representation_tm T a v z
      change (c₃).representation a (Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f)) =
        Tmap T ((c₁).representation a (tm T.Z κ v z)) (tm T.Z.susp κ₂ u f)
      rw [h₁, Tmap_tm, Tmap_tm]
      refine (representation_tm T.step a (cross v u) (inc T z f)).trans ?_
      refine congrArg (tm T.Z.susp (κ × κ₂) (cross v u)) (ZeroAtInftyContinuousMap.ext fun t => ?_)
      exact (T.rep_isAdjoint a).rightLinear z (values T f t)
    exact DFunLike.congr_fun h' y
  exact DFunLike.congr_fun h x

theorem Tmap_grading (x : (thilb T.Z κ).V) (y : (thilb T.Z.susp κ₂).V) :
    (c₃).grading.val (Tmap T x y) = Tmap T ((c₁).grading.val x) ((c₂).grading.val y) := by
  have h : (c₃).grading.val.comp ((Tmap T).flip y) =
      ((Tmap T).flip ((c₂).grading.val y)).comp (c₁).grading.val := by
    refine ext_dense fun v z => ?_
    have h' : (c₃).grading.val.comp (Tmap T (tm T.Z κ v z)) =
        (Tmap T ((c₁).grading.val (tm T.Z κ v z))).comp (c₂).grading.val := by
      refine ext_dense fun u f => ?_
      have h₁ : (c₁).grading.val (tm T.Z κ v z) = tm T.Z κ (matrixOp κ F.grading v) z :=
        amp_tm F.grading v z
      have h₂ : (c₂).grading.val (tm T.Z.susp κ₂ u f) = tm T.Z.susp κ₂ (matrixOp κ₂ F₂.grading u) f :=
        amp_tm F₂.grading u f
      change (c₃).grading.val (Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f)) =
        Tmap T ((c₁).grading.val (tm T.Z κ v z)) ((c₂).grading.val (tm T.Z.susp κ₂ u f))
      rw [h₁, h₂, Tmap_tm, Tmap_tm, ← matrixOp_cross]
      exact amp_tm (F.product F₂).grading (cross v u) (inc T z f)
    exact DFunLike.congr_fun h' y
  exact DFunLike.congr_fun h x

theorem Tmap_act (g : G) (x : (thilb T.Z κ).V) (y : (thilb T.Z.susp κ₂).V) :
    (c₃).E.act g (Tmap T x y) = Tmap T ((c₁).E.act g x) ((c₂).E.act g y) := by
  let a₁ := ((c₁).E.act g).toLinearIsometry.toContinuousLinearMap
  let a₂ := ((c₂).E.act g).toLinearIsometry.toContinuousLinearMap
  let a₃ := ((c₃).E.act g).toLinearIsometry.toContinuousLinearMap
  have h : a₃.comp ((Tmap T).flip y) = ((Tmap T).flip (a₂ y)).comp a₁ := by
    refine ext_dense fun v z => ?_
    have h' : a₃.comp (Tmap T (tm T.Z κ v z)) = (Tmap T (a₁ (tm T.Z κ v z))).comp a₂ := by
      refine ext_dense fun u f => ?_
      have h₁ : a₁ (tm T.Z κ v z) = tm T.Z κ v (T.Z.alg.action g z) := act_tm g v z
      have h₂ : a₂ (tm T.Z.susp κ₂ u f) = tm T.Z.susp κ₂ u (T.Z.susp.alg.action g f) := act_tm g u f
      change a₃ (Tmap T (tm T.Z κ v z) (tm T.Z.susp κ₂ u f)) =
        Tmap T (a₁ (tm T.Z κ v z)) (a₂ (tm T.Z.susp κ₂ u f))
      rw [h₁, h₂, Tmap_tm, Tmap_tm]
      refine (act_tm g (cross v u) (inc T z f)).trans ?_
      refine congrArg (tm T.Z.susp (κ × κ₂) (cross v u)) (ZeroAtInftyContinuousMap.ext fun t => ?_)
      exact map_mul (T.Z.alg.action g) z (values T f t)
    exact DFunLike.congr_fun h' y
  exact DFunLike.congr_fun h x

end Product

end Bost.KK.CliffordTower
