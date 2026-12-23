module

public import Bost.Criterion.GammaLift.Multiplier
public import Bost.Criterion.Universal.CompactAlgebra

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty CStarAlgebra MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK Analytic Criterion.Gamma Criterion.Universal

universe u v w

section Unit

variable (Y : Type w) [TopologicalSpace Y]

def unitFilter : Filter C₀(Y, ℂ) := by
  let : PartialOrder C₀(Y, ℂ) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C₀(Y, ℂ) := CStarAlgebra.spectralOrderedRing _
  exact CStarAlgebra.approximateUnit C₀(Y, ℂ)

instance unitFilter_neBot : NeBot (unitFilter Y) := by
  let : PartialOrder C₀(Y, ℂ) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C₀(Y, ℂ) := CStarAlgebra.spectralOrderedRing _
  exact (CStarAlgebra.increasingApproximateUnit C₀(Y, ℂ)).neBot

theorem unitFilter_norm : ∀ᶠ f in unitFilter Y, ‖f‖ ≤ 1 := by
  let : PartialOrder C₀(Y, ℂ) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C₀(Y, ℂ) := CStarAlgebra.spectralOrderedRing _
  exact (CStarAlgebra.increasingApproximateUnit C₀(Y, ℂ)).eventually_norm

theorem unitFilter_tendsto (h : C₀(Y, ℂ)) :
    Tendsto (fun f => f * h) (unitFilter Y) (𝓝 h) := by
  let : PartialOrder C₀(Y, ℂ) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C₀(Y, ℂ) := CStarAlgebra.spectralOrderedRing _
  exact (CStarAlgebra.increasingApproximateUnit C₀(Y, ℂ)).tendsto_mul_right h

end Unit

theorem tendsto_of_dense {J V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (l : Filter J)
    (T : J → V →L[ℂ] V) (hT : ∀ᶠ j in l, ‖T j‖ ≤ 1) (s : Set V)
    (h : ∀ x ∈ s, Tendsto (fun j => T j x) l (𝓝 x)) (x : V)
    (hx : x ∈ closure (Submodule.span ℂ s : Set V)) :
    Tendsto (fun j => T j x) l (𝓝 x) := by
  have hspan (y : V) (hy : y ∈ Submodule.span ℂ s) : Tendsto (fun j => T j y) l (𝓝 y) := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simpa only [map_zero] using tendsto_const_nhds
    | add a b _ _ ha hb => simpa only [map_add] using ha.add hb
    | smul r a _ ha => simpa only [map_smul] using ha.const_smul r
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 3) (by positivity)
  filter_upwards [hT, Metric.tendsto_nhds.mp (hspan y hy) (ε / 3) (by positivity)] with j hj hjy
  have h1 : dist (T j x) (T j y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((T j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hj)
  have h2 := dist_triangle4 (T j x) (T j y) y x
  rw [dist_comm y x] at h2
  linarith

theorem tendsto_of_sub {J A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (L : A →L[ℂ] B) (l : Filter J) (f : J → A)
    (g : J → B) (a : A) (b : B) (h1 : Tendsto f l (𝓝 a))
    (h2 : Tendsto (fun j => g j - L (f j)) l (𝓝 (b - L a))) : Tendsto g l (𝓝 b) := by
  have h := h2.add ((L.continuous.tendsto _).comp h1)
  rw [sub_add_cancel] at h
  exact h.congr fun j => sub_add_cancel _ _

section Action

variable {G : Type v} [Group G] [TopologicalSpace G] {D : Obj.{u} ℂ G}
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] (θ : CentralAction D Y)

theorem central_norm_le (f : C₀(Y, ℂ)) (d : D.alg.carrier) :
    ‖(θ.hom f).fst d‖ ≤ ‖f‖ * ‖d‖ :=
  (multiplier_norm_le (θ.hom f) d).trans (mul_le_mul_of_nonneg_right
    (NonUnitalStarAlgHom.norm_apply_le θ.hom f) (norm_nonneg d))

theorem central_tendsto (d : D.alg.carrier) :
    Tendsto (fun f => (θ.hom f).fst d) (unitFilter Y) (𝓝 d) := by
  refine tendsto_of_dense (unitFilter Y) (fun f => (θ.hom f).fst)
    ((unitFilter_norm Y).mono fun f hf => ?_) _ ?_ d (θ.nondegenerate d)
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d =>
      (central_norm_le θ f d).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg d))
  · rintro _ ⟨h, e, rfl⟩
    have hm (f : C₀(Y, ℂ)) : (θ.hom f).fst ((θ.hom h).fst e) = (θ.hom (f * h)).fst e := by
      rw [map_mul]; rfl
    refine Tendsto.congr (fun f => (hm f).symm) ?_
    have hc : Continuous fun f => (θ.hom f).fst e := by
      refine AddMonoidHomClass.continuous_of_bound
        (AddMonoidHom.mk' (fun f => (θ.hom f).fst e) fun a b => by rw [map_add]; rfl) ‖e‖
        fun f => ?_
      exact (central_norm_le θ f e).trans_eq (mul_comm _ _)
    exact (hc.tendsto h).comp (unitFilter_tendsto Y h)

end Action

structure CentralData {G : Type v} [Group G] [TopologicalSpace G] (A : Obj.{u} ℂ G)
    (Y : Type w) [TopologicalSpace Y] [MulAction G Y] where
  op : C₀(Y, ℂ) → A.alg.carrier → A.alg.carrier
  mul_left (f : C₀(Y, ℂ)) (a b : A.alg.carrier) : op f (a * b) = op f a * b
  mul_right (f : C₀(Y, ℂ)) (a b : A.alg.carrier) : op f (a * b) = a * op f b
  add_right (f : C₀(Y, ℂ)) (a b : A.alg.carrier) : op f (a + b) = op f a + op f b
  smul_right (f : C₀(Y, ℂ)) (r : ℂ) (a : A.alg.carrier) : op f (r • a) = r • op f a
  bound (f : C₀(Y, ℂ)) (a : A.alg.carrier) : ‖op f a‖ ≤ ‖f‖ * ‖a‖
  add_left (f h : C₀(Y, ℂ)) (a : A.alg.carrier) : op (f + h) a = op f a + op h a
  smul_left (r : ℂ) (f : C₀(Y, ℂ)) (a : A.alg.carrier) : op (r • f) a = r • op f a
  mul_fun (f h : C₀(Y, ℂ)) (a : A.alg.carrier) : op (f * h) a = op f (op h a)
  star_op (f : C₀(Y, ℂ)) (a : A.alg.carrier) : star (op f a) = op (star f) (star a)
  equivariant (g : G) (f f' : C₀(Y, ℂ)) (hf : ∀ y, f' y = f (g⁻¹ • y)) (a : A.alg.carrier) :
    op f' (A.alg.action g a) = A.alg.action g (op f a)
  tendsto (a : A.alg.carrier) : Tendsto (fun f => op f a) (unitFilter Y) (𝓝 a)

namespace CentralData

variable {G : Type v} [Group G] [TopologicalSpace G] {A : Obj.{u} ℂ G}
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] (σ : CentralData A Y)

def operator (f : C₀(Y, ℂ)) : A.alg.carrier →L[ℂ] A.alg.carrier :=
  LinearMap.mkContinuous ⟨⟨σ.op f, σ.add_right f⟩, σ.smul_right f⟩ ‖f‖ (σ.bound f)

def multiplier (f : C₀(Y, ℂ)) : 𝓜(ℂ, A.alg.carrier) where
  toProd := (σ.operator f, σ.operator f)
  central a b := by
    change σ.op f a * b = a * σ.op f b
    rw [← σ.mul_left, σ.mul_right]

def hom : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, A.alg.carrier) where
  toFun := σ.multiplier
  map_smul' r f := DoubleCentralizer.ext _ _ _ _ (Prod.ext
    (ContinuousLinearMap.ext (σ.smul_left r f)) (ContinuousLinearMap.ext (σ.smul_left r f)))
  map_zero' := by
    have h (a : A.alg.carrier) : σ.op 0 a = 0 := by
      have := σ.smul_left 0 0 a
      rwa [zero_smul, zero_smul] at this
    exact DoubleCentralizer.ext _ _ _ _
      (Prod.ext (ContinuousLinearMap.ext h) (ContinuousLinearMap.ext h))
  map_add' f h := DoubleCentralizer.ext _ _ _ _ (Prod.ext
    (ContinuousLinearMap.ext (σ.add_left f h)) (ContinuousLinearMap.ext (σ.add_left f h)))
  map_mul' f h := DoubleCentralizer.ext _ _ _ _ (Prod.ext
    (ContinuousLinearMap.ext (σ.mul_fun f h))
    (ContinuousLinearMap.ext fun a => by
      change σ.op (f * h) a = σ.op h (σ.op f a)
      rw [mul_comm, σ.mul_fun]))
  map_star' f := DoubleCentralizer.ext _ _ _ _ (Prod.ext
    (ContinuousLinearMap.ext fun a => by
      change σ.op (star f) a = star (σ.op f (star a))
      rw [σ.star_op, star_star])
    (ContinuousLinearMap.ext fun a => by
      change σ.op (star f) a = star (σ.op f (star a))
      rw [σ.star_op, star_star]))

def toAction : CentralAction A Y where
  hom := σ.hom
  central _ _ := rfl
  equivariant := σ.equivariant
  nondegenerate a := mem_closure_of_tendsto (σ.tendsto a)
    (Eventually.of_forall fun f => Submodule.subset_span ⟨f, a, rfl⟩)

theorem toAction_fst (f : C₀(Y, ℂ)) (a : A.alg.carrier) : (σ.toAction.hom f).fst a = σ.op f a :=
  rfl

end CentralData

section Restrict

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G}
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] (θ : CentralAction A Y)
  (j : EquivHom B A) (hj : Function.Injective j.toHom)
  (h : ∀ (f : C₀(Y, ℂ)) (b : B.alg.carrier), ∃ b', j.toHom b' = (θ.hom f).fst (j.toHom b))

def restrictOp (f : C₀(Y, ℂ)) (b : B.alg.carrier) : B.alg.carrier := (h f b).choose

theorem restrictOp_spec (f : C₀(Y, ℂ)) (b : B.alg.carrier) :
    j.toHom (restrictOp θ j h f b) = (θ.hom f).fst (j.toHom b) := (h f b).choose_spec

def restrictData : CentralData B Y where
  op := restrictOp θ j h
  mul_left f a b := hj (by
    rw [restrictOp_spec, map_mul j.toHom, map_mul j.toHom, restrictOp_spec]
    exact multiplier_assoc' _ _ _)
  mul_right f a b := hj (by
    rw [restrictOp_spec, map_mul j.toHom, map_mul j.toHom, restrictOp_spec]
    exact multiplier_assoc _ (θ.central f) _ _)
  add_right f a b := hj (by
    rw [restrictOp_spec, map_add, map_add, map_add, restrictOp_spec, restrictOp_spec])
  smul_right f r a := hj (by
    rw [restrictOp_spec, map_smul, map_smul, map_smul, restrictOp_spec])
  bound f b := by
    have hn (x : B.alg.carrier) : ‖j.toHom x‖ = ‖x‖ := NonUnitalStarAlgHom.norm_map j.toHom hj x
    rw [← hn, ← hn b, restrictOp_spec]
    exact central_norm_le θ f _
  add_left f k b := hj (by
    rw [restrictOp_spec, map_add j.toHom, restrictOp_spec, restrictOp_spec, map_add]
    rfl)
  smul_left r f b := hj (by
    rw [restrictOp_spec, map_smul j.toHom, restrictOp_spec, map_smul]
    rfl)
  mul_fun f k b := hj (by
    rw [restrictOp_spec, restrictOp_spec, restrictOp_spec, map_mul]
    rfl)
  star_op f b := hj (by
    rw [map_star, restrictOp_spec, restrictOp_spec, map_star j.toHom, map_star θ.hom]
    change star ((θ.hom f).fst (j.toHom b)) = (star (θ.hom f)).fst (star (j.toHom b))
    rw [multiplier_star_fst _ (θ.central f), star_star])
  equivariant g f f' hf b := hj (by
    rw [restrictOp_spec, j.equivariant, j.equivariant, restrictOp_spec]
    exact θ.equivariant g f f' hf _)
  tendsto b := by
    have hi : Isometry j.toHom := AddMonoidHomClass.isometry_of_norm j.toHom
      (NonUnitalStarAlgHom.norm_map j.toHom hj)
    refine hi.isEmbedding.tendsto_nhds_iff.mpr ?_
    exact (central_tendsto θ (j.toHom b)).congr fun f => (restrictOp_spec θ j h f b).symm

def restrictAction : CentralAction B Y := (restrictData θ j hj h).toAction

include hj in
theorem restrictAction_intertwines (f : C₀(Y, ℂ)) (b : B.alg.carrier) :
    j.toHom (((restrictAction θ j hj h).hom f).fst b) = (θ.hom f).fst (j.toHom b) :=
  restrictOp_spec θ j h f b

end Restrict

section Compact

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : Obj.{u} ℂ G}
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] (θ : CentralAction D Y)
  (E : EquivariantHilbertModule.{u} D.alg.action) [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V]

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem act_moduleCentral (g : G) (f f' : C₀(Y, ℂ)) (hf : ∀ y, f' y = f (g⁻¹ • y))
    (x : E.hilbert.V) :
    E.act g ((moduleCentral θ E.hilbert f).val x) =
      (moduleCentral θ E.hilbert f').val (E.act g x) := by
  refine (dense_right_range E.hilbert).induction_on
    (p := fun x => E.act g ((moduleCentral θ E.hilbert f).val x) =
      (moduleCentral θ E.hilbert f').val (E.act g x)) x ?_ fun p => ?_
  · exact isClosed_eq ((E.act g).continuous.comp (moduleCentral θ E.hilbert f).val.continuous)
      ((moduleCentral θ E.hilbert f').val.continuous.comp (E.act g).continuous)
  · rw [moduleCentral_right, E.act_right, E.act_right, moduleCentral_right,
      θ.equivariant g f f' hf]

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem moduleCentral_norm_le (f : C₀(Y, ℂ)) : ‖(moduleCentral θ E.hilbert f).val‖ ≤ ‖f‖ :=
  NonUnitalStarAlgHom.norm_apply_le (moduleCentral θ E.hilbert) f

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem moduleCentral_tendsto (x : E.hilbert.V) :
    Tendsto (fun f => (moduleCentral θ E.hilbert f).val x) (unitFilter Y) (𝓝 x) := by
  refine tendsto_of_dense (unitFilter Y) (fun f => (moduleCentral θ E.hilbert f).val)
    ((unitFilter_norm Y).mono fun f hf => (moduleCentral_norm_le θ E f).trans hf)
    (range fun p : D.alg.carrier × E.hilbert.V => E.hilbert.right p.1 p.2) ?_ x
    (closure_mono Submodule.subset_span (dense_right_range E.hilbert x))
  rintro _ ⟨⟨d, x⟩, rfl⟩
  have hc : Continuous fun e : D.alg.carrier => E.hilbert.right e x :=
    (ContinuousLinearMap.apply ℂ E.hilbert.V x).continuous.comp E.hilbert.right.continuous
  exact ((hc.tendsto d).comp (central_tendsto θ d)).congr fun f =>
    (moduleCentral_right θ E.hilbert f d x).symm

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem moduleCentral_comp_tendsto (T : E.hilbert.V →L[ℂ] E.hilbert.V)
    (hT : T ∈ E.hilbert.compactOperators) :
    Tendsto (fun f => (moduleCentral θ E.hilbert f).val.comp T) (unitFilter Y) (𝓝 T) := by
  have hb : ∀ᶠ f in unitFilter Y, ‖ContinuousLinearMap.compL ℂ E.hilbert.V E.hilbert.V
      E.hilbert.V (moduleCentral θ E.hilbert f).val‖ ≤ 1 :=
    (unitFilter_norm Y).mono fun f hf => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun T => ((moduleCentral θ E.hilbert f).val.opNorm_comp_le T).trans
        (mul_le_mul_of_nonneg_right ((moduleCentral_norm_le θ E f).trans hf) (norm_nonneg _))
  refine tendsto_of_dense (unitFilter Y) (fun f => ContinuousLinearMap.compL ℂ E.hilbert.V
    E.hilbert.V E.hilbert.V (moduleCentral θ E.hilbert f).val) hb
    (range fun p : E.hilbert.V × E.hilbert.V => E.hilbert.rankOne p.1 p.2) ?_ T hT
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hr (f : C₀(Y, ℂ)) : (moduleCentral θ E.hilbert f).val.comp (E.hilbert.rankOne x y) =
      E.hilbert.rankOne ((moduleCentral θ E.hilbert f).val x) y := by
    refine ContinuousLinearMap.ext fun z => ?_
    have hl := (E.hilbert.isAdjoint_star (moduleCentral θ E.hilbert f)).rightLinear
    exact hl x (E.hilbert.inner y z)
  have hc : Continuous fun x => E.hilbert.rankOne x y :=
    (E.hilbert.right.flip.continuous).clm_comp_const (E.hilbert.innerCLM y)
  exact ((hc.tendsto x).comp (moduleCentral_tendsto θ E x)).congr fun f => (hr f).symm

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_mul_left (f : C₀(Y, ℂ)) (T U : E.hilbert.adjointable) :
    moduleCentral θ E.hilbert f * (T * U) = moduleCentral θ E.hilbert f * T * U := (mul_assoc _ _ _).symm

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_mul_right (f : C₀(Y, ℂ)) (T U : E.hilbert.adjointable) :
    moduleCentral θ E.hilbert f * (T * U) = T * (moduleCentral θ E.hilbert f * U) := by
  rw [← mul_assoc, moduleCentral_commute, mul_assoc]

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_add_right (f : C₀(Y, ℂ)) (T U : E.hilbert.adjointable) :
    moduleCentral θ E.hilbert f * (T + U) = moduleCentral θ E.hilbert f * T + moduleCentral θ E.hilbert f * U := mul_add _ _ _

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_smul_right (f : C₀(Y, ℂ)) (r : ℂ) (T : E.hilbert.adjointable) :
    moduleCentral θ E.hilbert f * (r • T) = r • (moduleCentral θ E.hilbert f * T) := mul_smul_comm r _ _

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_add_left (f h : C₀(Y, ℂ)) (T : E.hilbert.adjointable) :
    moduleCentral θ E.hilbert (f + h) * T = moduleCentral θ E.hilbert f * T + moduleCentral θ E.hilbert h * T := by
  rw [map_add (moduleCentral θ E.hilbert) f h, add_mul]

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_smul_left (r : ℂ) (f : C₀(Y, ℂ)) (T : E.hilbert.adjointable) :
    moduleCentral θ E.hilbert (r • f) * T = r • (moduleCentral θ E.hilbert f * T) := by
  rw [map_smul (moduleCentral θ E.hilbert) r f, smul_mul_assoc]

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_mul_fun (f h : C₀(Y, ℂ)) (T : E.hilbert.adjointable) :
    moduleCentral θ E.hilbert (f * h) * T = moduleCentral θ E.hilbert f * (moduleCentral θ E.hilbert h * T) := by
  rw [map_mul (moduleCentral θ E.hilbert) f h, mul_assoc]

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_star_mul (f : C₀(Y, ℂ)) (T : E.hilbert.adjointable) :
    star (moduleCentral θ E.hilbert f * T) = moduleCentral θ E.hilbert (star f) * star T := by
  rw [star_mul, map_star, ← map_star, moduleCentral_commute]

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_mul_norm (f : C₀(Y, ℂ)) (T : E.hilbert.adjointable) :
    ‖moduleCentral θ E.hilbert f * T‖ ≤ ‖f‖ * ‖T‖ := 
  (norm_mul_le (moduleCentral θ E.hilbert f) T).trans (mul_le_mul_of_nonneg_right
    (moduleCentral_norm_le θ E f) (norm_nonneg _))

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_translate (g : G) (f f' : C₀(Y, ℂ)) (hf : ∀ y, f' y = f (g⁻¹ • y))
    (T : E.hilbert.adjointable) :
    moduleCentral θ E.hilbert f' * E.translate g T = E.translate g (moduleCentral θ E.hilbert f * T) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change (moduleCentral θ E.hilbert f').val (E.translateMap g T.val x) =
    E.translateMap g ((moduleCentral θ E.hilbert f).val.comp T.val) x
  rw [E.translateMap_apply, E.translateMap_apply, ContinuousLinearMap.comp_apply,
    act_moduleCentral θ E g f f' hf]

omit [IsTopologicalGroup G] [E.StronglyContinuous]
  [TopologicalSpace.SeparableSpace E.hilbert.V] in
theorem central_mul_tendsto (T : E.hilbert.adjointable) (hT : T.val ∈ E.hilbert.compactOperators) :
    Tendsto (fun f => moduleCentral θ E.hilbert f * T) (unitFilter Y) (𝓝 T) :=
  tendsto_subtype_rng.mpr (moduleCentral_comp_tendsto θ E T.val hT)

def compactData : CentralData (compactObj E) Y where
  op f T := ⟨moduleCentral θ E.hilbert f * T.val,
    E.hilbert.adjointable_mul_mem_compact _ T.property⟩
  mul_left f a b := Subtype.ext (central_mul_left θ E f a.val b.val)
  mul_right f a b := Subtype.ext (central_mul_right θ E f a.val b.val)
  add_right f a b := Subtype.ext (central_add_right θ E f a.val b.val)
  smul_right f r a := Subtype.ext (central_smul_right θ E f r a.val)
  bound f a := central_mul_norm θ E f a.val
  add_left f h a := Subtype.ext (central_add_left θ E f h a.val)
  smul_left r f a := Subtype.ext (central_smul_left θ E r f a.val)
  mul_fun f h a := Subtype.ext (central_mul_fun θ E f h a.val)
  star_op f a := Subtype.ext (central_star_mul θ E f a.val)
  equivariant g f f' hf a := Subtype.ext (central_translate θ E g f f' hf a.val)
  tendsto a := tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr
    (moduleCentral_comp_tendsto θ E a.val.val a.property))

def compactCentral : CentralAction (compactObj E) Y := (compactData θ E).toAction

end Compact

end Bost.Criterion.GammaLift
