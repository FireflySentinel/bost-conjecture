module

public import Bost.KK.Suspension
public import Bost.KK.BottCube
public import Bost.KK.Descent.Factorization.SplitCycle

@[expose] public section

noncomputable section
open TopologicalSpace Filter Topology Set Metric ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.KK.CliffordTower

open Analytic Statement Factorization.Kernel Suspension

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

abbrev Self (Z : Obj.{u} ℝ G) : HilbertModule ℝ Z.alg.carrier :=
  selfHilbertModule (𝕜 := ℝ) (B := Z.alg.carrier)

structure Tower (X : Obj.{u} ℝ G) where
  Z : Obj.{u} ℝ G
  E : Type
  [topology : TopologicalSpace E]
  mult : (E →ᵇ ℝ) →ₐ[ℝ] (Self Z).adjointable
  mult_isAdjoint (φ : E →ᵇ ℝ) : (Self Z).IsAdjoint (mult φ).val (mult φ).val
  mult_norm (φ : E →ᵇ ℝ) : ‖(mult φ).val‖ ≤ ‖φ‖
  mult_strict {S : Type} (l : Filter S) (φ : S → E →ᵇ ℝ) (ψ : E →ᵇ ℝ) (C : ℝ) :
    (∀ s, ‖φ s‖ ≤ C) → (∀ K : Set E, IsCompact K → TendstoUniformlyOn (fun s x => φ s x) ψ l K) →
    ∀ z : Z.alg.carrier, Tendsto (fun s => (mult (φ s)).val z) l (𝓝 ((mult ψ).val z))
  mult_act (φ : E →ᵇ ℝ) (g : G) (z : Z.alg.carrier) :
    (mult φ).val (Z.alg.action g z) = Z.alg.action g ((mult φ).val z)
  rep : X.alg.carrier →ₙₐ[ℝ] (Self Z).adjointable
  rep_isAdjoint (a : X.alg.carrier) : (Self Z).IsAdjoint (rep a).val (rep (star a)).val
  rep_norm (a : X.alg.carrier) : ‖(rep a).val‖ ≤ ‖a‖
  mult_rep (φ : E →ᵇ ℝ) (a : X.alg.carrier) : mult φ * rep a = rep a * mult φ
  rep_act (g : G) (a : X.alg.carrier) (z : Z.alg.carrier) :
    Z.alg.action g ((rep a).val z) = (rep (X.alg.action g a)).val (Z.alg.action g z)
  compact (φ : E →ᵇ ℝ) : Tendsto φ (cocompact E) (𝓝 0) → ∀ a : X.alg.carrier,
    ∃ z : Z.alg.carrier, ∀ w : Z.alg.carrier, (mult φ).val ((rep a).val w) = z * w

attribute [instance] Tower.topology

def base (X : Obj.{u} ℝ G) : Tower X where
  Z := X
  E := PUnit.{1}
  mult :=
    { toFun := fun φ => algebraMap ℝ (Self X).adjointable (φ PUnit.unit)
      map_one' := map_one (algebraMap ℝ (Self X).adjointable)
      map_mul' := fun φ ψ => map_mul (algebraMap ℝ (Self X).adjointable) _ _
      map_zero' := map_zero (algebraMap ℝ (Self X).adjointable)
      map_add' := fun φ ψ => map_add (algebraMap ℝ (Self X).adjointable) _ _
      commutes' := fun _ => rfl }
  mult_isAdjoint φ x y := by
    change star (φ PUnit.unit • (show X.alg.carrier from x)) * (show X.alg.carrier from y) =
      star (show X.alg.carrier from x) * (φ PUnit.unit • (show X.alg.carrier from y))
    rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm]
  mult_norm φ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x => by
    change ‖φ PUnit.unit • x‖ ≤ ‖φ‖ * ‖x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm _) (norm_nonneg x)
  mult_strict l φ ψ _ _ h z :=
    ((h {PUnit.unit} isCompact_singleton).tendsto_at rfl).smul_const z
  mult_act φ g z := (X.alg.action.smul_toMonoidHom g (φ PUnit.unit) z).symm
  rep := (fullLeftHom X).toNonUnitalAlgHom
  rep_isAdjoint a := selfLeft_isAdjoint a
  rep_norm a := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun _ => norm_mul_le _ _
  mult_rep φ a := Algebra.commutes (φ PUnit.unit) (fullLeftHom X a)
  rep_act g a z := map_mul (X.alg.action g) a z
  compact φ _ a := ⟨φ PUnit.unit • a, fun w => (smul_mul_assoc (φ PUnit.unit) a w).symm⟩

def line : openCube 1 ≃ₜ ℝ :=
  (BottCube.homeo 1).trans
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ))

section Slice

variable {E : Type} [TopologicalSpace E]

def slice (φ : E × ℝ →ᵇ ℝ) (s : ℝ) : E →ᵇ ℝ :=
  φ.compContinuous ⟨fun x => (x, s), continuous_id.prodMk continuous_const⟩

@[simp] theorem slice_apply (φ : E × ℝ →ᵇ ℝ) (s : ℝ) (x : E) : slice φ s x = φ (x, s) := rfl

theorem norm_slice_le (φ : E × ℝ →ᵇ ℝ) (s : ℝ) : ‖slice φ s‖ ≤ ‖φ‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg φ)).2 fun _ => φ.norm_coe_le_norm _

theorem uniform_slice {S : Type*} {l : Filter S} (p : S → ℝ) (r : ℝ) (hp : Tendsto p l (𝓝 r))
    (φ : S → E × ℝ →ᵇ ℝ) (ψ : E × ℝ →ᵇ ℝ)
    (h : ∀ K : Set (E × ℝ), IsCompact K → TendstoUniformlyOn (fun s x => φ s x) ψ l K)
    (K : Set E) (hK : IsCompact K) :
    TendstoUniformlyOn (fun s x => φ s (x, p s)) (fun x => ψ (x, r)) l K := by
  have h₁ := h (K ×ˢ closedBall r 1) (hK.prod (isCompact_closedBall r 1))
  have hc : Continuous fun q : ℝ × E => ψ (q.2, q.1) :=
    ψ.continuous.comp (continuous_snd.prodMk continuous_fst)
  let F : C(ℝ, C(E, ℝ)) := (ContinuousMap.mk _ hc).curry
  have h₂ : TendstoUniformlyOn (fun t x => ψ (x, t)) (fun x => ψ (x, r)) (𝓝 r) K :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (F.continuous.tendsto r) K hK
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), hp.eventually (h₂ (ε / 2) (half_pos hε)),
    hp.eventually (closedBall_mem_nhds r one_pos)] with s hs ht hb
  intro x hx
  calc dist (ψ (x, r)) (φ s (x, p s))
      ≤ dist (ψ (x, r)) (ψ (x, p s)) + dist (ψ (x, p s)) (φ s (x, p s)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (ht x hx) (hs (x, p s) ⟨hx, hb⟩)
    _ = ε := add_halves ε

theorem uniform_slice_const {S : Type*} {l : Filter S} (p : S → ℝ) (r : ℝ) (hp : Tendsto p l (𝓝 r))
    (φ : E × ℝ →ᵇ ℝ) (K : Set E) (hK : IsCompact K) :
    TendstoUniformlyOn (fun s x => slice φ (p s) x) (slice φ r) l K :=
  uniform_slice p r hp (fun _ => φ) φ (fun _ _ => tendstoUniformlyOn_const_self) K hK
where
  tendstoUniformlyOn_const_self {l : Filter S} {K : Set (E × ℝ)} :
      TendstoUniformlyOn (fun _ x => φ x) φ l K := fun _ hu =>
    Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu

end Slice

namespace Tower

variable {X : Obj.{u} ℝ G} (T : Tower X)

theorem norm_mult_le (φ : T.E →ᵇ ℝ) (z : T.Z.alg.carrier) :
    ‖(T.mult φ).val z‖ ≤ ‖φ‖ * ‖z‖ :=
  (T.mult φ).val.le_of_opNorm_le (T.mult_norm φ) z

theorem continuous_mult {S : Type} [TopologicalSpace S] (p : S → ℝ) (hp : Continuous p)
    (φ : T.E × ℝ →ᵇ ℝ) (g : S → T.Z.alg.carrier) (hg : Continuous g) :
    Continuous fun t => (T.mult (slice φ (p t))).val (g t) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have h₁ : Tendsto (fun t => (T.mult (slice φ (p t))).val (g t - g t₀)) (𝓝 t₀) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => ‖φ‖ * ‖g t - g t₀‖) (fun t => ?_) ?_
    · exact (T.norm_mult_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_slice_le φ _) (norm_nonneg _))
    · have h := ((hg.tendsto t₀).sub_const (g t₀)).norm.const_mul ‖φ‖
      rwa [sub_self, norm_zero, mul_zero] at h
  have h₂ := T.mult_strict (𝓝 t₀) (fun t => slice φ (p t)) (slice φ (p t₀)) ‖φ‖
    (fun t => norm_slice_le φ _) (fun K hK => uniform_slice_const p _ (hp.tendsto t₀) φ K hK) (g t₀)
  have h := h₁.add h₂
  rw [zero_add] at h
  refine h.congr fun t => ?_
  rw [← map_add, sub_add_cancel]

local notation "A" => X.alg.carrier
local notation "B" => T.Z.alg.carrier

def stepFun (φ : T.E × ℝ →ᵇ ℝ) (g : C₀(openCube 1, B)) : C₀(openCube 1, B) :=
  ofBound (fun t => (T.mult (slice φ (line t))).val (g t))
    (T.continuous_mult line line.continuous φ g g.continuous) g ‖φ‖ fun _ =>
      (T.norm_mult_le _ _).trans (mul_le_mul_of_nonneg_right (norm_slice_le φ _) (norm_nonneg _))

@[simp] theorem stepFun_apply (φ : T.E × ℝ →ᵇ ℝ) (g : C₀(openCube 1, B)) (t : openCube 1) :
    T.stepFun φ g t = (T.mult (slice φ (line t))).val (g t) := rfl

theorem norm_stepFun_le (φ : T.E × ℝ →ᵇ ℝ) (g : C₀(openCube 1, B)) :
    ‖T.stepFun φ g‖ ≤ ‖φ‖ * ‖g‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg φ) (norm_nonneg g))).2 fun t =>
    (T.norm_mult_le _ _).trans (mul_le_mul (norm_slice_le φ _) (g.toBCF.norm_coe_le_norm t)
      (norm_nonneg _) (norm_nonneg _))

def stepCLM (φ : T.E × ℝ →ᵇ ℝ) : C₀(openCube 1, B) →L[ℝ] C₀(openCube 1, B) :=
  LinearMap.mkContinuous
    { toFun := T.stepFun φ
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext fun t =>
        map_add (T.mult (slice φ (line t))).val (f t) (g t)
      map_smul' := fun r f => ZeroAtInftyContinuousMap.ext fun t =>
        map_smul (T.mult (slice φ (line t))).val r (f t) }
    ‖φ‖ (T.norm_stepFun_le φ)

theorem stepCLM_isAdjoint (φ : T.E × ℝ →ᵇ ℝ) :
    (Self T.Z.susp).IsAdjoint (T.stepCLM φ) (T.stepCLM φ) := fun f g =>
  ZeroAtInftyContinuousMap.ext fun t =>
    T.mult_isAdjoint (slice φ (line t)) ((show C₀(openCube 1, B) from f) t)
      ((show C₀(openCube 1, B) from g) t)

def stepAdj (φ : T.E × ℝ →ᵇ ℝ) : (Self T.Z.susp).adjointable :=
  ⟨T.stepCLM φ, T.stepCLM φ, T.stepCLM_isAdjoint φ⟩

def stepMult : (T.E × ℝ →ᵇ ℝ) →ₐ[ℝ] (Self T.Z.susp).adjointable where
  toFun := T.stepAdj
  map_one' := Subtype.ext <| ContinuousLinearMap.ext fun f => ZeroAtInftyContinuousMap.ext fun t => by
    change (T.mult 1).val ((show C₀(openCube 1, B) from f) t) = (show C₀(openCube 1, B) from f) t
    rw [map_one]
    rfl
  map_mul' φ ψ := Subtype.ext <| ContinuousLinearMap.ext fun f =>
    ZeroAtInftyContinuousMap.ext fun t => by
      change (T.mult (slice φ (line t) * slice ψ (line t))).val ((show C₀(openCube 1, B) from f) t) =
        (T.mult (slice φ (line t))).val ((T.mult (slice ψ (line t))).val
          ((show C₀(openCube 1, B) from f) t))
      rw [map_mul]
      rfl
  map_zero' := Subtype.ext <| ContinuousLinearMap.ext fun f => ZeroAtInftyContinuousMap.ext fun t => by
    change (T.mult 0).val ((show C₀(openCube 1, B) from f) t) = 0
    rw [map_zero]
    rfl
  map_add' φ ψ := Subtype.ext <| ContinuousLinearMap.ext fun f =>
    ZeroAtInftyContinuousMap.ext fun t => by
      change (T.mult (slice φ (line t) + slice ψ (line t))).val ((show C₀(openCube 1, B) from f) t) =
        (T.mult (slice φ (line t))).val ((show C₀(openCube 1, B) from f) t) +
          (T.mult (slice ψ (line t))).val ((show C₀(openCube 1, B) from f) t)
      rw [map_add]
      rfl
  commutes' r := Subtype.ext <| ContinuousLinearMap.ext fun f =>
    ZeroAtInftyContinuousMap.ext fun t => by
      change (T.mult (algebraMap ℝ (T.E →ᵇ ℝ) r)).val ((show C₀(openCube 1, B) from f) t) =
        r • (show C₀(openCube 1, B) from f) t
      rw [AlgHom.commutes]
      rfl

def repFun (a : A) (g : C₀(openCube 1, B)) : C₀(openCube 1, B) :=
  ofBound (fun t => (T.rep a).val (g t)) ((T.rep a).val.continuous.comp g.continuous) g ‖a‖
    fun t => (T.rep a).val.le_of_opNorm_le (T.rep_norm a) (g t)

theorem norm_repFun_le (a : A) (g : C₀(openCube 1, B)) : ‖T.repFun a g‖ ≤ ‖a‖ * ‖g‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg a) (norm_nonneg g))).2 fun t =>
    ((T.rep a).val.le_of_opNorm_le (T.rep_norm a) (g t)).trans
      (mul_le_mul_of_nonneg_left (g.toBCF.norm_coe_le_norm t) (norm_nonneg a))

def repCLM (a : A) : C₀(openCube 1, B) →L[ℝ] C₀(openCube 1, B) :=
  LinearMap.mkContinuous
    { toFun := T.repFun a
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext fun t =>
        map_add (T.rep a).val (f t) (g t)
      map_smul' := fun r f => ZeroAtInftyContinuousMap.ext fun t =>
        map_smul (T.rep a).val r (f t) }
    ‖a‖ (T.norm_repFun_le a)

theorem repCLM_isAdjoint (a : A) :
    (Self T.Z.susp).IsAdjoint (T.repCLM a) (T.repCLM (star a)) := fun f g =>
  ZeroAtInftyContinuousMap.ext fun t =>
    T.rep_isAdjoint a ((show C₀(openCube 1, B) from f) t) ((show C₀(openCube 1, B) from g) t)

def stepRep : A →ₙₐ[ℝ] (Self T.Z.susp).adjointable where
  toFun a := ⟨T.repCLM a, T.repCLM (star a), T.repCLM_isAdjoint a⟩
  map_smul' r a := Subtype.ext <| ContinuousLinearMap.ext fun f =>
    ZeroAtInftyContinuousMap.ext fun t => by
      change (T.rep (r • a)).val ((show C₀(openCube 1, B) from f) t) =
        r • (T.rep a).val ((show C₀(openCube 1, B) from f) t)
      rw [map_smul]
      rfl
  map_zero' := Subtype.ext <| ContinuousLinearMap.ext fun f => ZeroAtInftyContinuousMap.ext fun t => by
    change (T.rep 0).val ((show C₀(openCube 1, B) from f) t) = 0
    rw [map_zero]
    rfl
  map_add' a b := Subtype.ext <| ContinuousLinearMap.ext fun f =>
    ZeroAtInftyContinuousMap.ext fun t => by
      change (T.rep (a + b)).val ((show C₀(openCube 1, B) from f) t) =
        (T.rep a).val ((show C₀(openCube 1, B) from f) t) +
          (T.rep b).val ((show C₀(openCube 1, B) from f) t)
      rw [map_add]
      rfl
  map_mul' a b := Subtype.ext <| ContinuousLinearMap.ext fun f =>
    ZeroAtInftyContinuousMap.ext fun t => by
      change (T.rep (a * b)).val ((show C₀(openCube 1, B) from f) t) =
        (T.rep a).val ((T.rep b).val ((show C₀(openCube 1, B) from f) t))
      rw [map_mul]
      rfl

theorem step_strict {S : Type} (l : Filter S) (φ : S → T.E × ℝ →ᵇ ℝ) (ψ : T.E × ℝ →ᵇ ℝ) (C : ℝ)
    (hC : ∀ s, ‖φ s‖ ≤ C)
    (h : ∀ K : Set (T.E × ℝ), IsCompact K → TendstoUniformlyOn (fun s x => φ s x) ψ l K)
    (g : C₀(openCube 1, B)) :
    Tendsto (fun s => T.stepFun (φ s) g) l (𝓝 (T.stepFun ψ g)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hC0 : 0 ≤ C := by
    obtain ⟨s⟩ : Nonempty S := l.nonempty_of_neBot
    exact (norm_nonneg _).trans (hC s)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D := C + ‖ψ‖ + 1
  have hD : 0 < D := by
    have := norm_nonneg ψ
    positivity
  have hev : ∀ᶠ t in cocompact (openCube 1), ‖g t‖ < ε / 2 / D := by
    have hg := (ZeroAtInftyContinuousMapClass.zero_at_infty g).norm
    rw [norm_zero] at hg
    exact hg.eventually (gt_mem_nhds (by positivity))
  obtain ⟨L, hL, hLg⟩ := hasBasis_cocompact.eventually_iff.mp hev
  have hloc : ∀ t₀ ∈ L, {q : S × openCube 1 |
      dist (T.stepFun (φ q.1) g q.2) (T.stepFun ψ g q.2) < ε / 2} ∈ l ×ˢ 𝓝 t₀ := by
    intro t₀ _
    have hp : Tendsto (fun q : S × openCube 1 => line q.2) (l ×ˢ 𝓝 t₀) (𝓝 (line t₀)) :=
      (line.continuous.tendsto t₀).comp tendsto_snd
    have key : ∀ (χ : S × openCube 1 → T.E × ℝ →ᵇ ℝ) (χ₀ : T.E × ℝ →ᵇ ℝ) (M : ℝ),
        (∀ q, ‖χ q‖ ≤ M) →
        (∀ K : Set T.E, IsCompact K →
          TendstoUniformlyOn (fun q x => χ q (x, line q.2)) (fun x => χ₀ (x, line t₀))
            (l ×ˢ 𝓝 t₀) K) →
        Tendsto (fun q => (T.mult (slice (χ q) (line q.2))).val (g q.2)) (l ×ˢ 𝓝 t₀)
          (𝓝 ((T.mult (slice χ₀ (line t₀))).val (g t₀))) := by
      intro χ χ₀ M hM hχ
      have h₁ : Tendsto (fun q => (T.mult (slice (χ q) (line q.2))).val (g q.2 - g t₀))
          (l ×ˢ 𝓝 t₀) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun q => M * ‖g q.2 - g t₀‖) (fun q => ?_) ?_
        · exact (T.norm_mult_le _ _).trans
            (mul_le_mul_of_nonneg_right ((norm_slice_le _ _).trans (hM q)) (norm_nonneg _))
        · have hg : Tendsto (fun q : S × openCube 1 => g q.2) (l ×ˢ 𝓝 t₀) (𝓝 (g t₀)) :=
            (g.continuous.tendsto t₀).comp tendsto_snd
          have h := (hg.sub_const (g t₀)).norm.const_mul M
          rwa [sub_self, norm_zero, mul_zero] at h
      have h₂ := T.mult_strict (l ×ˢ 𝓝 t₀) (fun q => slice (χ q) (line q.2))
        (slice χ₀ (line t₀)) M (fun q => (norm_slice_le _ _).trans (hM q)) hχ (g t₀)
      have h₃ := h₁.add h₂
      rw [zero_add] at h₃
      refine h₃.congr fun q => ?_
      rw [← map_add, sub_add_cancel]
    have ha := key (fun q => φ q.1) ψ C (fun q => hC q.1) fun K hK =>
      uniform_slice _ _ hp (fun q => φ q.1) ψ
        (fun J hJ u hu => (tendsto_fst (f := l) (g := 𝓝 t₀)).eventually (h J hJ u hu)) K hK
    have hb := key (fun _ => ψ) ψ ‖ψ‖ (fun _ => le_rfl) fun K hK => uniform_slice_const _ _ hp ψ K hK
    have hd := ha.dist hb
    rw [dist_self] at hd
    exact hd.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 (hL.mem_prod_nhdsSet_of_forall hloc)
  filter_upwards [hU] with s hs
  have hle : dist (T.stepFun (φ s) g) (T.stepFun ψ g) ≤ ε / 2 := by
    rw [dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun t => ?_
    change ‖T.stepFun (φ s) g t - T.stepFun ψ g t‖ ≤ ε / 2
    by_cases ht : t ∈ L
    · rw [← dist_eq_norm]
      exact (show (s, t) ∈ _ from hUV ⟨hs, subset_of_mem_nhdsSet hV ht⟩).le
    · have hg : ‖g t‖ ≤ ε / 2 / D := (hLg ht).le
      have h₁ : ‖T.stepFun (φ s) g t‖ ≤ C * ‖g t‖ :=
        (T.norm_mult_le _ _).trans
          (mul_le_mul_of_nonneg_right ((norm_slice_le _ _).trans (hC s)) (norm_nonneg _))
      have h₂ : ‖T.stepFun ψ g t‖ ≤ ‖ψ‖ * ‖g t‖ :=
        (T.norm_mult_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_slice_le _ _) (norm_nonneg _))
      calc ‖T.stepFun (φ s) g t - T.stepFun ψ g t‖
          ≤ C * ‖g t‖ + ‖ψ‖ * ‖g t‖ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
        _ ≤ D * ‖g t‖ := by
          have := norm_nonneg (g t)
          simp only [D]
          nlinarith
        _ ≤ D * (ε / 2 / D) := mul_le_mul_of_nonneg_left hg hD.le
        _ = ε / 2 := mul_div_cancel₀ _ hD.ne'
  exact hle.trans_lt (half_lt_self hε)

theorem norm_le_of_mul {c : B} {M : ℝ} (hM : 0 ≤ M) (h : ∀ w : B, ‖c * w‖ ≤ M * ‖w‖) : ‖c‖ ≤ M := by
  have h₁ := h (star c)
  rw [CStarRing.norm_self_mul_star, norm_star] at h₁
  rcases eq_or_lt_of_le (norm_nonneg c) with h₀ | h₀
  · exact h₀ ▸ hM
  · exact le_of_mul_le_mul_right h₁ h₀

theorem step_compact (φ : T.E × ℝ →ᵇ ℝ) (hφ : Tendsto φ (cocompact (T.E × ℝ)) (𝓝 0)) (a : A) :
    ∃ z : C₀(openCube 1, B), ∀ w : C₀(openCube 1, B), T.stepFun φ (T.repFun a w) = z * w := by
  have hsmall : ∀ ε > 0, ∃ L : Set (T.E × ℝ), IsCompact L ∧ ∀ p ∉ L, ‖φ p‖ < ε := by
    intro ε hε
    have h := hφ.norm
    rw [norm_zero] at h
    obtain ⟨L, hL, hLφ⟩ := hasBasis_cocompact.eventually_iff.mp (h.eventually (gt_mem_nhds hε))
    exact ⟨L, hL, fun p hp => hLφ hp⟩
  have hslice (s : ℝ) : Tendsto (slice φ s) (cocompact T.E) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨L, hL, hLφ⟩ := hsmall ε hε
    refine hasBasis_cocompact.eventually_iff.mpr ⟨Prod.fst '' L, hL.image continuous_fst, ?_⟩
    intro x hx
    rw [dist_zero_right]
    exact hLφ (x, s) fun h => hx ⟨(x, s), h, rfl⟩
  choose z hz using fun s => T.compact (slice φ s) (hslice s) a
  have hnorm (s : ℝ) : ‖z s‖ ≤ ‖slice φ s‖ * ‖a‖ := by
    refine T.norm_le_of_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
    rw [← hz s w, mul_assoc]
    exact (T.norm_mult_le _ _).trans (mul_le_mul_of_nonneg_left
      ((T.rep a).val.le_of_opNorm_le (T.rep_norm a) w) (norm_nonneg _))
  have hsub (s t : ℝ) : ‖z s - z t‖ ≤ ‖slice φ s - slice φ t‖ * ‖a‖ := by
    refine T.norm_le_of_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
    have he : (z s - z t) * w = (T.mult (slice φ s - slice φ t)).val ((T.rep a).val w) := by
      rw [sub_mul, ← hz s w, ← hz t w, map_sub]
      rfl
    rw [he, mul_assoc]
    exact (T.norm_mult_le _ _).trans (mul_le_mul_of_nonneg_left
      ((T.rep a).val.le_of_opNorm_le (T.rep_norm a) w) (norm_nonneg _))
  have hslicecont : Continuous (slice φ) := by
    refine continuous_iff_continuousAt.2 fun s₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨L, hL, hLφ⟩ := hsmall (ε / 3) (by positivity)
    have hu := uniform_slice_const id s₀ (tendsto_id (x := 𝓝 s₀)) φ (Prod.fst '' L)
      (hL.image continuous_fst)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu (ε / 3) (by positivity)] with s hs
    have hle : dist (slice φ s) (slice φ s₀) ≤ 2 * (ε / 3) := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
      by_cases hx : x ∈ Prod.fst '' L
      · rw [dist_comm]
        exact (hs x hx).le.trans (by linarith)
      · have h₁ := hLφ (x, s) fun h => hx ⟨(x, s), h, rfl⟩
        have h₂ := hLφ (x, s₀) fun h => hx ⟨(x, s₀), h, rfl⟩
        exact (dist_le_norm_add_norm _ _).trans (by
          change ‖φ (x, s)‖ + ‖φ (x, s₀)‖ ≤ _
          linarith)
    exact hle.trans_lt (by linarith)
  have hzcont : Continuous z := by
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => hsub s s₀) ?_
    have h := ((hslicecont.tendsto s₀).sub_const (slice φ s₀)).norm.mul_const ‖a‖
    rwa [sub_self, norm_zero, zero_mul] at h
  have hzzero : Tendsto z (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm hnorm ?_
    have h : Tendsto (slice φ) (cocompact ℝ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨L, hL, hLφ⟩ := hsmall (ε / 2) (half_pos hε)
      refine hasBasis_cocompact.eventually_iff.mpr ⟨Prod.snd '' L, hL.image continuous_snd, ?_⟩
      intro s hs
      rw [dist_zero_right]
      refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun x => ?_).trans_lt
        (half_lt_self hε)
      exact (hLφ (x, s) fun h => hs ⟨(x, s), h, rfl⟩).le
    have h' := h.norm.mul_const ‖a‖
    rwa [norm_zero, zero_mul] at h'
  refine ⟨⟨⟨fun t => z (line t), hzcont.comp line.continuous⟩,
    hzzero.comp line.toCocompactMap.cocompact_tendsto'⟩, fun w =>
    ZeroAtInftyContinuousMap.ext fun t => ?_⟩
  exact hz (line t) (w t)

def step : Tower X where
  Z := T.Z.susp
  E := T.E × ℝ
  mult := T.stepMult
  mult_isAdjoint := T.stepCLM_isAdjoint
  mult_norm φ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) (T.norm_stepFun_le φ)
  mult_strict l φ ψ C hC h g := T.step_strict l φ ψ C hC h g
  mult_act φ g f := ZeroAtInftyContinuousMap.ext fun t =>
    T.mult_act (slice φ (line t)) g ((show C₀(openCube 1, B) from f) t)
  rep := T.stepRep
  rep_isAdjoint := T.repCLM_isAdjoint
  rep_norm a := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (T.norm_repFun_le a)
  mult_rep φ a := Subtype.ext <| ContinuousLinearMap.ext fun f =>
    ZeroAtInftyContinuousMap.ext fun t =>
      DFunLike.congr_fun (congrArg Subtype.val (T.mult_rep (slice φ (line t)) a))
        ((show C₀(openCube 1, B) from f) t)
  rep_act g a f := ZeroAtInftyContinuousMap.ext fun t =>
    T.rep_act g a ((show C₀(openCube 1, B) from f) t)
  compact := T.step_compact

end Tower

end Bost.KK.CliffordTower
