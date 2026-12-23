module

public import Bost.KK.Excision.Dilation
public import Definitions.LocallyCompact.KasparovCycle

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap Bost.Analytic
open scoped CStarAlgebra ComplexOrder

namespace Bost.KK.Excision.Core

universe u v

variable {J A Q : Type u} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra Q] (E : Core J A Q) [PartialOrder J] [StarOrderedRing J]

structure Actions (G : Type v) [Group G] [TopologicalSpace G] where
  β : IsometricAction ℂ G J
  α : IsometricAction ℂ G A
  γ : IsometricAction ℂ G Q
  [βcontinuous : β.StronglyContinuous]
  [γcontinuous : γ.StronglyContinuous]
  [βstar : β.PreservesStar]
  [γstar : γ.PreservesStar]
  i_action : ∀ g j, E.i (β g j) = α g (E.i j)
  lift_action : ∀ g q, E.lift (γ g q) = α g (E.lift q)

attribute [instance] Actions.βcontinuous Actions.γcontinuous Actions.βstar Actions.γstar

variable {G : Type v} [Group G] [TopologicalSpace G] (S : E.Actions G)

def unit (g : G) : Unitization ℂ Q →⋆ₐ[ℂ] Unitization ℂ Q :=
  Bost.Asymptotic.unitizationTranslate S.γ g

def linJ (g : G) : J →ₗ[ℂ] J where
  toFun := S.β g
  map_add' := map_add (S.β g)
  map_smul' := S.β.smul_toMonoidHom g

omit [PartialOrder J] [StarOrderedRing J] in
theorem unit_inr (g : G) (q : Q) : E.unit S g q = (S.γ g q : Unitization ℂ Q) := by
  rw [unit, ← Bost.Asymptotic.unitizationAction_apply, Bost.Asymptotic.unitizationAction_inr]

omit [PartialOrder J] [StarOrderedRing J] in
theorem unit_mul (g h : G) (z : Unitization ℂ Q) : E.unit S (g * h) z = E.unit S g (E.unit S h z) :=
  Bost.Asymptotic.unitizationTranslate_mul S.γ g h z

omit [PartialOrder J] [StarOrderedRing J] in
theorem unit_one (z : Unitization ℂ Q) : E.unit S 1 z = z :=
  Bost.Asymptotic.unitizationTranslate_one S.γ z

omit [PartialOrder J] [StarOrderedRing J] in
theorem β_mul (g h : G) (j : J) : S.β (g * h) j = S.β g (S.β h j) :=
  DFunLike.congr_fun (map_mul S.β.toMonoidHom g h) j

omit [PartialOrder J] [StarOrderedRing J] in
theorem β_one (j : J) : S.β 1 j = j := DFunLike.congr_fun (map_one S.β.toMonoidHom) j

omit [PartialOrder J] [StarOrderedRing J] in
theorem β_star (g : G) (j : J) : S.β g (star j) = star (S.β g j) :=
  IsometricAction.PreservesStar.map_star (α := S.β) g j

omit [PartialOrder J] [StarOrderedRing J] in
theorem act_equivariant (g : G) (a : A) (j : J) :
    E.act (S.α g a) (S.β g j) = S.β g (E.act a j) :=
  E.injective (by
    rw [i_act, S.i_action, S.i_action, i_act]
    exact (map_mul (S.α g) _ _).symm)

omit [PartialOrder J] [StarOrderedRing J] in
theorem mult_equivariant (g : G) (z : Unitization ℂ Q) (j : J) :
    E.mult (E.unit S g z) (S.β g j) = S.β g (E.mult z j) := by
  have hf : (E.unit S g z).fst = z.fst ∧ (E.unit S g z).snd = S.γ g z.snd := by
    rw [unit, Bost.Asymptotic.unitizationTranslate_apply]
    simp only [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
      Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add, and_self]
  rw [mult_apply, mult_apply, hf.1, hf.2, S.lift_action, act_equivariant, map_add]
  exact congrArg (· + S.β g (E.act (E.lift z.snd) j)) ((E.linJ S g).map_smul z.fst j).symm

def actPre (g : G) : J × (Unitization ℂ Q →₀ J) →ₗ[ℂ] J × (Unitization ℂ Q →₀ J) :=
  LinearMap.prodMap (E.linJ S g)
    ((Finsupp.lmapDomain J ℂ (E.unit S g)).comp (Finsupp.mapRange.linearMap (E.linJ S g)))

omit [PartialOrder J] [StarOrderedRing J] in
theorem actPre_apply (g : G) (x : J × (Unitization ℂ Q →₀ J)) :
    E.actPre S g x =
      (S.β g x.1, (x.2.mapRange (E.linJ S g) (map_zero _)).mapDomain (E.unit S g)) := rfl

omit [PartialOrder J] [StarOrderedRing J] in
theorem actPre_single (g : G) (j : J) (z : Unitization ℂ Q) (k : J) :
    E.actPre S g (j, Finsupp.single z k) =
      (S.β g j, Finsupp.single (E.unit S g z) (S.β g k)) := by
  rw [actPre_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single]
  rfl

omit [PartialOrder J] [StarOrderedRing J] in
theorem pairS_add_left (f f' g : Unitization ℂ Q →₀ J) :
    E.pairS (f + f') g = E.pairS f g + E.pairS f' g := by
  rw [← E.star_pairS g, map_add, star_add, star_pairS, star_pairS]

omit [PartialOrder J] [StarOrderedRing J] in
theorem pairS_actPre (g : G) (f f' : Unitization ℂ Q →₀ J) :
    E.pairS (E.actPre S g (0, f)).2 (E.actPre S g (0, f')).2 = S.β g (E.pairS f f') := by
  have hadd (a b : Unitization ℂ Q →₀ J) :
      (E.actPre S g (0, a + b)).2 = (E.actPre S g (0, a)).2 + (E.actPre S g (0, b)).2 := by
    have h : ((0 : J), a + b) = (0, a) + (0, b) := by rw [Prod.mk_add_mk, add_zero]
    rw [h, map_add, Prod.snd_add]
  have h0 : (E.actPre S g (0, 0)).2 = 0 := by
    rw [show ((0 : J), (0 : Unitization ℂ Q →₀ J)) = 0 from rfl, map_zero, Prod.snd_zero]
  have hz (a : Unitization ℂ Q →₀ J) : E.pairS 0 a = 0 := by
    rw [← E.star_pairS a, map_zero, star_zero]
  induction f using Finsupp.induction_linear with
  | zero => rw [h0, hz, hz]; exact (map_zero (S.β g)).symm
  | add a b ha hb => rw [hadd, pairS_add_left, pairS_add_left, ha, hb, map_add]
  | single z k =>
    induction f' using Finsupp.induction_linear with
    | zero => rw [h0, map_zero, map_zero]; exact (map_zero (S.β g)).symm
    | add a b ha hb => rw [hadd, map_add, map_add, ha, hb, map_add]
    | single w n =>
      rw [actPre_single, actPre_single, pairS_single, pairS_single, ← β_star,
        ← map_star (E.unit S g), ← map_mul, mult_equivariant]
      exact (map_mul (S.β g) _ _).symm

omit [PartialOrder J] [StarOrderedRing J] in
theorem pair_actPre (g : G) (x y : J × (Unitization ℂ Q →₀ J)) :
    E.pair (E.actPre S g x) (E.actPre S g y) = S.β g (E.pair x y) := by
  rw [pair_apply, pair_apply, map_add]
  refine congrArg₂ (· + ·) ?_ (E.pairS_actPre S g x.2 y.2)
  change star (S.β g x.1) * S.β g y.1 = S.β g (star x.1 * y.1)
  rw [← β_star]
  exact (map_mul (S.β g) _ _).symm

omit [PartialOrder J] [StarOrderedRing J] in
theorem norm_pair_actPre (g : G) (x : J × (Unitization ℂ Q →₀ J)) :
    ‖E.pair (E.actPre S g x) (E.actPre S g x)‖ ≤ 1 ^ 2 * ‖E.pair x x‖ := by
  rw [pair_actPre, IsometricAction.norm_apply, one_pow, one_mul]

omit [PartialOrder J] [StarOrderedRing J] in
theorem actPre_mul (g h : G) (x : J × (Unitization ℂ Q →₀ J)) :
    E.actPre S (g * h) x = E.actPre S g (E.actPre S h x) := by
  obtain ⟨j, f⟩ := x
  have hadd (k : G) (a b : Unitization ℂ Q →₀ J) :
      E.actPre S k (0, a + b) = E.actPre S k (0, a) + E.actPre S k (0, b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have hf : E.actPre S (g * h) (0, f) = E.actPre S g (E.actPre S h (0, f)) := by
    induction f using Finsupp.induction_linear with
    | zero =>
      rw [show ((0 : J), (0 : Unitization ℂ Q →₀ J)) = 0 from rfl, map_zero, map_zero, map_zero]
    | add a b ha hb => rw [hadd, hadd, map_add, ha, hb]
    | single z k => rw [actPre_single, actPre_single, actPre_single, unit_mul, β_mul, β_mul]
  have hs : (j, f) = (j, 0) + ((0 : J), f) := by rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [hs, map_add, map_add, map_add, hf]
  refine congrArg (· + _) ?_
  rw [show (0 : Unitization ℂ Q →₀ J) = Finsupp.single 0 0 by rw [Finsupp.single_zero],
    actPre_single, actPre_single, actPre_single, unit_mul, β_mul, β_mul]

omit [PartialOrder J] [StarOrderedRing J] in
theorem actPre_one (x : J × (Unitization ℂ Q →₀ J)) : E.actPre S 1 x = x := by
  have h : E.unit S 1 = StarAlgHom.id ℂ (Unitization ℂ Q) :=
    StarAlgHom.ext (E.unit_one S)
  have hl : E.linJ S 1 = LinearMap.id := LinearMap.ext (E.β_one S)
  rw [actPre, h, hl]
  refine Prod.ext rfl ?_
  change (x.2.mapRange (LinearMap.id : J →ₗ[ℂ] J) (map_zero _)).mapDomain id = x.2
  rw [Finsupp.mapDomain_id]
  exact Finsupp.ext fun _ => rfl

def actCLM (g : G) : E.module.V →L[ℂ] E.module.V :=
  E.preData.extend E.preData (E.actPre S g) 1 zero_le_one (E.norm_pair_actPre S g)

theorem actCLM_state (g : G) (x : J × (Unitization ℂ Q →₀ J)) :
    E.actCLM S g (E.state x) = E.state (E.actPre S g x) :=
  E.preData.extend_embed E.preData _ _ _ _ x

theorem actCLM_one : E.actCLM S 1 = ContinuousLinearMap.id ℂ E.module.V :=
  E.state_ext fun x => by rw [actCLM_state, actPre_one, id_apply]

theorem actCLM_mul (g h : G) (v : E.module.V) :
    E.actCLM S (g * h) v = E.actCLM S g (E.actCLM S h v) := by
  have he : E.actCLM S (g * h) = (E.actCLM S g).comp (E.actCLM S h) :=
    E.state_ext fun x => by
      rw [ContinuousLinearMap.comp_apply, actCLM_state, actCLM_state, actCLM_state, actPre_mul]
  exact DFunLike.congr_fun he v

theorem norm_actCLM_le (g : G) : ‖E.actCLM S g‖ ≤ 1 :=
  E.preData.norm_extend_le E.preData _ _ _ _

theorem actCLM_cancel (g : G) (v : E.module.V) : E.actCLM S g (E.actCLM S g⁻¹ v) = v := by
  rw [← actCLM_mul, mul_inv_cancel, actCLM_one, id_apply]

theorem actCLM_cancel' (g : G) (v : E.module.V) : E.actCLM S g⁻¹ (E.actCLM S g v) = v := by
  rw [← actCLM_mul, inv_mul_cancel, actCLM_one, id_apply]

def actIso (g : G) : E.module.V ≃ₗᵢ[ℂ] E.module.V where
  toLinearMap := (E.actCLM S g).toLinearMap
  invFun := E.actCLM S g⁻¹
  left_inv := E.actCLM_cancel' S g
  right_inv := E.actCLM_cancel S g
  norm_map' v := by
    have h (k : G) (w : E.module.V) : ‖E.actCLM S k w‖ ≤ ‖w‖ :=
      (E.actCLM S k).le_of_opNorm_le (E.norm_actCLM_le S k) w |>.trans_eq (one_mul _)
    refine le_antisymm (h g v) ?_
    have h' := h g⁻¹ (E.actCLM S g v)
    rwa [actCLM_cancel'] at h'

abbrev equivariant : EquivariantHilbertModule S.β where
  hilbert := E.module
  act := E.actIso S
  act_one v := by
    change E.actCLM S 1 v = v
    rw [actCLM_one, id_apply]
  act_mul := E.actCLM_mul S
  act_right g v b := by
    change E.actCLM S g (E.module.right b v) = E.module.right (S.β g b) (E.actCLM S g v)
    have h : (E.actCLM S g).comp (E.module.right b) =
        (E.module.right (S.β g b)).comp (E.actCLM S g) := E.state_ext fun x => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, state_right,
        actCLM_state, actCLM_state, state_right]
      refine congrArg E.state (Prod.ext (map_mul (S.β g) _ _) ?_)
      obtain ⟨j, f⟩ := x
      change (E.actPre S g (0, f.mapRange ((LinearMap.mul ℂ J).flip b) (map_zero _))).2 =
        (E.actPre S g (0, f)).2.mapRange ((LinearMap.mul ℂ J).flip (S.β g b)) (map_zero _)
      rw [actPre_apply, actPre_apply,
        ← Finsupp.mapDomain_mapRange (E.unit S g) _ ((LinearMap.mul ℂ J).flip (S.β g b))
          (map_zero _) (map_add _)]
      refine congrArg (Finsupp.mapDomain (E.unit S g)) (Finsupp.ext fun z => ?_)
      exact map_mul (S.β g) (f z) b
    exact DFunLike.congr_fun h v
  act_inner g v w := by
    change E.module.inner (E.actCLM S g v) (E.actCLM S g w) = S.β g (E.module.inner v w)
    have hc : Continuous fun z : E.module.V × E.module.V => S.β g (E.module.inner z.1 z.2) :=
      (AddMonoidHomClass.continuous_of_bound (S.β g) 1 fun j => by
        rw [IsometricAction.norm_apply, one_mul]).comp E.preData.continuous_inner
    refine (E.preData.denseRange_embed.prodMap E.preData.denseRange_embed).induction_on
      (p := fun z => E.module.inner (E.actCLM S g z.1) (E.actCLM S g z.2) =
        S.β g (E.module.inner z.1 z.2)) (v, w)
      (isClosed_eq (E.preData.continuous_inner.comp
        (((E.actCLM S g).continuous.comp continuous_fst).prodMk
          ((E.actCLM S g).continuous.comp continuous_snd))) hc) fun x => ?_
    have h (y z : J × (Unitization ℂ Q →₀ J)) :
        E.module.inner (E.actCLM S g (E.state y)) (E.actCLM S g (E.state z)) =
          S.β g (E.module.inner (E.state y) (E.state z)) := by
      rw [actCLM_state, actCLM_state, state_inner, state_inner, pair_actPre]
    exact h x.1 x.2

theorem actCLM_incJ (g : G) (j : J) : E.actCLM S g (E.incJ j) = E.incJ (S.β g j) := by
  rw [incJ_apply, actCLM_state, incJ_apply,
    show (0 : Unitization ℂ Q →₀ J) = Finsupp.single 0 0 by rw [Finsupp.single_zero],
    actPre_single, show S.β g (0 : J) = 0 from map_zero (S.β g), Finsupp.single_zero,
    Finsupp.single_zero]

theorem actCLM_single (g : G) (z : Unitization ℂ Q) (k : J) :
    E.actCLM S g (E.single z k) = E.single (E.unit S g z) (S.β g k) := by
  rw [single_apply, actCLM_state, actPre_single, show S.β g (0 : J) = 0 from map_zero (S.β g),
    single_apply]

theorem actCLM_incH (g : G) (j : J) : E.actCLM S g (E.incH j) = E.incH (S.β g j) := by
  have h (k : J) : E.incH k = E.single 1 k := rfl
  rw [h, h, actCLM_single, show E.unit S g 1 = 1 from map_one (E.unit S g)]

theorem adjJ_actCLM (g : G) (v : E.module.V) : E.adjJ (E.actCLM S g v) = S.β g (E.adjJ v) := by
  refine E.state_closed (C := fun v => E.adjJ (E.actCLM S g v) = S.β g (E.adjJ v))
    (isClosed_eq (E.adjJ.continuous.comp (E.actCLM S g).continuous)
      ((AddMonoidHomClass.continuous_of_bound (S.β g) 1 fun j => by
        rw [IsometricAction.norm_apply, one_mul]).comp E.adjJ.continuous)) (fun x => ?_) v
  rw [actCLM_state, adjJ_state, adjJ_state, actPre_apply]

theorem adjH_actCLM (g : G) (v : E.module.V) : E.adjH (E.actCLM S g v) = S.β g (E.adjH v) := by
  have hc : Continuous fun j => S.β g j :=
    AddMonoidHomClass.continuous_of_bound (S.β g) 1 fun j => by
      rw [IsometricAction.norm_apply, one_mul]
  refine E.state_closed (C := fun v => E.adjH (E.actCLM S g v) = S.β g (E.adjH v))
    (isClosed_eq (E.adjH.continuous.comp (E.actCLM S g).continuous)
      (hc.comp E.adjH.continuous)) (fun x => ?_) v
  rw [actCLM_state, adjH_state, adjH_state]
  have h (f : Unitization ℂ Q →₀ J) : E.compH (E.actPre S g (0, f)).2 = S.β g (E.compH f) := by
    induction f using Finsupp.induction_linear with
    | zero =>
      rw [show ((0 : J), (0 : Unitization ℂ Q →₀ J)) = 0 from rfl, map_zero, Prod.snd_zero,
        map_zero]
      exact (map_zero (S.β g)).symm
    | add a b ha hb =>
      have he : ((0 : J), a + b) = (0, a) + (0, b) := by rw [Prod.mk_add_mk, add_zero]
      rw [he, map_add, Prod.snd_add, map_add, ha, hb, map_add, map_add]
    | single z k =>
      rw [actPre_single, compH, Finsupp.lsum_single, Finsupp.lsum_single]
      exact E.mult_equivariant S g z k
  exact h x.2

theorem rep_actCLM (g : G) (a : A) (q : Q) (v : E.module.V) :
    E.actCLM S g ((E.rep (a, q)).val v) = (E.rep (S.α g a, S.γ g q)).val (E.actCLM S g v) := by
  have h : (E.actCLM S g).comp (E.rep (a, q)).val =
      (E.rep (S.α g a, S.γ g q)).val.comp (E.actCLM S g) := E.state_ext fun x => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rep_state, actCLM_state,
      actCLM_state, rep_state]
    refine congrArg E.state (Prod.ext (E.act_equivariant S g a x.1).symm ?_)
    obtain ⟨j, f⟩ := x
    change (E.actPre S g (0, f.mapDomain fun w => (q : Unitization ℂ Q) * w)).2 =
      (E.actPre S g (0, f)).2.mapDomain fun w => (S.γ g q : Unitization ℂ Q) * w
    have hs (a b : Unitization ℂ Q →₀ J) :
        (E.actPre S g (0, a + b)).2 = (E.actPre S g (0, a)).2 + (E.actPre S g (0, b)).2 := by
      have he : ((0 : J), a + b) = (0, a) + (0, b) := by rw [Prod.mk_add_mk, add_zero]
      rw [he, map_add, Prod.snd_add]
    induction f using Finsupp.induction_linear with
    | zero =>
      rw [Finsupp.mapDomain_zero, show ((0 : J), (0 : Unitization ℂ Q →₀ J)) = 0 from rfl,
        map_zero, Prod.snd_zero, Finsupp.mapDomain_zero]
    | add a b ha hb => rw [Finsupp.mapDomain_add, hs, hs, Finsupp.mapDomain_add, ha, hb]
    | single z k =>
      rw [Finsupp.mapDomain_single, actPre_single, actPre_single, Finsupp.mapDomain_single,
        map_mul, unit_inr]
  exact DFunLike.congr_fun h v

theorem continuous_actCLM (v : E.module.V) : Continuous fun g => E.actCLM S g v := by
  have hclosed : IsClosed {v : E.module.V | Continuous fun g => E.actCLM S g v} := by
    refine isClosed_of_closure_subset fun v hv => ?_
    refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
    obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hv ε hε
    refine ⟨fun g => E.actCLM S g w, hw, fun g => hU ?_⟩
    have h : dist (E.actIso S g v) (E.actIso S g w) = dist v w := (E.actIso S g).dist_map v w
    change dist (E.actIso S g v) (E.actIso S g w) < ε
    rwa [h]
  have hu : Continuous fun z : G => fun x : Q => (E.unit S z x) := by
    refine continuous_pi fun x => ?_
    change Continuous fun g => E.unit S g (x : Unitization ℂ Q)
    simp only [unit_inr]
    exact (Unitization.isometry_inr (𝕜 := ℂ)).continuous.comp
      (IsometricAction.StronglyContinuous.continuous_orbit (α := S.γ) x)
  have hJ (j : J) : Continuous fun g => E.actCLM S g (E.incJ j) := by
    simp only [actCLM_incJ]
    exact E.incJ.continuous.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := S.β) j)
  have hS (z : Unitization ℂ Q) (k : J) : Continuous fun g => E.actCLM S g (E.single z k) := by
    simp only [actCLM_single]
    have hz : Continuous fun g => E.unit S g z :=
      IsometricAction.StronglyContinuous.continuous_orbit
        (α := Bost.Asymptotic.unitizationAction S.γ) z
    exact (E.single.continuous.comp hz).clm_apply
      (IsometricAction.StronglyContinuous.continuous_orbit (α := S.β) k)
  refine E.state_closed (C := fun v => Continuous fun g => E.actCLM S g v) hclosed (fun x => ?_) v
  rw [state_mem_span]
  simp only [map_add, Finsupp.sum, map_sum]
  exact (hJ x.1).add (continuous_finsetSum _ fun z _ => hS z (x.2 z))

instance equivariant_continuous : (E.equivariant S).StronglyContinuous :=
  ⟨E.continuous_actCLM S⟩

end Bost.KK.Excision.Core
