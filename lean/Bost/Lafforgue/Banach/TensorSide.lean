module

public import Bost.Lafforgue.Banach.TensorNorm
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

noncomputable section

open scoped TensorProduct
open UniformSpace

namespace Bost.Lafforgue

theorem projNorm_map_le {X Y X' Y' : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] [SeminormedAddCommGroup X'] [NormedSpace ℂ X']
    [SeminormedAddCommGroup Y'] [NormedSpace ℂ Y'] (S : X →L[ℂ] X') (T : Y →L[ℂ] Y')
    (w : X ⊗[ℂ] Y) :
    projNorm (TensorProduct.map S.toLinearMap T.toLinearMap w) ≤ (‖S‖ * ‖T‖) * projNorm w :=
  projNorm_bound projSeminorm _ (by positivity) (fun x y => by
    simp only [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, projSeminorm_apply]
    calc projNorm (S x ⊗ₜ[ℂ] T y) ≤ ‖S x‖ * ‖T y‖ := projNorm_tmul_le _ _
      _ ≤ (‖S‖ * ‖x‖) * (‖T‖ * ‖y‖) :=
        mul_le_mul (S.le_opNorm x) (T.le_opNorm y) (norm_nonneg _) (by positivity)
      _ = ‖S‖ * ‖T‖ * (‖x‖ * ‖y‖) := by ring) w

theorem continuous_apply_of_dense {X V W : Type*} [TopologicalSpace X] [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] [SeminormedAddCommGroup W] [NormedSpace ℂ W] (f : X → V →L[ℂ] W) (w : X → ℝ)
    (hw : Continuous w) (hf : ∀ x, ‖f x‖ ≤ w x) {S : Set V} (hS : Dense S)
    (hc : ∀ v ∈ S, Continuous fun x => f x v) (v : V) : Continuous fun x => f x v := by
  refine continuous_iff_continuousAt.mpr fun x₀ => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hM : 0 < w x₀ + 1 := by linarith [(norm_nonneg _).trans (hf x₀)]
  obtain ⟨s, hs, hvs⟩ := hS.exists_dist_lt v (show 0 < ε / (3 * (w x₀ + 1)) by positivity)
  have h1 : ∀ᶠ x in nhds x₀, w x < w x₀ + 1 := hw.continuousAt (Iio_mem_nhds (lt_add_one _))
  have h2 := Metric.continuousAt_iff'.mp ((hc s hs).continuousAt (x := x₀)) (ε / 3) (by positivity)
  have hb (y : X) (hy : w y ≤ w x₀ + 1) : dist (f y v) (f y s) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖f y (v - s)‖ ≤ ‖f y‖ * ‖v - s‖ := (f y).le_opNorm _
      _ ≤ (w x₀ + 1) * ‖v - s‖ := mul_le_mul_of_nonneg_right ((hf y).trans hy) (norm_nonneg _)
      _ < (w x₀ + 1) * (ε / (3 * (w x₀ + 1))) := by
          rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_left hvs hM
      _ = ε / 3 := by field_simp
  filter_upwards [h1, h2] with x hx1 hx2
  calc dist (f x v) (f x₀ v) ≤ dist (f x v) (f x s) + dist (f x s) (f x₀ s) + dist (f x₀ s) (f x₀ v) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (f x₀ s)]
        exact add_lt_add (add_lt_add (hb x hx1.le) hx2) (hb x₀ (by linarith))
    _ = ε := by ring

section Comm

variable {𝒞 V V' : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  (ρ : 𝒞 →L[ℂ] V →L[ℂ] V) (ρ' : 𝒞 →L[ℂ] V' →L[ℂ] V')

def commSub : Submodule ℂ (V →L[ℂ] V') where
  carrier := {S | ∀ b v, S (ρ b v) = ρ' b (S v)}
  add_mem' := fun {S S'} (hS : ∀ b v, S (ρ b v) = ρ' b (S v))
      (hS' : ∀ b v, S' (ρ b v) = ρ' b (S' v)) b v => by
    simp only [add_apply, hS b v, hS' b v, map_add]
  zero_mem' b v := by simp
  smul_mem' := fun c S (hS : ∀ b v, S (ρ b v) = ρ' b (S v)) b v => by
    simp only [smul_apply, hS b v, map_smul]

theorem isClosed_commSub : IsClosed (commSub ρ ρ' : Set (V →L[ℂ] V')) := by
  have h : (commSub ρ ρ' : Set (V →L[ℂ] V')) = ⋂ b, ⋂ v, {S | S (ρ b v) = ρ' b (S v)} := by
    ext S
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun b => isClosed_iInter fun v =>
    isClosed_eq (ContinuousLinearMap.apply ℂ V' (ρ b v)).continuous
      ((ρ' b).continuous.comp (ContinuousLinearMap.apply ℂ V' v).continuous)

theorem mem_commSub {S : V →L[ℂ] V'} : S ∈ commSub ρ ρ' ↔ ∀ b v, S (ρ b v) = ρ' b (S v) := Iff.rfl

def commId : commSub ρ ρ := ⟨ContinuousLinearMap.id ℂ V, fun _ _ => rfl⟩

@[simp] theorem commId_coe : (commId ρ).1 = ContinuousLinearMap.id ℂ V := rfl

variable {V'' : Type*} [NormedAddCommGroup V''] [NormedSpace ℂ V''] (ρ'' : 𝒞 →L[ℂ] V'' →L[ℂ] V'')

def commComp (S' : commSub ρ' ρ'') (S : commSub ρ ρ') : commSub ρ ρ'' :=
  ⟨S'.1.comp S.1, fun b v => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, S.2 b v, S'.2 b (S.1 v)]⟩

@[simp] theorem commComp_coe (S' : commSub ρ' ρ'') (S : commSub ρ ρ') :
    (commComp ρ ρ' ρ'' S' S).1 = S'.1.comp S.1 := rfl

end Comm

structure CoeffData (𝒞 N 𝒟 : Type*) [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
    [NonUnitalNormedRing N] [NormedSpace ℂ N] [NonUnitalNormedRing 𝒟] [NormedSpace ℂ 𝒟] where
  J : Type
  [nonempty : Nonempty J]
  χ : J → 𝒞 →L[ℂ] ℂ
  e : 𝒞
  χ_e (t : J) : χ t e = 1
  e_mul (b : 𝒞) : e * b = b
  mul_e (b : 𝒞) : b * e = b
  χ_mul (t : J) (a b : 𝒞) : χ t (a * b) = χ t a * χ t b
  norm_χ (t : J) (a : 𝒞) : ‖χ t a‖ ≤ ‖a‖
  ι : 𝒞 →L[ℂ] N →L[ℂ] 𝒟
  χD : J → 𝒟 →L[ℂ] N
  χD_ι (t : J) (φ : 𝒞) (m : N) : χD t (ι φ m) = χ t φ • m
  norm_χD (t : J) (d : 𝒟) : ‖χD t d‖ ≤ ‖d‖
  norm_le (d : 𝒟) (C : ℝ) : 0 ≤ C → (∀ t, ‖χD t d‖ ≤ C) → ‖d‖ ≤ C
  ι_mul (φ : 𝒞) (m : N) (ψ : 𝒞) (n : N) : ι φ m * ι ψ n = ι (φ * ψ) (m * n)
  dense : Dense (Submodule.span ℂ (Set.range fun q : 𝒞 × N => ι q.1 q.2) : Set 𝒟)

attribute [instance] CoeffData.nonempty

def coeffMaps {𝒞 V N : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NonUnitalNormedRing N] [NormedSpace ℂ N]
    (ρ : 𝒞 →L[ℂ] V →L[ℂ] V) (μ : N →L[ℂ] N →L[ℂ] N) :
    𝒞 ⊗[ℂ] N →ₗ[ℂ] (V ⊗[ℂ] N →ₗ[ℂ] V ⊗[ℂ] N) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun φ m => TensorProduct.map (ρ φ).toLinearMap (μ m).toLinearMap)
    (fun φ φ' m => TensorProduct.ext' fun v n => by simp [TensorProduct.add_tmul])
    (fun c φ m => TensorProduct.ext' fun v n => by simp [TensorProduct.smul_tmul'])
    (fun φ m m' => TensorProduct.ext' fun v n => by simp [TensorProduct.tmul_add])
    (fun c φ m => TensorProduct.ext' fun v n => by simp [TensorProduct.tmul_smul]))

@[simp] theorem coeffMaps_tmul {𝒞 V N : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NonUnitalNormedRing N] [NormedSpace ℂ N]
    (ρ : 𝒞 →L[ℂ] V →L[ℂ] V) (μ : N →L[ℂ] N →L[ℂ] N) (φ : 𝒞) (m : N) (v : V) (n : N) :
    coeffMaps ρ μ (φ ⊗ₜ[ℂ] m) (v ⊗ₜ[ℂ] n) = ρ φ v ⊗ₜ[ℂ] μ m n := by
  simp [coeffMaps]

namespace CoeffData

variable {𝒞 N 𝒟 : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
  [NonUnitalNormedRing N] [NormedSpace ℂ N] [NonUnitalNormedRing 𝒟] [NormedSpace ℂ 𝒟]
  (D : CoeffData 𝒞 N 𝒟)

def ιt : 𝒞 ⊗[ℂ] N →ₗ[ℂ] 𝒟 := TensorProduct.lift ((ContinuousLinearMap.coeLM ℂ).comp D.ι.toLinearMap)

@[simp] theorem ιt_tmul (φ : 𝒞) (m : N) : D.ιt (φ ⊗ₜ[ℂ] m) = D.ι φ m := by
  simp [ιt]

@[elab_as_elim]
theorem induction {P : 𝒟 → Prop} (hP : IsClosed {d | P d}) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : ℂ) a, P a → P (c • a))
    (hgen : ∀ φ m, P (D.ι φ m)) (d : 𝒟) : P d := by
  have hspan : (Submodule.span ℂ (Set.range fun q : 𝒞 × N => D.ι q.1 q.2) : Set 𝒟) ⊆ {d | P d} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact hgen q.1 q.2
    | zero => exact h0
    | add a b _ _ ha hb => exact hadd a b ha hb
    | smul c a _ ha => exact hsmul c a ha
  exact hP.closure_subset_iff.mpr hspan (D.dense d)

theorem denseRange_ιt : DenseRange D.ιt :=
  D.dense.mono (by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact ⟨q.1 ⊗ₜ[ℂ] q.2, D.ιt_tmul _ _⟩
    | zero => exact ⟨0, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ _ _⟩
    | smul c a _ ha =>
      obtain ⟨x, rfl⟩ := ha
      exact ⟨c • x, map_smul _ _ _⟩)

section Side

variable {V V' V'' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup V''] [NormedSpace ℂ V'']
  (ρ : 𝒞 →L[ℂ] V →L[ℂ] V) (ρ' : 𝒞 →L[ℂ] V' →L[ℂ] V') (ρ'' : 𝒞 →L[ℂ] V'' →L[ℂ] V'')

def sideK (t : D.J) : Submodule ℂ (V ⊗[ℂ] N) :=
  Submodule.span ℂ {w | ∃ b v n, D.χ t b = 0 ∧ ρ b v ⊗ₜ[ℂ] n = w}

def sideNorm : Seminorm ℂ (V ⊗[ℂ] N) := familySeminorm (D.sideK ρ)

abbrev Side := SemiCompletion (D.sideNorm ρ)

def sideTm (v : V) (n : N) : D.Side ρ := semiEmb (D.sideNorm ρ) (v ⊗ₜ[ℂ] n)

instance completeSpace_side_clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] :
    CompleteSpace (D.Side ρ →L[ℂ] Z) :=
  ContinuousLinearMap.instCompleteSpace

theorem sideNorm_le (w : V ⊗[ℂ] N) : D.sideNorm ρ w ≤ projNorm w :=
  familyNorm_le_projNorm _ w

theorem norm_semiEmb_le (w : V ⊗[ℂ] N) : ‖semiEmb (D.sideNorm ρ) w‖ ≤ projNorm w := by
  rw [norm_semiEmb]
  exact D.sideNorm_le ρ w

theorem norm_sideTm_le (v : V) (n : N) : ‖D.sideTm ρ v n‖ ≤ ‖v‖ * ‖n‖ :=
  (D.norm_semiEmb_le ρ _).trans (projNorm_tmul_le v n)

@[simp] theorem sideTm_add_left (v v' : V) (n : N) :
    D.sideTm ρ (v + v') n = D.sideTm ρ v n + D.sideTm ρ v' n := by
  simp [sideTm, TensorProduct.add_tmul]

@[simp] theorem sideTm_add_right (v : V) (n n' : N) :
    D.sideTm ρ v (n + n') = D.sideTm ρ v n + D.sideTm ρ v n' := by
  simp [sideTm, TensorProduct.tmul_add]

@[simp] theorem sideTm_sub_left (v v' : V) (n : N) :
    D.sideTm ρ (v - v') n = D.sideTm ρ v n - D.sideTm ρ v' n := by
  simp [sideTm, TensorProduct.sub_tmul]

@[simp] theorem sideTm_sub_right (v : V) (n n' : N) :
    D.sideTm ρ v (n - n') = D.sideTm ρ v n - D.sideTm ρ v n' := by
  simp [sideTm, TensorProduct.tmul_sub]

@[simp] theorem sideTm_neg_left (v : V) (n : N) : D.sideTm ρ (-v) n = -D.sideTm ρ v n := by
  simp [sideTm, TensorProduct.neg_tmul]

@[simp] theorem sideTm_smul_left (c : ℂ) (v : V) (n : N) :
    D.sideTm ρ (c • v) n = c • D.sideTm ρ v n := by
  rw [sideTm, sideTm, ← map_smul, TensorProduct.smul_tmul']

@[simp] theorem sideTm_smul_right (c : ℂ) (v : V) (n : N) :
    D.sideTm ρ v (c • n) = c • D.sideTm ρ v n := by
  simp [sideTm, TensorProduct.tmul_smul]

@[simp] theorem sideTm_zero_left (n : N) : D.sideTm ρ 0 n = 0 := by
  simp [sideTm]

@[simp] theorem sideTm_zero_right (v : V) : D.sideTm ρ v 0 = 0 := by
  simp [sideTm]

def sideTmL : V →L[ℂ] N →L[ℂ] D.Side ρ :=
  LinearMap.mkContinuous₂ ((TensorProduct.mk ℂ V N).compr₂ (semiEmb (D.sideNorm ρ))) 1
    fun v n => by
      rw [one_mul]
      exact D.norm_sideTm_le ρ v n

@[simp] theorem sideTmL_apply (v : V) (n : N) : D.sideTmL ρ v n = D.sideTm ρ v n := rfl

theorem side_ext {Z : Type*} [TopologicalSpace Z] [AddCommGroup Z] [Module ℂ Z] [T2Space Z]
    (f g : D.Side ρ →L[ℂ] Z) (h : ∀ v n, f (D.sideTm ρ v n) = g (D.sideTm ρ v n)) : f = g :=
  semi_ext_tmul _ f g h

@[elab_as_elim]
theorem side_induction {P : D.Side ρ → Prop} (hP : IsClosed {x | P x})
    (hadd : ∀ a b, P a → P b → P (a + b)) (htm : ∀ v n, P (D.sideTm ρ v n)) (x : D.Side ρ) : P x := by
  refine semiEmb_induction _ hP (fun w => ?_) x
  induction w with
  | tmul v n => exact htm v n
  | add w w' hw hw' => rw [map_add]; exact hadd _ _ hw hw'

theorem dense_sideTm :
    Dense (Submodule.span ℂ (Set.range fun p : V × N => D.sideTm ρ p.1 p.2) : Set (D.Side ρ)) := by
  refine Submodule.dense_iff_topologicalClosure_eq_top.mpr (eq_top_iff.mpr fun x _ => ?_)
  refine D.side_induction ρ (P := fun x =>
    x ∈ (Submodule.span ℂ (Set.range fun p : V × N => D.sideTm ρ p.1 p.2)).topologicalClosure)
    (Submodule.isClosed_topologicalClosure _) (fun a b ha hb => add_mem ha hb) (fun v n => ?_) x
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(v, n), rfl⟩)

theorem sideK_map (S : commSub ρ ρ') (T : N →L[ℂ] N) (t : D.J) :
    ∀ k ∈ D.sideK ρ t, TensorProduct.map S.1.toLinearMap T.toLinearMap k ∈ D.sideK ρ' t := by
  intro k hk
  induction hk using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b, v, n, hb, rfl⟩ := hw
    exact Submodule.subset_span ⟨b, S.1 v, T n, hb, by
      rw [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, S.2 b v]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

def sideMap (S : commSub ρ ρ') (T : N →L[ℂ] N) : D.Side ρ →L[ℂ] D.Side ρ' :=
  semiMap (D.sideNorm ρ) (D.sideNorm ρ') (TensorProduct.map S.1.toLinearMap T.toLinearMap)
    (‖S.1‖ * ‖T‖)
    (fun w => familyNorm_map_le _ _ _ id (D.sideK_map ρ ρ' S T) (by positivity)
      (projNorm_map_le S.1 T) w)

@[simp] theorem sideMap_tm (S : commSub ρ ρ') (T : N →L[ℂ] N) (v : V) (n : N) :
    D.sideMap ρ ρ' S T (D.sideTm ρ v n) = D.sideTm ρ' (S.1 v) (T n) :=
  semiMap_emb _ _ _ _ _ _

theorem norm_sideMap_le (S : commSub ρ ρ') (T : N →L[ℂ] N) :
    ‖D.sideMap ρ ρ' S T‖ ≤ ‖S.1‖ * ‖T‖ :=
  norm_semiMap_le _ _ _ (by positivity) _

theorem sideMap_comp (S : commSub ρ ρ') (S' : commSub ρ' ρ'') (T T' : N →L[ℂ] N) :
    (D.sideMap ρ' ρ'' S' T').comp (D.sideMap ρ ρ' S T) =
      D.sideMap ρ ρ'' (commComp ρ ρ' ρ'' S' S) (T'.comp T) :=
  D.side_ext ρ _ _ fun v n => by simp

theorem sideMap_comp_apply (S : commSub ρ ρ') (S' : commSub ρ' ρ'') (T T' : N →L[ℂ] N)
    (x : D.Side ρ) :
    D.sideMap ρ' ρ'' S' T' (D.sideMap ρ ρ' S T x) =
      D.sideMap ρ ρ'' (commComp ρ ρ' ρ'' S' S) (T'.comp T) x := by
  rw [← D.sideMap_comp ρ ρ' ρ'' S S' T T']
  rfl

theorem sideMap_id : D.sideMap ρ ρ (commId ρ) (ContinuousLinearMap.id ℂ N) = ContinuousLinearMap.id ℂ _ :=
  D.side_ext ρ _ _ fun v n => by simp

theorem sideMap_add_left (S S' : commSub ρ ρ') (T : N →L[ℂ] N) :
    D.sideMap ρ ρ' (S + S') T = D.sideMap ρ ρ' S T + D.sideMap ρ ρ' S' T :=
  D.side_ext ρ _ _ fun v n => by simp

theorem sideMap_sub_left (S S' : commSub ρ ρ') (T : N →L[ℂ] N) :
    D.sideMap ρ ρ' (S - S') T = D.sideMap ρ ρ' S T - D.sideMap ρ ρ' S' T :=
  D.side_ext ρ _ _ fun v n => by simp

theorem sideMap_neg_left (S : commSub ρ ρ') (T : N →L[ℂ] N) :
    D.sideMap ρ ρ' (-S) T = -D.sideMap ρ ρ' S T :=
  D.side_ext ρ _ _ fun v n => by simp

theorem sideMap_smul_left (c : ℂ) (S : commSub ρ ρ') (T : N →L[ℂ] N) :
    D.sideMap ρ ρ' (c • S) T = c • D.sideMap ρ ρ' S T :=
  D.side_ext ρ _ _ fun v n => by simp

theorem sideMap_zero_left (T : N →L[ℂ] N) : D.sideMap ρ ρ' 0 T = 0 :=
  D.side_ext ρ _ _ fun v n => by simp

theorem sideMap_sub_right (S : commSub ρ ρ') (T T' : N →L[ℂ] N) :
    D.sideMap ρ ρ' S (T - T') = D.sideMap ρ ρ' S T - D.sideMap ρ ρ' S T' :=
  D.side_ext ρ _ _ fun v n => by simp

theorem sideMap_add_right (S : commSub ρ ρ') (T T' : N →L[ℂ] N) :
    D.sideMap ρ ρ' S (T + T') = D.sideMap ρ ρ' S T + D.sideMap ρ ρ' S T' :=
  D.side_ext ρ _ _ fun v n => by simp

theorem sideMap_smul_right (c : ℂ) (S : commSub ρ ρ') (T : N →L[ℂ] N) :
    D.sideMap ρ ρ' S (c • T) = c • D.sideMap ρ ρ' S T :=
  D.side_ext ρ _ _ fun v n => by simp

def sideMapT (S : commSub ρ ρ') : (N →L[ℂ] N) →L[ℂ] (D.Side ρ →L[ℂ] D.Side ρ') :=
  LinearMap.mkContinuous
    { toFun := fun T => D.sideMap ρ ρ' S T
      map_add' := fun T T' => D.sideMap_add_right ρ ρ' S T T'
      map_smul' := fun c T => D.sideMap_smul_right ρ ρ' c S T }
    ‖S.1‖ fun T => D.norm_sideMap_le ρ ρ' S T

@[simp] theorem sideMapT_apply (S : commSub ρ ρ') (T : N →L[ℂ] N) :
    D.sideMapT ρ ρ' S T = D.sideMap ρ ρ' S T := rfl

def sideMapL (T : N →L[ℂ] N) : commSub ρ ρ' →L[ℂ] (D.Side ρ →L[ℂ] D.Side ρ') :=
  LinearMap.mkContinuous
    { toFun := fun S => D.sideMap ρ ρ' S T
      map_add' := fun S S' => D.sideMap_add_left ρ ρ' S S' T
      map_smul' := fun c S => D.sideMap_smul_left ρ ρ' c S T }
    ‖T‖ fun S => by
      refine (D.norm_sideMap_le ρ ρ' S T).trans_eq ?_
      rw [mul_comm]
      rfl

@[simp] theorem sideMapL_apply (T : N →L[ℂ] N) (S : commSub ρ ρ') :
    D.sideMapL ρ ρ' T S = D.sideMap ρ ρ' S T := rfl

variable (μ : N →L[ℂ] N →L[ℂ] N) (hρe : ∀ v, ρ D.e v = v) (hμ : ∀ m, ‖μ m‖ ≤ ‖m‖)

include hρe in
theorem coeffMaps_sub_mem (t : D.J) (c : 𝒞 ⊗[ℂ] N) (w : V ⊗[ℂ] N) :
    coeffMaps ρ μ c w - TensorProduct.map (ContinuousLinearMap.id ℂ V).toLinearMap
      (μ (D.χD t (D.ιt c))).toLinearMap w ∈ D.sideK ρ t := by
  induction c with
  | add c c' hc hc' =>
    convert add_mem hc hc' using 1
    simp only [map_add, LinearMap.add_apply, ContinuousLinearMap.toLinearMap_add, TensorProduct.map_add_right]
    abel
  | tmul φ m =>
    induction w with
    | add w w' hw hw' =>
      convert add_mem hw hw' using 1
      simp only [map_add]
      abel
    | tmul v n =>
      apply Submodule.subset_span
      refine ⟨φ - D.χ t φ • D.e, v, μ m n, ?_, ?_⟩
      · rw [map_sub, map_smul, D.χ_e, smul_eq_mul, mul_one, sub_self]
      · simp [D.χD_ι, hρe, TensorProduct.sub_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

include hρe hμ in
theorem sideNorm_coeffMaps_le (c : 𝒞 ⊗[ℂ] N) (w : V ⊗[ℂ] N) :
    D.sideNorm ρ (coeffMaps ρ μ c w) ≤ ‖D.ιt c‖ * D.sideNorm ρ w := by
  change familyNorm _ _ ≤ ‖D.ιt c‖ * familyNorm _ _
  refine familyNorm_le _ fun t => ?_
  rw [fiberNorm_eq_of_sub_mem _ (D.coeffMaps_sub_mem ρ μ hρe t c w)]
  refine (fiberNorm_map_le _ _ _
    (D.sideK_map ρ ρ (commId ρ) _ t) (by positivity)
    (projNorm_map_le _ _) w).trans ?_
  refine mul_le_mul ?_ (fiberNorm_le_familyNorm _ t w) (fiberNorm_nonneg _ _) (norm_nonneg _)
  calc ‖(commId ρ).1‖ * ‖μ (D.χD t (D.ιt c))‖ ≤ 1 * ‖D.χD t (D.ιt c)‖ :=
        mul_le_mul ContinuousLinearMap.norm_id_le (hμ _) (norm_nonneg _) zero_le_one
    _ ≤ ‖D.ιt c‖ := by rw [one_mul]; exact D.norm_χD t _

def coeffAlg (c : 𝒞 ⊗[ℂ] N) : D.Side ρ →L[ℂ] D.Side ρ :=
  semiMap (D.sideNorm ρ) (D.sideNorm ρ) (coeffMaps ρ μ c) ‖D.ιt c‖
    (D.sideNorm_coeffMaps_le ρ μ hρe hμ c)

theorem coeffAlg_tm (c : 𝒞 ⊗[ℂ] N) (v : V) (n : N) :
    D.coeffAlg ρ μ hρe hμ c (D.sideTm ρ v n) =
      semiEmb (D.sideNorm ρ) (coeffMaps ρ μ c (v ⊗ₜ[ℂ] n)) := by
  simp [coeffAlg, sideTm]

def coeffAlgL : 𝒞 ⊗[ℂ] N →ₗ[ℂ] (D.Side ρ →L[ℂ] D.Side ρ) where
  toFun := D.coeffAlg ρ μ hρe hμ
  map_add' c c' := D.side_ext ρ _ _ fun v n => by simp [coeffAlg_tm]
  map_smul' a c := D.side_ext ρ _ _ fun v n => by simp [coeffAlg_tm]

theorem norm_coeffAlg_le (c : 𝒞 ⊗[ℂ] N) : ‖D.coeffAlgL ρ μ hρe hμ c‖ ≤ 1 * ‖D.ιt c‖ := by
  rw [one_mul]
  exact norm_semiMap_le _ _ _ (norm_nonneg _) _

def sideAct : 𝒟 →L[ℂ] (D.Side ρ →L[ℂ] D.Side ρ) := (D.coeffAlgL ρ μ hρe hμ).extendOfNorm D.ιt

theorem sideAct_ιt (c : 𝒞 ⊗[ℂ] N) : D.sideAct ρ μ hρe hμ (D.ιt c) = D.coeffAlg ρ μ hρe hμ c :=
  LinearMap.extendOfNorm_eq D.denseRange_ιt ⟨1, D.norm_coeffAlg_le ρ μ hρe hμ⟩ c

@[simp] theorem sideAct_tm (φ : 𝒞) (m : N) (v : V) (n : N) :
    D.sideAct ρ μ hρe hμ (D.ι φ m) (D.sideTm ρ v n) = D.sideTm ρ (ρ φ v) (μ m n) := by
  rw [← D.ιt_tmul, sideAct_ιt, coeffAlg_tm, coeffMaps_tmul]
  rfl

theorem norm_sideAct_le (d : 𝒟) : ‖D.sideAct ρ μ hρe hμ d‖ ≤ ‖d‖ :=
  ((D.sideAct ρ μ hρe hμ).le_opNorm d).trans (mul_le_of_le_one_left (norm_nonneg d)
    (LinearMap.opNorm_extendOfNorm_le D.denseRange_ιt zero_le_one (D.norm_coeffAlg_le ρ μ hρe hμ)))

theorem sideMap_sideAct (hρe' : ∀ v, ρ' D.e v = v) (S : commSub ρ ρ') (T : N →L[ℂ] N)
    (Φ : 𝒟 →L[ℂ] 𝒟) (ΦN : N → N) (hΦ : ∀ φ m, Φ (D.ι φ m) = D.ι φ (ΦN m))
    (hT : ∀ m n, T (μ m n) = μ (ΦN m) (T n)) (d : 𝒟) :
    (D.sideMap ρ ρ' S T).comp (D.sideAct ρ μ hρe hμ d) =
      (D.sideAct ρ' μ hρe' hμ (Φ d)).comp (D.sideMap ρ ρ' S T) := by
  refine D.induction ?_ ?_ ?_ ?_ ?_ d
  · exact isClosed_eq (continuous_const.clm_comp (D.sideAct ρ μ hρe hμ).continuous)
      (((D.sideAct ρ' μ hρe' hμ).continuous.comp Φ.continuous).clm_comp continuous_const)
  · simp
  · intro a b ha hb
    simp only [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ha, hb]
  · intro c a ha
    simp only [map_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ha]
  · intro φ m
    refine D.side_ext ρ _ _ fun v n => ?_
    simp only [ContinuousLinearMap.comp_apply, sideAct_tm, sideMap_tm, hΦ, S.2 φ v, hT]

theorem sideMap_sideAct_apply (hρe' : ∀ v, ρ' D.e v = v) (S : commSub ρ ρ') (T : N →L[ℂ] N)
    (Φ : 𝒟 →L[ℂ] 𝒟) (ΦN : N → N) (hΦ : ∀ φ m, Φ (D.ι φ m) = D.ι φ (ΦN m))
    (hT : ∀ m n, T (μ m n) = μ (ΦN m) (T n)) (d : 𝒟) (x : D.Side ρ) :
    D.sideMap ρ ρ' S T (D.sideAct ρ μ hρe hμ d x) =
      D.sideAct ρ' μ hρe' hμ (Φ d) (D.sideMap ρ ρ' S T x) := by
  have h := D.sideMap_sideAct ρ ρ' μ hρe hμ hρe' S T Φ ΦN hΦ hT d
  exact congrArg (fun F : D.Side ρ →L[ℂ] D.Side ρ' => F x) h

theorem dense_sideAct (happrox : ∀ (n : N) (ε : ℝ), 0 < ε → ∃ u : N, ‖u‖ ≤ 1 ∧ ‖μ u n - n‖ < ε) :
    Dense (Submodule.span ℂ {x | ∃ b ∈ (Set.univ : Set 𝒟), ∃ y, D.sideAct ρ μ hρe hμ b y = x} :
      Set (D.Side ρ)) := by
  intro x
  refine D.side_induction ρ ?_ ?_ ?_ x
  · exact isClosed_closure
  · intro a b ha hb
    exact (Submodule.span ℂ _).topologicalClosure.add_mem ha hb
  · intro v n
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨u, -, hu⟩ := happrox n (ε / (‖v‖ + 1)) (by positivity)
    refine ⟨D.sideAct ρ μ hρe hμ (D.ι D.e u) (D.sideTm ρ v n),
      Submodule.subset_span ⟨_, Set.mem_univ _, _, rfl⟩, ?_⟩
    rw [sideAct_tm, hρe, dist_eq_norm, ← sideTm_sub_right]
    have h1 : ‖v‖ * ‖n - μ u n‖ ≤ ‖v‖ * (ε / (‖v‖ + 1)) :=
      mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hu.le) (norm_nonneg v)
    have h2 : ‖v‖ * (ε / (‖v‖ + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    exact ((D.norm_sideTm_le ρ v _).trans h1).trans_lt h2

variable [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]

theorem sideAct_mul (hρ : ∀ φ ψ v, ρ (φ * ψ) v = ρ φ (ρ ψ v))
    (hμm : ∀ m n k, μ (m * n) k = μ m (μ n k)) (a b : 𝒟) :
    D.sideAct ρ μ hρe hμ (a * b) = (D.sideAct ρ μ hρe hμ a).comp (D.sideAct ρ μ hρe hμ b) := by
  have hgen : ∀ φ m b, D.sideAct ρ μ hρe hμ (D.ι φ m * b) =
      (D.sideAct ρ μ hρe hμ (D.ι φ m)).comp (D.sideAct ρ μ hρe hμ b) := by
    intro φ m b
    refine D.induction ?_ ?_ ?_ ?_ ?_ b
    · exact isClosed_eq ((D.sideAct ρ μ hρe hμ).continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.clm_comp (D.sideAct ρ μ hρe hμ).continuous)
    · simp
    · intro x y hx hy
      rw [mul_add, map_add, hx, hy, map_add, ContinuousLinearMap.comp_add]
    · intro c x hx
      rw [mul_smul_comm, map_smul, hx, map_smul, ContinuousLinearMap.comp_smul]
    · intro ψ n
      refine D.side_ext ρ _ _ fun v k => ?_
      rw [D.ι_mul, ContinuousLinearMap.comp_apply, sideAct_tm, sideAct_tm, sideAct_tm, hρ, hμm]
  refine D.induction ?_ ?_ ?_ ?_ ?_ a
  · exact isClosed_eq ((D.sideAct ρ μ hρe hμ).continuous.comp (continuous_id.mul continuous_const))
      ((D.sideAct ρ μ hρe hμ).continuous.clm_comp continuous_const)
  · simp
  · intro x y hx hy
    rw [add_mul, map_add, hx, hy, map_add, ContinuousLinearMap.add_comp]
  · intro c x hx
    rw [smul_mul_assoc, map_smul, hx, map_smul, ContinuousLinearMap.smul_comp]
  · intro φ m
    exact hgen φ m b

theorem sideAct_mul_rev (hρ : ∀ φ ψ v, ρ (φ * ψ) v = ρ ψ (ρ φ v))
    (hμm : ∀ m n k, μ (m * n) k = μ n (μ m k)) (a b : 𝒟) :
    D.sideAct ρ μ hρe hμ (a * b) = (D.sideAct ρ μ hρe hμ b).comp (D.sideAct ρ μ hρe hμ a) := by
  have hgen : ∀ φ m b, D.sideAct ρ μ hρe hμ (D.ι φ m * b) =
      (D.sideAct ρ μ hρe hμ b).comp (D.sideAct ρ μ hρe hμ (D.ι φ m)) := by
    intro φ m b
    refine D.induction ?_ ?_ ?_ ?_ ?_ b
    · exact isClosed_eq ((D.sideAct ρ μ hρe hμ).continuous.comp (continuous_const.mul continuous_id))
        ((D.sideAct ρ μ hρe hμ).continuous.clm_comp continuous_const)
    · simp
    · intro x y hx hy
      rw [mul_add, map_add, hx, hy, map_add, ContinuousLinearMap.add_comp]
    · intro c x hx
      rw [mul_smul_comm, map_smul, hx, map_smul, ContinuousLinearMap.smul_comp]
    · intro ψ n
      refine D.side_ext ρ _ _ fun v k => ?_
      rw [D.ι_mul, ContinuousLinearMap.comp_apply, sideAct_tm, sideAct_tm, sideAct_tm, hρ, hμm]
  refine D.induction ?_ ?_ ?_ ?_ ?_ a
  · exact isClosed_eq ((D.sideAct ρ μ hρe hμ).continuous.comp (continuous_id.mul continuous_const))
      (continuous_const.clm_comp (D.sideAct ρ μ hρe hμ).continuous)
  · simp
  · intro x y hx hy
    rw [add_mul, map_add, hx, hy, map_add, ContinuousLinearMap.comp_add]
  · intro c x hx
    rw [smul_mul_assoc, map_smul, hx, map_smul, ContinuousLinearMap.comp_smul]
  · intro φ m
    exact hgen φ m b

end Side

end CoeffData

end Bost.Lafforgue
