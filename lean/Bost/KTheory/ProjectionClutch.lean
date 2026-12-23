module

public import Bost.Analytic.IdempotentPathLifting
public import Bost.TopK.Blocks
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
open scoped unitInterval Classical Matrix.Norms.Operator Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Analytic Topology

namespace Bost.KTheory

variable {A : Type*} [NormedRing A] [CompleteSpace A] {ι : Type}
    [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix (ι ⊕ ι) (ι ⊕ ι) A
local notation "R" => Matrix ι ι A
local notation "P₀" => base ι A

omit [CompleteSpace A] in
private theorem blockOff_of_commutes {u : M} (hu : u * P₀ = P₀ * u) :
    u.toBlocks₁₂ = 0 ∧ u.toBlocks₂₁ = 0 := by
  have h : fromBlocks (u.toBlocks₁₁) 0 (u.toBlocks₂₁) 0 =
      fromBlocks (u.toBlocks₁₁) (u.toBlocks₁₂) 0 0 := by
    conv at hu =>
      lhs
      rw [← fromBlocks_toBlocks u]
    conv at hu =>
      rhs
      rw [← fromBlocks_toBlocks u]
    simpa [base, fromBlocks_multiply] using hu
  have h₁ := congrArg toBlocks₁₂ h
  have h₂ := congrArg toBlocks₂₁ h
  exact ⟨h₁.symm, h₂⟩

omit [CompleteSpace A] in
theorem upperProduct {u v : M} (hu : u * P₀ = P₀ * u) (hv : v * P₀ = P₀ * v) :
    (u*v).toBlocks₁₁ = u.toBlocks₁₁ * v.toBlocks₁₁ := by
  have hu' := blockOff_of_commutes hu
  have hv' := blockOff_of_commutes hv
  have eu : u = fromBlocks u.toBlocks₁₁ 0 0 u.toBlocks₂₂ := by
    calc
      _ = fromBlocks u.toBlocks₁₁ u.toBlocks₁₂ u.toBlocks₂₁ u.toBlocks₂₂ := (fromBlocks_toBlocks u).symm
      _ = _ := by rw [hu'.1, hu'.2]
  have ev : v = fromBlocks v.toBlocks₁₁ 0 0 v.toBlocks₂₂ := by
    calc
      _ = fromBlocks v.toBlocks₁₁ v.toBlocks₁₂ v.toBlocks₂₁ v.toBlocks₂₂ := (fromBlocks_toBlocks v).symm
      _ = _ := by rw [hv'.1, hv'.2]
  conv_lhs => rw [eu, ev, fromBlocks_multiply]
  simp

omit [CompleteSpace A] in
theorem inverse_commutes (u : Mˣ) (hu : u.val * P₀ = P₀ * u.val) :
    (u⁻¹).val * P₀ = P₀ * (u⁻¹).val := by
  have h := congrArg (fun a : M => (u⁻¹).val * a * (u⁻¹).val) hu
  calc
    _ = (u⁻¹).val * (P₀ * u.val) * (u⁻¹).val := by rw [mul_assoc, mul_assoc P₀, Units.mul_inv, mul_one]
    _ = (u⁻¹).val * (u.val * P₀) * (u⁻¹).val := h.symm
    _ = _ := by rw [← mul_assoc (u⁻¹).val u.val, Units.inv_mul, one_mul]

def upperUnit (u : Mˣ) (hu : u.val * P₀ = P₀ * u.val) : Rˣ where
  val := u.val.toBlocks₁₁
  inv := (u⁻¹).val.toBlocks₁₁
  val_inv := by
    rw [← upperProduct hu (inverse_commutes u hu), Units.mul_inv]
    exact Matrix.ext fun i j => by simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  inv_val := by
    rw [← upperProduct (inverse_commutes u hu) hu, Units.inv_mul]
    exact Matrix.ext fun i j => by simp [Matrix.toBlocks₁₁, Matrix.one_apply]

omit [CompleteSpace A] in
theorem upperUnit_one (h : (1 : Mˣ).val * P₀ = P₀ * (1 : Mˣ).val) : upperUnit 1 h = 1 := by
  apply Units.ext
  exact Matrix.ext fun i j => by simp [upperUnit, Matrix.toBlocks₁₁, Matrix.one_apply]

omit [CompleteSpace A] in
theorem upperUnit_ext {u v : Mˣ} (hu : u.val * P₀ = P₀ * u.val) (hv : v.val * P₀ = P₀ * v.val)
    (h : u = v) : upperUnit u hu = upperUnit v hv := by subst v; rfl

theorem continuous_upperUnit {Z : Type*} [TopologicalSpace Z] (u : Z → Mˣ) (h : Continuous u)
    (hu : ∀ z, (u z).val * P₀ = P₀ * (u z).val) : Continuous fun z => upperUnit (u z) (hu z) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun z => (u z).val.toBlocks₁₁
  exact (Units.continuous_val.comp h).matrix_submatrix Sum.inl Sum.inl

theorem projection_clutch_null_fixed {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (F : C(I × (I × Z), M)) (hF : ∀ w, F w * F w = F w)
    (hbottom : ∀ s z, F (s,0,z) = P₀) (htop : ∀ s z, F (s,1,z) = P₀)
    (hend : ∀ t z, F (1,t,z) = P₀)
    (U : C(I × Z, Mˣ)) (hU0 : ∀ z, U (0,z) = 1)
    (hU : ∀ w, (U w).val * P₀ = F (0,w) * (U w).val)
    (S : Set Z) (hS : ∀ z ∈ S, ∀ s t, F (s,t,z) = P₀)
    (hUS : ∀ z ∈ S, ∀ t, U (t,z) = 1)
    (c : A →+* A) (Tfix : Set Z)
    (hFc : ∀ z ∈ Tfix, ∀ s t, c.mapMatrix (F (s,t,z)) = F (s,t,z))
    (hUc : ∀ z ∈ Tfix, ∀ t, c.mapMatrix (U (t,z)).val = (U (t,z)).val) :
    ∃ J : C(I × Z, Rˣ),
      (∀ z, J (0,z) = upperUnit (U (1,z)) (by rw [hU,htop])) ∧
      (∀ z, J (1,z) = 1) ∧ (∀ z ∈ S, ∀ t, J (t,z) = 1) ∧
      (∀ z ∈ Tfix, ∀ t, c.mapMatrix (J (t,z)).val = (J (t,z)).val) := by
  obtain ⟨W,hW0,hW,hWconst,hWfix⟩ := exists_idempotent_transport_fixed F hF
    (RingHom.mapMatrix c) {w : I×Z | w.2∈Tfix} (fun w hw s => hFc w.2 hw s w.1)
  let V (w : I × (I × Z)) : Mˣ := W w * U w.2
  have hV : Continuous V := W.continuous.mul (U.continuous.comp continuous_snd)
  have hVfix (z : Z) (hz : z∈Tfix) (s t : I) :
      c.mapMatrix (V (s,t,z)).val = (V (s,t,z)).val := by
    change c.mapMatrix ((W (s,t,z)).val*(U (t,z)).val) = _
    rw [map_mul,hWfix (t,z) hz s,hUc z hz t]
    rfl
  have hupper (u : Mˣ) (hu : u.val*P₀=P₀*u.val) (h : c.mapMatrix u.val = u.val) :
      c.mapMatrix (upperUnit u hu).val = (upperUnit u hu).val := by
    apply Matrix.ext
    intro i j
    exact congrFun (congrFun h (.inl i)) (.inl j)
  have hV0 (t : I) (z : Z) : V (0,t,z) = U (t,z) := by
    dsimp only [V]
    rw [hW0, one_mul]
  have hVbot (s : I) (z : Z) : V (s,0,z) = 1 := by
    dsimp only [V]
    rw [hWconst (0,z) (fun t => (hbottom t z).trans (hbottom 0 z).symm), hU0, one_mul]
  have hVS (z : Z) (hz : z ∈ S) (s t : I) : V (s,t,z) = 1 := by
    dsimp only [V]
    rw [hWconst (t,z) (fun r => (hS z hz r t).trans (hS z hz 0 t).symm), hUS z hz t, one_mul]
  have hVP (w : I × (I × Z)) : (V w).val * P₀ = F w * (V w).val := by
    change (W w).val * (U w.2).val * P₀ = F w * ((W w).val * (U w.2).val)
    rw [mul_assoc, hU, ← mul_assoc]
    exact (congrArg (fun a : M => a * (U w.2).val) (hW w)).trans (mul_assoc _ _ _)
  have ht (w : I × Z) : (V (w.1,1,w.2)).val * P₀ =
      P₀ * (V (w.1,1,w.2)).val := by rw [hVP,htop]
  have he (w : I × Z) : (V (1,w)).val * P₀ = P₀ * (V (1,w)).val := by rw [hVP,hend]
  let T : C(I × Z,Rˣ) := ⟨fun w => upperUnit (V (w.1,1,w.2)) (ht w),
    continuous_upperUnit _ (hV.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))) ht⟩
  let D : C(I × Z,Rˣ) := ⟨fun w => upperUnit (V (1,w)) (he w),
    continuous_upperUnit _ (hV.comp (continuous_const.prodMk continuous_id)) he⟩
  let a : C(Z,Rˣ) := T.comp ⟨fun z => (0,z),continuous_const.prodMk continuous_id⟩
  let b : C(Z,Rˣ) := T.comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩
  have hUTop (z : Z) : (U (1,z)).val * P₀ = P₀ * (U (1,z)).val := by rw [hU,htop]
  have hOne : (1 : Mˣ).val * P₀ = P₀ * (1 : Mˣ).val := by simp
  have ha (z : Z) : a z = upperUnit (U (1,z)) (hUTop z) :=
    upperUnit_ext (ht (0,z)) (hUTop z) (hV0 1 z)
  have hD0 (z : Z) : D (0,z) = 1 := (upperUnit_ext (he (0,z)) hOne (hVbot 1 z)).trans (upperUnit_one hOne)
  have hD1 (z : Z) : D (1,z) = b z := rfl
  have hTrel (z : Z) (hz : z ∈ S) (t : I) : T (t,z) = 1 :=
    (upperUnit_ext (ht (t,z)) hOne (hVS z hz t 1)).trans (upperUnit_one hOne)
  have hDrel (z : Z) (hz : z ∈ S) (t : I) : D (t,z) = 1 :=
    (upperUnit_ext (he (t,z)) hOne (hVS z hz 1 t)).trans (upperUnit_one hOne)
  let HT : ContinuousMap.HomotopyRel a b S :=
    ⟨⟨T,fun _ => rfl,fun _ => rfl⟩,
      fun t z hz => (hTrel z hz t).trans (hTrel z hz 0).symm⟩
  let HD : ContinuousMap.HomotopyRel (ContinuousMap.const Z 1) b S :=
    ⟨⟨D,hD0,hD1⟩,fun t z hz => hDrel z hz t⟩
  let J := HT.trans HD.symm
  refine ⟨J.toHomotopy.toContinuousMap, fun z => (J.apply_zero z).trans (ha z),
    fun z => J.apply_one z, fun z hz t => (J.prop' t z hz).trans (hTrel z hz 0),?_⟩
  intro z hz t
  change c.mapMatrix (J (t,z)).val = (J (t,z)).val
  rw [ContinuousMap.HomotopyRel.trans_apply]
  split
  · exact hupper _ (ht _) (hVfix z hz _ 1)
  · exact hupper _ (he _) (hVfix z hz 1 _)


theorem projection_clutch_null {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (F : C(I × (I × Z), M)) (hF : ∀ w, F w * F w = F w)
    (hbottom : ∀ s z, F (s,0,z) = P₀) (htop : ∀ s z, F (s,1,z) = P₀)
    (hend : ∀ t z, F (1,t,z) = P₀)
    (U : C(I × Z, Mˣ)) (hU0 : ∀ z, U (0,z) = 1)
    (hU : ∀ w, (U w).val * P₀ = F (0,w) * (U w).val)
    (S : Set Z) (hS : ∀ z ∈ S, ∀ s t, F (s,t,z) = P₀)
    (hUS : ∀ z ∈ S, ∀ t, U (t,z) = 1) :
    ∃ J : C(I × Z, Rˣ),
      (∀ z, J (0,z) = upperUnit (U (1,z)) (by rw [hU,htop])) ∧
      (∀ z, J (1,z) = 1) ∧ (∀ z ∈ S, ∀ t, J (t,z) = 1) := by
  obtain ⟨J,h0,h1,hrel,_⟩ := projection_clutch_null_fixed F hF hbottom htop hend U hU0 hU S hS hUS
    (RingHom.id A) ∅ (by simp) (by simp)
  exact ⟨J,h0,h1,hrel⟩

end Bost.KTheory
