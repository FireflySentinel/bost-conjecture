module

public import Bost.Lafforgue.Homotopy.Group

@[expose] public section

noncomputable section
open scoped unitInterval Topology
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w

section Defects

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L : ContinuousLength G}
  {E : BanachPair ℂ B} (P : WeightedPairedCovariance α β L E)

theorem act_act_inv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : WeightedAction (𝕜 := ℂ) L V) (g : G) (v : V) : ρ.action g (ρ.action g⁻¹ v) = v := by
  change (ρ.action g * ρ.action g⁻¹) v = v
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

theorem translate_translate_inv (g : G) (T : E.Operator) :
    P.group.translate g (P.group.translate g⁻¹ T) = T := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro v
  · simp only [WeightedBanachPairAction.translate_left, inv_inv, act_act_inv]
  · simp only [WeightedBanachPairAction.translate_right, inv_inv, act_act_inv]

theorem compose_translate_eq (g : G) (X K : E.Operator) :
    composeOperator (P.group.translate g X) K =
      P.group.translate g (composeOperator X (P.group.translate g⁻¹ K)) := by
  rw [P.translate_compose, translate_translate_inv]

theorem translate_compose_mem {X K : E.Operator} (hX : E.IsModuleOperator X)
    (hK : K ∈ E.compactOperators) (g : G) :
    composeOperator (P.group.translate g X) K ∈ E.compactOperators := by
  rw [compose_translate_eq]
  exact P.group.translate_mem_compact g (compose_compact_left hX (P.group.translate_mem_compact g⁻¹ hK))

theorem continuous_translate_compose [IsTopologicalGroup G] {X : E.Operator} (hX : E.IsModuleOperator X)
    {K : G → E.Operator} (hK : Continuous K) (hKc : ∀ g, K g ∈ E.compactOperators) :
    Continuous fun g => composeOperator (P.group.translate g X) (K g) := by
  have h₀ : Continuous fun g : G => (⟨K g, hKc g⟩ : E.compactOperators) := hK.subtype_mk hKc
  have h₀' : Continuous fun g : G => ((g⁻¹, ⟨K g, hKc g⟩) : G × E.compactOperators) := continuous_inv.prodMk h₀
  have hu := WeightedBanachPairAction.continuous_translate_compact_uncurry (𝕜 := ℂ) P.group
  have h₁' := hu.comp h₀'
  have h₁ : Continuous fun g : G => P.group.translate g⁻¹ (K g) := h₁'
  have hc₂ (g : G) : composeOperator X (P.group.translate g⁻¹ (K g)) ∈ E.compactOperators :=
    compose_compact_left hX (P.group.translate_mem_compact g⁻¹ (hKc g))
  have h₂ : Continuous fun g : G => composeOperator X (P.group.translate g⁻¹ (K g)) :=
    continuous_compose continuous_const h₁
  have h₂' : Continuous fun g : G =>
      ((g, ⟨composeOperator X (P.group.translate g⁻¹ (K g)), hc₂ g⟩) : G × E.compactOperators) :=
    continuous_id.prodMk (h₂.subtype_mk hc₂)
  have h₃' := hu.comp h₂'
  have h₃ : Continuous fun g : G => P.group.translate g (composeOperator X (P.group.translate g⁻¹ (K g))) := h₃'
  exact h₃.congr fun g => (compose_translate_eq P g X (K g)).symm

def conjD (T : E.Operator) (g : G) (a : A) : E.Operator :=
  composeOperator (P.group.translate g T - T) (P.sourceOperator a)

def commD (T : E.Operator) (a : A) : E.Operator :=
  composeOperator T (P.sourceOperator a) - composeOperator (P.sourceOperator a) T

theorem conjD_add (T S : E.Operator) (g : G) (a : A) : conjD P (T + S) g a = conjD P T g a + conjD P S g a := by
  have h : P.group.translate g (T + S) - (T + S) = (P.group.translate g T - T) + (P.group.translate g S - S) := by
    rw [map_add]; abel
  rw [conjD, h, compose_add_left]
  rfl

theorem conjD_smul (c : ℂ) (T : E.Operator) (g : G) (a : A) : conjD P (c • T) g a = c • conjD P T g a := by
  have h : P.group.translate g (c • T) - c • T = c • (P.group.translate g T - T) := by
    rw [map_smul, smul_sub]
  rw [conjD, h, compose_smul_left]
  rfl

theorem commD_add (T S : E.Operator) (a : A) : commD P (T + S) a = commD P T a + commD P S a := by
  simp only [commD, compose_add_left, compose_add_right]
  abel

theorem commD_smul (c : ℂ) (T : E.Operator) (a : A) : commD P (c • T) a = c • commD P T a := by
  simp only [commD, compose_smul_left, compose_smul_right, smul_sub]

theorem defects_zero : P.HasCompactDefects 0 where
  commutator a := by
    rw [compose_zero_left, compose_zero_right, sub_self]
    exact Submodule.zero_mem _
  localizedConjugate g a := by
    rw [map_zero, sub_self, compose_zero_left]
    exact Submodule.zero_mem _
  continuous_localizedConjugate a := by
    simp only [map_zero, sub_self, compose_zero_left]
    exact continuous_const

theorem defects_add {T S : E.Operator} (hT : P.HasCompactDefects T) (hS : P.HasCompactDefects S) :
    P.HasCompactDefects (T + S) where
  commutator a := by
    have h := commD_add P T S a
    simp only [commD] at h
    rw [h]
    exact add_mem (hT.commutator a) (hS.commutator a)
  localizedConjugate g a := by
    have h := conjD_add P T S g a
    simp only [conjD] at h
    rw [h]
    exact add_mem (hT.localizedConjugate g a) (hS.localizedConjugate g a)
  continuous_localizedConjugate a :=
    ((hT.continuous_localizedConjugate a).add (hS.continuous_localizedConjugate a)).congr
      fun g => (conjD_add P T S g a).symm

theorem defects_smul (c : ℂ) {T : E.Operator} (hT : P.HasCompactDefects T) :
    P.HasCompactDefects (c • T) where
  commutator a := by
    have h := commD_smul P c T a
    simp only [commD] at h
    rw [h]
    exact Submodule.smul_mem _ c (hT.commutator a)
  localizedConjugate g a := by
    have h := conjD_smul P c T g a
    simp only [conjD] at h
    rw [h]
    exact Submodule.smul_mem _ c (hT.localizedConjugate g a)
  continuous_localizedConjugate a :=
    ((hT.continuous_localizedConjugate a).const_smul c).congr fun g => (conjD_smul P c T g a).symm

theorem defects_neg {T : E.Operator} (hT : P.HasCompactDefects T) : P.HasCompactDefects (-T) := by
  simpa using defects_smul P (-1) hT

theorem defects_sub {T S : E.Operator} (hT : P.HasCompactDefects T) (hS : P.HasCompactDefects S) :
    P.HasCompactDefects (T - S) := by
  simpa [sub_eq_add_neg] using defects_add P hT (defects_neg P hS)

theorem defects_compose [IsTopologicalGroup G] {X Y : E.Operator} (hXm : E.IsModuleOperator X)
    (hYm : E.IsModuleOperator Y) (hX : P.HasCompactDefects X) (hY : P.HasCompactDefects Y) :
    P.HasCompactDefects (composeOperator X Y) where
  commutator a := by
    have h : composeOperator (composeOperator X Y) (P.sourceOperator a) -
        composeOperator (P.sourceOperator a) (composeOperator X Y) =
        composeOperator X (composeOperator Y (P.sourceOperator a) - composeOperator (P.sourceOperator a) Y) +
          composeOperator (composeOperator X (P.sourceOperator a) - composeOperator (P.sourceOperator a) X) Y := by
      simp only [compose_sub_left, compose_sub_right, compose_assoc]
      abel
    rw [h]
    exact add_mem (compose_compact_left hXm (hY.commutator a)) (compose_compact_right hYm (hX.commutator a))
  localizedConjugate g a := by
    have h : composeOperator (P.group.translate g (composeOperator X Y) - composeOperator X Y) (P.sourceOperator a) =
        composeOperator (P.group.translate g X) (composeOperator (P.group.translate g Y - Y) (P.sourceOperator a)) +
          composeOperator (composeOperator (P.group.translate g X - X) (P.sourceOperator a)) Y +
          (composeOperator (P.group.translate g X)
              (composeOperator Y (P.sourceOperator a) - composeOperator (P.sourceOperator a) Y) -
            composeOperator X (composeOperator Y (P.sourceOperator a) - composeOperator (P.sourceOperator a) Y)) := by
      rw [P.translate_compose]
      simp only [compose_sub_left, compose_sub_right, compose_assoc]
      abel
    rw [h]
    exact add_mem (add_mem (translate_compose_mem P hXm (hY.localizedConjugate g a) g)
      (compose_compact_right hYm (hX.localizedConjugate g a)))
      (sub_mem (translate_compose_mem P hXm (hY.commutator a) g) (compose_compact_left hXm (hY.commutator a)))
  continuous_localizedConjugate a := by
    have h₁ := continuous_translate_compose P hXm (hY.continuous_localizedConjugate a)
      (fun g => hY.localizedConjugate g a)
    have h₂ := continuous_compose (hX.continuous_localizedConjugate a) (continuous_const (y := Y))
    have h₃ := continuous_translate_compose P hXm (continuous_const (y := composeOperator Y (P.sourceOperator a) -
      composeOperator (P.sourceOperator a) Y)) (fun _ => hY.commutator a)
    have h₄ := h₃.sub (continuous_const (y := composeOperator X (composeOperator Y (P.sourceOperator a) -
      composeOperator (P.sourceOperator a) Y)))
    refine ((h₁.add h₂).add h₄).congr fun g => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [P.translate_compose]
    simp only [compose_sub_left, compose_sub_right, compose_assoc]
    abel

structure Negligible (T : E.Operator) : Prop where
  defects : P.HasCompactDefects T
  left (a : A) : composeOperator T (P.sourceOperator a) ∈ E.compactOperators
  right (a : A) : composeOperator (P.sourceOperator a) T ∈ E.compactOperators

theorem negligible_zero : Negligible P 0 where
  defects := defects_zero P
  left a := by rw [compose_zero_left]; exact Submodule.zero_mem _
  right a := by rw [compose_zero_right]; exact Submodule.zero_mem _

theorem negligible_add {T S : E.Operator} (hT : Negligible P T) (hS : Negligible P S) : Negligible P (T + S) where
  defects := defects_add P hT.defects hS.defects
  left a := by rw [compose_add_left]; exact add_mem (hT.left a) (hS.left a)
  right a := by rw [compose_add_right]; exact add_mem (hT.right a) (hS.right a)

theorem negligible_smul (c : ℂ) {T : E.Operator} (hT : Negligible P T) : Negligible P (c • T) where
  defects := defects_smul P c hT.defects
  left a := by rw [compose_smul_left]; exact Submodule.smul_mem _ c (hT.left a)
  right a := by rw [compose_smul_right]; exact Submodule.smul_mem _ c (hT.right a)

theorem negligible_neg {T : E.Operator} (hT : Negligible P T) : Negligible P (-T) := by
  simpa using negligible_smul P (-1) hT

theorem negligible_sub {T S : E.Operator} (hT : Negligible P T) (hS : Negligible P S) : Negligible P (T - S) := by
  simpa [sub_eq_add_neg] using negligible_add P hT (negligible_neg P hS)

theorem negligible_compose_left [IsTopologicalGroup G] {X Y : E.Operator} (hXm : E.IsModuleOperator X)
    (hYm : E.IsModuleOperator Y) (hX : Negligible P X) (hY : P.HasCompactDefects Y) :
    Negligible P (composeOperator X Y) where
  defects := defects_compose P hXm hYm hX.defects hY
  left a := by
    have h : composeOperator (composeOperator X Y) (P.sourceOperator a) =
        composeOperator (composeOperator X (P.sourceOperator a)) Y +
          composeOperator X (composeOperator Y (P.sourceOperator a) - composeOperator (P.sourceOperator a) Y) := by
      simp only [compose_sub_right, compose_assoc]
      abel
    rw [h]
    exact add_mem (compose_compact_right hYm (hX.left a)) (compose_compact_left hXm (hY.commutator a))
  right a := by
    rw [← compose_assoc]
    exact compose_compact_right hYm (hX.right a)

theorem negligible_compose_right [IsTopologicalGroup G] {X Y : E.Operator} (hXm : E.IsModuleOperator X)
    (hYm : E.IsModuleOperator Y) (hX : Negligible P X) (hY : P.HasCompactDefects Y) :
    Negligible P (composeOperator Y X) where
  defects := defects_compose P hYm hXm hY hX.defects
  left a := by
    rw [compose_assoc]
    exact compose_compact_left hYm (hX.left a)
  right a := by
    have h : composeOperator (P.sourceOperator a) (composeOperator Y X) =
        composeOperator Y (composeOperator (P.sourceOperator a) X) -
          composeOperator (composeOperator Y (P.sourceOperator a) - composeOperator (P.sourceOperator a) Y) X := by
      simp only [compose_sub_left, compose_assoc]
      abel
    rw [h]
    exact sub_mem (compose_compact_left hYm (hX.right a)) (compose_compact_right hXm (hY.commutator a))

end Defects

section Cycles

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L : ContinuousLength G}

theorem BanachCycle.withOp_congr (x : BanachCycle.{w} α β L) {T T' : x.E.Operator} (h : T = T')
    (hmod : x.E.IsModuleOperator T) (hodd : composeOperator x.grading T = -composeOperator T x.grading)
    (hdef : x.cov.HasCompactDefects T)
    (hsq : ∀ a, composeOperator (composeOperator T T - operatorId x.E) (x.cov.sourceOperator a) ∈
      x.E.compactOperators)
    (hmod' : x.E.IsModuleOperator T') (hodd' : composeOperator x.grading T' = -composeOperator T' x.grading)
    (hdef' : x.cov.HasCompactDefects T')
    (hsq' : ∀ a, composeOperator (composeOperator T' T' - operatorId x.E) (x.cov.sourceOperator a) ∈
      x.E.compactOperators) :
    x.withOp T hmod hodd hdef hsq = x.withOp T' hmod' hodd' hdef' hsq' := by
  subst h
  rfl

structure BanachCycle.InD (x : BanachCycle.{w} α β L) (T : x.E.Operator) : Prop where
  module : x.E.IsModuleOperator T
  odd : composeOperator x.grading T = -composeOperator T x.grading
  defects : x.cov.HasCompactDefects T

theorem BanachCycle.InD.add {x : BanachCycle.{w} α β L} {T S : x.E.Operator} (hT : x.InD T) (hS : x.InD S) :
    x.InD (T + S) where
  module := isModuleOperator_add hT.module hS.module
  odd := by rw [compose_add_left, compose_add_right, hT.odd, hS.odd, neg_add]
  defects := defects_add x.cov hT.defects hS.defects

theorem BanachCycle.InD.smul {x : BanachCycle.{w} α β L} (c : ℂ) {T : x.E.Operator} (hT : x.InD T) :
    x.InD (c • T) where
  module := isModuleOperator_smul c hT.module
  odd := by rw [compose_smul_left, compose_smul_right, hT.odd, smul_neg]
  defects := defects_smul x.cov c hT.defects

theorem BanachCycle.InD.sub {x : BanachCycle.{w} α β L} {T S : x.E.Operator} (hT : x.InD T) (hS : x.InD S) :
    x.InD (T - S) := by
  simpa [sub_eq_add_neg] using hT.add (hS.smul (-1))

theorem odd_compose_odd {E : BanachPair ℂ B} {γ X Y : E.Operator} (hX : composeOperator γ X = -composeOperator X γ)
    (hY : composeOperator γ Y = -composeOperator Y γ) :
    composeOperator γ (composeOperator X Y) = composeOperator (composeOperator X Y) γ := by
  rw [← compose_assoc, hX, compose_neg_left, compose_assoc, hY, compose_neg_right, neg_neg, ← compose_assoc]

theorem odd_compose_even {E : BanachPair ℂ B} {γ X Y : E.Operator} (hX : composeOperator γ X = -composeOperator X γ)
    (hY : composeOperator γ Y = composeOperator Y γ) :
    composeOperator γ (composeOperator X Y) = -composeOperator (composeOperator X Y) γ := by
  rw [← compose_assoc, hX, compose_neg_left, compose_assoc, hY, ← compose_assoc]

theorem BanachCycle.InD.triple [IsTopologicalGroup G] {x : BanachCycle.{w} α β L} {T S R : x.E.Operator}
    (hT : x.InD T) (hS : x.InD S) (hR : x.InD R) : x.InD (composeOperator T (composeOperator S R)) where
  module := compose_isModuleOperator hT.module (compose_isModuleOperator hS.module hR.module)
  odd := odd_compose_even hT.odd (odd_compose_odd hS.odd hR.odd)
  defects := defects_compose x.cov hT.module (compose_isModuleOperator hS.module hR.module) hT.defects
    (defects_compose x.cov hS.module hR.module hS.defects hR.defects)

theorem BanachCycle.square_of_negligible (x : BanachCycle.{w} α β L) {T : x.E.Operator}
    (h : Negligible x.cov (composeOperator T T - operatorId x.E)) (a : A) :
    composeOperator (composeOperator T T - operatorId x.E) (x.cov.sourceOperator a) ∈ x.E.compactOperators :=
  h.left a

def BanachCycle.perturbPath (x : BanachCycle.{w} α β L) (D : x.E.Operator) (hD : Negligible x.cov D)
    (hm : x.E.IsModuleOperator D) (hodd : composeOperator x.grading D = -composeOperator D x.grading) :
    x.OpPath where
  op := ⟨fun t => x.op + ((t : ℝ) : ℂ) • D,
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)⟩
  module _ := isModuleOperator_add x.op_module (isModuleOperator_smul _ hm)
  odd t := by
    change composeOperator x.grading (x.op + ((t : ℝ) : ℂ) • D) =
      -composeOperator (x.op + ((t : ℝ) : ℂ) • D) x.grading
    rw [compose_add_left, compose_add_right, compose_smul_left, compose_smul_right, x.op_odd, hodd, smul_neg,
      neg_add]
  commutator t a := by
    change commD x.cov (x.op + ((t : ℝ) : ℂ) • D) a ∈ _
    rw [commD_add, commD_smul]
    exact add_mem (x.defects.commutator a) (Submodule.smul_mem _ _ (hD.defects.commutator a))
  conj t g a := by
    change conjD x.cov (x.op + ((t : ℝ) : ℂ) • D) g a ∈ _
    rw [conjD_add, conjD_smul]
    exact add_mem (x.defects.localizedConjugate g a) (Submodule.smul_mem _ _ (hD.defects.localizedConjugate g a))
  conj_continuous a := by
    have hc : Continuous fun q : G × I => conjD x.cov x.op q.1 a + ((q.2 : ℝ) : ℂ) • conjD x.cov D q.1 a :=
      ((x.defects.continuous_localizedConjugate a).comp continuous_fst).add
        (((Complex.continuous_ofReal.comp continuous_subtype_val).comp continuous_snd).smul
          ((hD.defects.continuous_localizedConjugate a).comp continuous_fst))
    refine hc.congr fun q => ?_
    change _ = conjD x.cov (x.op + ((q.2 : ℝ) : ℂ) • D) q.1 a
    rw [conjD_add, conjD_smul]
  square t a := by
    have h : composeOperator (composeOperator (x.op + ((t : ℝ) : ℂ) • D) (x.op + ((t : ℝ) : ℂ) • D) -
        operatorId x.E) (x.cov.sourceOperator a) =
        composeOperator (composeOperator x.op x.op - operatorId x.E) (x.cov.sourceOperator a) +
          ((t : ℝ) : ℂ) • composeOperator x.op (composeOperator D (x.cov.sourceOperator a)) +
          ((t : ℝ) : ℂ) • (composeOperator (composeOperator D (x.cov.sourceOperator a)) x.op +
            composeOperator D (commD x.cov x.op a)) +
          (((t : ℝ) : ℂ) * ((t : ℝ) : ℂ)) • composeOperator D (composeOperator D (x.cov.sourceOperator a)) := by
      simp only [commD, compose_add_left, compose_add_right, compose_sub_left, compose_sub_right,
        compose_smul_left, compose_smul_right, compose_assoc]
      module
    change composeOperator (composeOperator (x.op + ((t : ℝ) : ℂ) • D) (x.op + ((t : ℝ) : ℂ) • D) -
      operatorId x.E) (x.cov.sourceOperator a) ∈ _
    rw [h]
    exact add_mem (add_mem (add_mem (x.square a)
      (Submodule.smul_mem _ _ (compose_compact_left x.op_module (hD.left a))))
      (Submodule.smul_mem _ _ (add_mem (compose_compact_right x.op_module (hD.left a))
        (compose_compact_left hm (x.defects.commutator a)))))
      (Submodule.smul_mem _ _ (compose_compact_left hm (hD.left a)))

theorem BanachCycle.toKK_withOp_of_negligible (x : BanachCycle.{w} α β L) {T : x.E.Operator}
    (hmod : x.E.IsModuleOperator T) (hodd : composeOperator x.grading T = -composeOperator T x.grading)
    (hdef : x.cov.HasCompactDefects T)
    (hsq : ∀ a, composeOperator (composeOperator T T - operatorId x.E) (x.cov.sourceOperator a) ∈
      x.E.compactOperators)
    (hN : Negligible x.cov (T - x.op)) :
    (x.withOp T hmod hodd hdef hsq).toKK = x.toKK := by
  have hodd' : composeOperator x.grading (T - x.op) = -composeOperator (T - x.op) x.grading := by
    rw [compose_sub_left, compose_sub_right, hodd, x.op_odd, neg_sub_neg, neg_sub]
  let p := x.perturbPath (T - x.op) hN (isModuleOperator_sub hmod x.op_module) hodd'
  have h0 : p.fiber 0 = x := x.withOp_eq (by
    change x.op + (((0 : I) : ℝ) : ℂ) • (T - x.op) = x.op
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul, add_zero]) _ _ _ _
  have h1 : p.fiber 1 = x.withOp T hmod hodd hdef hsq := x.withOp_congr (by
    change x.op + (((1 : I) : ℝ) : ℂ) • (T - x.op) = T
    rw [Set.Icc.coe_one, Complex.ofReal_one, one_smul, add_sub_cancel]) _ _ _ _ _ _ _ _
  rw [← h1, ← BanachCycle.toKK_eq_of_homotopy p.homotopy, h0]

variable [IsTopologicalGroup G]

structure BanachCycle.InE (x : BanachCycle.{w} α β L) (S T : x.E.Operator) : Prop where
  base : x.InD T
  unit : Negligible x.cov (composeOperator S T + composeOperator T S - operatorId x.E)

omit [IsTopologicalGroup G] in
theorem BanachCycle.InE.affine {x : BanachCycle.{w} α β L} {S T T' : x.E.Operator} (hT : x.InE S T)
    (hT' : x.InE S T') (c : ℂ) : x.InE S (T + c • (T' - T)) where
  base := hT.base.add ((hT'.base.sub hT.base).smul c)
  unit := by
    have h : composeOperator S (T + c • (T' - T)) + composeOperator (T + c • (T' - T)) S - operatorId x.E =
        (composeOperator S T + composeOperator T S - operatorId x.E) +
          c • ((composeOperator S T' + composeOperator T' S - operatorId x.E) -
            (composeOperator S T + composeOperator T S - operatorId x.E)) := by
      simp only [compose_add_left, compose_add_right, compose_sub_left, compose_sub_right, compose_smul_left,
        compose_smul_right]
      module
    rw [h]
    exact negligible_add x.cov hT.unit (negligible_smul x.cov c (negligible_sub x.cov hT'.unit hT.unit))

section Lemma141

variable {x : BanachCycle.{w} α β L} {S T : x.E.Operator}

theorem negligible_sandwich (hT : x.InD T) {N : x.E.Operator} (hN : Negligible x.cov N)
    (hNm : x.E.IsModuleOperator N) : Negligible x.cov (composeOperator T (composeOperator N T)) :=
  negligible_compose_right x.cov (compose_isModuleOperator hNm hT.module) hT.module
    (negligible_compose_left x.cov hNm hT.module hN hT.defects) hT.defects

theorem tst_unit (hS : x.InD S) (hSS : Negligible x.cov (composeOperator S S)) (hT : x.InE S T) :
    Negligible x.cov (composeOperator S (composeOperator T (composeOperator S T)) +
      composeOperator (composeOperator T (composeOperator S T)) S - operatorId x.E) := by
  set N := composeOperator S T + composeOperator T S - operatorId x.E with hNdef
  have hNm : x.E.IsModuleOperator N :=
    isModuleOperator_sub (isModuleOperator_add (compose_isModuleOperator hS.module hT.base.module)
      (compose_isModuleOperator hT.base.module hS.module)) (isModuleOperator_id x.E)
  have hSSm : x.E.IsModuleOperator (composeOperator S S) := compose_isModuleOperator hS.module hS.module
  have h : composeOperator S (composeOperator T (composeOperator S T)) +
      composeOperator (composeOperator T (composeOperator S T)) S - operatorId x.E =
      (composeOperator N (composeOperator S T) - composeOperator T (composeOperator (composeOperator S S) T)) +
        (composeOperator T (composeOperator N S) - composeOperator T (composeOperator T (composeOperator S S))) +
        N := by
    simp only [hNdef, compose_add_left, compose_add_right, compose_sub_left, compose_sub_right, compose_assoc,
      compose_id_left]
    abel
  rw [h]
  refine negligible_add x.cov (negligible_add x.cov (negligible_sub x.cov ?_ ?_) (negligible_sub x.cov ?_ ?_)) hT.unit
  · exact negligible_compose_left x.cov hNm (compose_isModuleOperator hS.module hT.base.module) hT.unit
      (defects_compose x.cov hS.module hT.base.module hS.defects hT.base.defects)
  · exact negligible_sandwich hT.base hSS hSSm
  · exact negligible_compose_right x.cov (compose_isModuleOperator hNm hS.module) hT.base.module
      (negligible_compose_left x.cov hNm hS.module hT.unit hS.defects) hT.base.defects
  · exact negligible_compose_right x.cov (compose_isModuleOperator hT.base.module hSSm) hT.base.module
      (negligible_compose_right x.cov hSSm hT.base.module hSS hT.base.defects) hT.base.defects

theorem tst_sq (hS : x.InD S) (hSS : Negligible x.cov (composeOperator S S)) (hT : x.InE S T) :
    Negligible x.cov (composeOperator (composeOperator T (composeOperator S T))
      (composeOperator T (composeOperator S T))) := by
  set N := composeOperator S T + composeOperator T S - operatorId x.E with hNdef
  have hNm : x.E.IsModuleOperator N :=
    isModuleOperator_sub (isModuleOperator_add (compose_isModuleOperator hS.module hT.base.module)
      (compose_isModuleOperator hT.base.module hS.module)) (isModuleOperator_id x.E)
  have hTm := hT.base.module
  have hTd := hT.base.defects
  have hSTm : x.E.IsModuleOperator (composeOperator S T) := compose_isModuleOperator hS.module hTm
  have hSTd : x.cov.HasCompactDefects (composeOperator S T) :=
    defects_compose x.cov hS.module hTm hS.defects hTd
  have hTSTm : x.E.IsModuleOperator (composeOperator T (composeOperator S T)) := compose_isModuleOperator hTm hSTm
  have hTSTd : x.cov.HasCompactDefects (composeOperator T (composeOperator S T)) :=
    defects_compose x.cov hTm hSTm hTd hSTd
  have hSSm : x.E.IsModuleOperator (composeOperator S S) := compose_isModuleOperator hS.module hS.module
  have h : composeOperator (composeOperator T (composeOperator S T)) (composeOperator T (composeOperator S T)) =
      composeOperator T (composeOperator N (composeOperator T (composeOperator S T))) -
        composeOperator T (composeOperator T (composeOperator N (composeOperator S T))) +
        composeOperator T (composeOperator T (composeOperator T (composeOperator (composeOperator S S) T))) := by
    simp only [hNdef, compose_add_left, compose_add_right, compose_sub_left, compose_sub_right, compose_assoc,
      compose_id_left]
    abel
  rw [h]
  have h₁ : Negligible x.cov (composeOperator N (composeOperator T (composeOperator S T))) :=
    negligible_compose_left x.cov hNm hTSTm hT.unit hTSTd
  have h₂ : Negligible x.cov (composeOperator N (composeOperator S T)) :=
    negligible_compose_left x.cov hNm hSTm hT.unit hSTd
  have h₂' : Negligible x.cov (composeOperator T (composeOperator N (composeOperator S T))) :=
    negligible_compose_right x.cov (compose_isModuleOperator hNm hSTm) hTm h₂ hTd
  have h₃ : Negligible x.cov (composeOperator (composeOperator S S) T) :=
    negligible_compose_left x.cov hSSm hTm hSS hTd
  have h₃' : Negligible x.cov (composeOperator T (composeOperator (composeOperator S S) T)) :=
    negligible_compose_right x.cov (compose_isModuleOperator hSSm hTm) hTm h₃ hTd
  have h₃'' : Negligible x.cov (composeOperator T (composeOperator T (composeOperator (composeOperator S S) T))) :=
    negligible_compose_right x.cov (compose_isModuleOperator hTm (compose_isModuleOperator hSSm hTm)) hTm h₃' hTd
  refine negligible_add x.cov (negligible_sub x.cov ?_ ?_) ?_
  · exact negligible_compose_right x.cov (compose_isModuleOperator hNm hTSTm) hTm h₁ hTd
  · exact negligible_compose_right x.cov (compose_isModuleOperator hTm (compose_isModuleOperator hNm hSTm)) hTm
      h₂' hTd
  · exact negligible_compose_right x.cov
      (compose_isModuleOperator hTm (compose_isModuleOperator hTm (compose_isModuleOperator hSSm hTm))) hTm h₃'' hTd

theorem BanachCycle.InE.tst (hS : x.InD S) (hSS : Negligible x.cov (composeOperator S S)) (hT : x.InE S T) :
    x.InE S (composeOperator T (composeOperator S T)) where
  base := hT.base.triple hS hT.base
  unit := tst_unit hS hSS hT

omit [IsTopologicalGroup G] in
theorem square_negligible (hSS : Negligible x.cov (composeOperator S S)) (hT : x.InE S T)
    (hTT : Negligible x.cov (composeOperator T T)) :
    Negligible x.cov (composeOperator (S + T) (S + T) - operatorId x.E) := by
  have h : composeOperator (S + T) (S + T) - operatorId x.E = composeOperator S S + composeOperator T T +
      (composeOperator S T + composeOperator T S - operatorId x.E) := by
    simp only [compose_add_left, compose_add_right]
    abel
  rw [h]
  exact negligible_add x.cov (negligible_add x.cov hSS hTT) hT.unit

def BanachCycle.ofE (x : BanachCycle.{w} α β L) (S T : x.E.Operator) (hS : x.InD S)
    (hSS : Negligible x.cov (composeOperator S S)) (hT : x.InE S T) (hTT : Negligible x.cov (composeOperator T T)) :
    BanachCycle.{w} α β L :=
  x.withOp (S + T) (hS.add hT.base).module (hS.add hT.base).odd (hS.add hT.base).defects
    (square_negligible hSS hT hTT).left

theorem BanachCycle.toKK_ofE_tst (hS : x.InD S) (hSS : Negligible x.cov (composeOperator S S)) (hT : x.InE S T)
    (hTT : Negligible x.cov (composeOperator T T)) :
    (x.ofE S T hS hSS hT hTT).toKK =
      (x.ofE S (composeOperator T (composeOperator S T)) hS hSS (hT.tst hS hSS) (tst_sq hS hSS hT)).toKK := by
  set N := composeOperator S T + composeOperator T S - operatorId x.E with hNdef
  have hNm : x.E.IsModuleOperator N :=
    isModuleOperator_sub (isModuleOperator_add (compose_isModuleOperator hS.module hT.base.module)
      (compose_isModuleOperator hT.base.module hS.module)) (isModuleOperator_id x.E)
  have hD : Negligible x.cov ((S + T) - (S + composeOperator T (composeOperator S T))) := by
    have h : (S + T) - (S + composeOperator T (composeOperator S T)) =
        composeOperator (composeOperator T T) S - composeOperator T N := by
      simp only [hNdef, compose_add_right, compose_sub_right, compose_assoc, compose_id_right]
      abel
    rw [h]
    exact negligible_sub x.cov
      (negligible_compose_left x.cov (compose_isModuleOperator hT.base.module hT.base.module) hS.module hTT
        hS.defects)
      (negligible_compose_right x.cov hNm hT.base.module hT.unit hT.base.defects)
  exact BanachCycle.toKK_withOp_of_negligible
    (x.ofE S (composeOperator T (composeOperator S T)) hS hSS (hT.tst hS hSS) (tst_sq hS hSS hT))
    (T := S + T) (hS.add hT.base).module (hS.add hT.base).odd (hS.add hT.base).defects
    (square_negligible hSS hT hTT).left hD

omit [IsTopologicalGroup G] in
theorem compose_affine (S T D : x.E.Operator) (c : ℂ) :
    composeOperator (T + c • D) (composeOperator S (T + c • D)) =
      composeOperator T (composeOperator S T) +
        c • (composeOperator T (composeOperator S D) + composeOperator D (composeOperator S T)) +
        (c * c) • composeOperator D (composeOperator S D) := by
  simp only [compose_add_left, compose_add_right, compose_smul_left, compose_smul_right]
  module

def BanachCycle.esPath (x : BanachCycle.{w} α β L) (S T T' : x.E.Operator) (hS : x.InD S)
    (hSS : Negligible x.cov (composeOperator S S)) (hT : x.InE S T) (hT' : x.InE S T') : x.OpPath where
  op := ⟨fun u => S + composeOperator (T + ((u : ℝ) : ℂ) • (T' - T)) (composeOperator S (T + ((u : ℝ) : ℂ) • (T' - T))),
    by
      have hc : Continuous fun u : I => T + ((u : ℝ) : ℂ) • (T' - T) :=
        continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
      exact continuous_const.add (continuous_compose hc (continuous_compose continuous_const hc))⟩
  module u := (hS.add ((hT.affine hT' _).tst hS hSS).base).module
  odd u := (hS.add ((hT.affine hT' _).tst hS hSS).base).odd
  commutator u a := (hS.add ((hT.affine hT' _).tst hS hSS).base).defects.commutator a
  conj u g a := (hS.add ((hT.affine hT' _).tst hS hSS).base).defects.localizedConjugate g a
  conj_continuous a := by
    have hD := hT'.base.sub hT.base
    have h₁ := (hS.add (hT.base.triple hS hT.base)).defects.continuous_localizedConjugate a
    have h₂ := ((hT.base.triple hS hD).add (hD.triple hS hT.base)).defects.continuous_localizedConjugate a
    have h₃ := (hD.triple hS hD).defects.continuous_localizedConjugate a
    have hr : Continuous fun q : G × I => ((q.2 : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).comp continuous_snd
    have hc : Continuous fun q : G × I =>
        conjD x.cov (S + composeOperator T (composeOperator S T)) q.1 a +
          ((q.2 : ℝ) : ℂ) • conjD x.cov (composeOperator T (composeOperator S (T' - T)) +
            composeOperator (T' - T) (composeOperator S T)) q.1 a +
          (((q.2 : ℝ) : ℂ) * ((q.2 : ℝ) : ℂ)) • conjD x.cov (composeOperator (T' - T) (composeOperator S (T' - T))) q.1 a :=
      ((h₁.comp continuous_fst).add (hr.smul (h₂.comp continuous_fst))).add
        ((hr.mul hr).smul (h₃.comp continuous_fst))
    refine hc.congr fun q => ?_
    change _ = conjD x.cov (S + composeOperator (T + ((q.2 : ℝ) : ℂ) • (T' - T))
      (composeOperator S (T + ((q.2 : ℝ) : ℂ) • (T' - T)))) q.1 a
    rw [compose_affine, ← add_assoc, ← add_assoc]
    simp only [conjD_add, conjD_smul]
  square u a := (square_negligible hSS ((hT.affine hT' _).tst hS hSS)
    (tst_sq hS hSS (hT.affine hT' _))).left a

theorem BanachCycle.toKK_ofE_tst_eq (hS : x.InD S) (hSS : Negligible x.cov (composeOperator S S))
    {T' : x.E.Operator} (hT : x.InE S T) (hT' : x.InE S T') :
    (x.ofE S (composeOperator T (composeOperator S T)) hS hSS (hT.tst hS hSS) (tst_sq hS hSS hT)).toKK =
      (x.ofE S (composeOperator T' (composeOperator S T')) hS hSS (hT'.tst hS hSS) (tst_sq hS hSS hT')).toKK := by
  let p := x.esPath S T T' hS hSS hT hT'
  have h0 : p.fiber 0 = x.ofE S (composeOperator T (composeOperator S T)) hS hSS (hT.tst hS hSS)
      (tst_sq hS hSS hT) := x.withOp_congr (by
    change S + composeOperator (T + (((0 : I) : ℝ) : ℂ) • (T' - T))
      (composeOperator S (T + (((0 : I) : ℝ) : ℂ) • (T' - T))) = S + composeOperator T (composeOperator S T)
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul, add_zero]) _ _ _ _ _ _ _ _
  have h1 : p.fiber 1 = x.ofE S (composeOperator T' (composeOperator S T')) hS hSS (hT'.tst hS hSS)
      (tst_sq hS hSS hT') := x.withOp_congr (by
    change S + composeOperator (T + (((1 : I) : ℝ) : ℂ) • (T' - T))
      (composeOperator S (T + (((1 : I) : ℝ) : ℂ) • (T' - T))) = S + composeOperator T' (composeOperator S T')
    rw [Set.Icc.coe_one, Complex.ofReal_one, one_smul, add_sub_cancel]) _ _ _ _ _ _ _ _
  rw [← h0, ← h1]
  exact BanachCycle.toKK_eq_of_homotopy p.homotopy

end Lemma141

end Cycles

end Bost.Lafforgue
