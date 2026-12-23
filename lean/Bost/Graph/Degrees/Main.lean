module

public import Bost.Graph.Degrees.Classes
public import Bost.Graph.Degrees.Coefficients

@[expose] public section

noncomputable section
open scoped ZeroAtInfty Classical unitInterval Topology.Homotopy Bost.LocallyCompact.HaarCrossedProduct
open MeasureTheory MeasureTheory.Measure Topology Bost.Analytic Bost.LocallyCompact
  Bost.LocallyCompact.HaarCrossedProduct Bost.KTheory Bost.TopK Bost.Spec Bost.Telescope Bost.Finite
open Bost.Period (changeAxes preservesHomotopy)

namespace Bost.Graph.Degrees

universe u w


section Axes

def axisEquiv {M : Type} [Fintype M] {j : ℤ} {a : ℕ} (h : Fintype.card M = axisSize ℂ j a) :
    M ≃ axis ℂ j a :=
  (Fintype.equivFin M).trans ((finCongr h).trans (axisEnum ℂ j a).symm)

theorem card_bott : Fintype.card (B ℂ) = bdim ℂ := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]

theorem axisSize_neg (n : ℕ) : axisSize ℂ (-(n : ℤ)) 0 = n := by
  show (-(n : ℤ) + ((bdim ℂ : ℕ) : ℤ) * |-(n : ℤ)|).toNat = n
  rw [show bdim ℂ = 2 from rfl, abs_neg, Nat.abs_cast]
  omega

theorem card_axis (n : ℕ) :
    Fintype.card ((Fin n ⊕ B ℂ) ⊕ B ℂ) = axisSize ℂ (-(n : ℤ)) (1 + 1) := by
  show _ = axisSize ℂ (-(n : ℤ)) 0 + bdim ℂ + bdim ℂ
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_bott, axisSize_neg]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type}

theorem classAt_changeAxes_eq_zero {j₁ j₂ : ℤ} {a₁ a₂ : ℕ} (X : Cubes R ι M)
    (e₁ : M ≃ axis ℂ j₁ (a₁ + 1)) (e₂ : M ≃ axis ℂ j₂ (a₂ + 1))
    (h : classAt a₁ (changeAxes e₁ X) = 0) : classAt a₂ (changeAxes e₂ X) = 0 := by
  have hs := shift_loop (e₁.symm.trans e₂) (changeAxes e₁ X)
  rw [h, map_zero, TopK.changeAxes_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm,
    Equiv.refl_trans] at hs
  exact hs.symm

omit [NormedAlgebra ℂ R] in
theorem expands_changeAxes {κ N : Type} [Fintype κ] [DecidableEq κ] {X : Cubes R ι N}
    {Y : Cubes R κ N} (h : Cubes.Expands X Y) (e : N ≃ M) :
    Cubes.Expands (changeAxes e X) (changeAxes e Y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, rfl⟩

end Axes

section Step

variable {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L] [IsScalarTower ℂ L L]
  [SMulCommClass ℂ L L] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ev_changeAxes (n : ℕ) {N M : Type} (e : N ≃ M)
    (p : Cubes (BanachUnitization ℂ C₀(cubeInterior (Fin n), L)) ι N)
    (hp : IsNormalized (scalarQuotient ℂ («I» := C₀(cubeInterior (Fin n), L))) p)
    (hp' : IsNormalized (scalarQuotient ℂ («I» := C₀(cubeInterior (Fin n), L))) (changeAxes e p)) :
    ev n (changeAxes e p) hp' = changeAxes (Equiv.sumCongr (Equiv.refl (Fin n)) e) (ev n p hp) :=
  GenLoop.ext _ _ fun _ => rfl

theorem susp_step {n : ℕ} (p : Cubes (BanachUnitization ℂ L) ι (Fin 1 ⊕ Fin n))
    (hp : IsNormalized (scalarQuotient ℂ («I» := L)) p)
    (h : ∀ (j : ℤ) (a : ℕ) (e : (Fin n ⊕ B ℂ) ⊕ B ℂ ≃ axis ℂ j (a + 1)),
      classAt a (changeAxes e (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) (asm 1 p hp)))) = 0) :
    ∃ (k : ℤ) (b : ℕ) (Ξ : ((Fin 1 ⊕ Fin n) ⊕ B ℂ) ⊕ B ℂ ≃ axis ℂ k (b + 1)),
      classAt b (changeAxes Ξ (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) p))) = 0 := by
  let E' : (Fin n ⊕ B ℂ) ⊕ B ℂ ≃ axis ℂ (-(n : ℤ)) (1 + 1) := axisEquiv (card_axis n)
  have hr := asm_normalized 1 p hp
  have hr1 := normalized_susp (𝕜 := ℂ) _ hr
  have hr2 := normalized_susp (𝕜 := ℂ) _ hr1
  have hp' := KTheory.normalized_changeAxes _ E' hr2
  obtain ⟨b, hb⟩ := suspS_exists (𝕜 := ℂ) (j := -(n : ℤ)) 1 (le_refl 1)
  have hk := suspensionK_apply 1 (-(n : ℤ)) hb le_rfl _ hp' 0 (h _ 1 E')
  rw [map_zero, ZeroMemClass.coe_zero, ev_changeAxes 1 E' _ hr2 hp', ev_susp 1 _ hr1, ev_susp 1 _ hr,
    ev_asm, ← TopK.changeAxes_susp, TopK.changeAxes_trans, TopK.changeAxes_trans,
    TopK.changeAxes_trans] at hk
  exact ⟨_, b, _, hk.symm⟩

end Step

section Vanish

variable {L D F : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L] [IsScalarTower ℂ L L]
  [SMulCommClass ℂ L L] [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
  [SMulCommClass ℂ D D] [NonUnitalNormedRing F] [NormedSpace ℂ F] [IsScalarTower ℂ F F]
  [SMulCommClass ℂ F F]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

def SplitVanish (q : R →A[ℂ] ℂ) (n : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : Cubes R ι (Fin n)),
      IsNormalized q p →
      ∀ (j : ℤ) (a : ℕ) (e : (Fin n ⊕ B ℂ) ⊕ B ℂ ≃ axis ℂ j (a + 1)),
        classAt a (changeAxes e (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) p))) = 0

abbrev VanishAt (L : Type*) [NonUnitalNormedRing L] [NormedSpace ℂ L] [IsScalarTower ℂ L L]
    [SMulCommClass ℂ L L] (n : ℕ) : Prop := SplitVanish (scalarQuotient ℂ («I» := L)) n

local instance instDecNext (ι : Type) [DecidableEq ι] : DecidableEq (Next ℂ ι) :=
  inferInstanceAs (DecidableEq ((ι ⊕ ι) × Fin 2 × Fin (BottData.c ℂ)))

theorem lift_vanishing {n : ℕ} [CompleteSpace D] [CompleteSpace F]
    (f : BanachUnitization ℂ D →A[ℂ] BanachUnitization ℂ F) (hf : HasRelativeProjectionLifts f)
    (Φ : BanachUnitization ℂ F →A[ℂ] BanachUnitization ℂ L)
    (Ψ : BanachUnitization ℂ L →A[ℂ] BanachUnitization ℂ F)
    (hinv : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : Cubes (BanachUnitization ℂ L) ι (Fin n)), onCubes Φ (onCubes Ψ p) = p)
    (hsq : (scalarQuotient ℂ («I» := L)).comp (Φ.comp f) = scalarQuotient ℂ («I» := D))
    (hV : VanishAt D n) : VanishAt L n := by
  intro ι _ _ r hr j a e
  obtain ⟨q₁, hq₁⟩ := exists_relativeCubesLift f hf
    (onCubes Ψ r)
  have hback : GenLoop.Homotopic r (onCubes (Φ.comp f) q₁) := by
    have h : GenLoop.Homotopic (onCubes Φ (onCubes Ψ r)) (onCubes Φ (onCubes f q₁)) :=
      post_congr _ _ _ hq₁
    rw [hinv] at h
    exact h
  have hsc : GenLoop.Homotopic
      (onCubes (scalarQuotient ℂ («I» := D)) q₁)
      GenLoop.const := by
    have h2 : GenLoop.Homotopic
        (onCubes (scalarQuotient ℂ («I» := L))
          (onCubes (Φ.comp f) q₁))
        (onCubes (scalarQuotient ℂ («I» := L)) r) :=
      post_congr _ _ _ hback.symm
    rw [onCubes_eq_const_of_normalized _ hr] at h2
    rw [← hsq]
    exact h2
  have hV₁ := hV _ (normalizeCube_normalized _ (scalarSection ℂ) (scalarQuotient_section ℂ) q₁) j a e
  have hq₁z : classAt a (changeAxes e (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) q₁))) = 0 := by
    have hE := (Cubes.Expands.right_block (κ := ι) q₁).suspend (𝕜 := ℂ)
    have hR := classAt_expand (ι := Next ℂ (Next ℂ ι)) (κ := Next ℂ (Next ℂ (ι ⊕ ι))) a (expands_changeAxes (ι := Next ℂ (Next ℂ ι)) (κ := Next ℂ (Next ℂ (ι ⊕ ι))) (hE.suspend (𝕜 := ℂ)) e)
    have hH := normalizeCube_hom_right _ (scalarSection ℂ) (scalarQuotient_section ℂ) q₁ hsc
    have hN := classAt_hom (ι := Next ℂ (Next ℂ (ι ⊕ ι))) a (preservesHomotopy e (Cubes.susp_hom (𝕜 := ℂ)
      (Cubes.susp_hom (𝕜 := ℂ) hH)))
    exact hR.trans (hN.symm.trans hV₁)
  have hmap := map_classAt (Φ.comp f) a (changeAxes e (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) q₁)))
  have hcomm : onCubes (Φ.comp f) (changeAxes e (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) q₁))) =
      changeAxes e (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) (onCubes (Φ.comp f) q₁))) := by
    change changeAxes e (onCubes (Φ.comp f) (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) q₁))) = _
    rw [onCubes_susp, onCubes_susp]
  rw [hq₁z, map_zero, hcomm, classAt_hom a (preservesHomotopy e (Cubes.susp_hom (𝕜 := ℂ)
    (Cubes.susp_hom (𝕜 := ℂ) hback.symm)))] at hmap
  exact hmap.symm

theorem vanishAt_zero (q : R →A[ℂ] ℂ) (s : ℂ →A[ℂ] R) (hs : q.comp s = ContinuousAlgHom.id ℂ ℂ)
    (hI : ∀ {m : ℕ} (p : Matrix (Fin m) (Fin m) R) (hp : p * p = p),
      ∃ y : TopK.K ℂ ℂ 0, TopK.map s 0 y = Statement.idempotentClass ℂ p hp) :
    SplitVanish q 0 := by
  intro ι _ _ p hp j a e
  let P : Proj R ι := p (fun i => Fin.elim0 i)
  have hz : projClass ℂ P = 0 :=
    projClass_eq_zero q s hs
      (fun _ Q hQ => AddMonoidHom.mem_range.mpr (hI Q hQ)) P (hp (fun i => Fin.elim0 i))
  let hf : Fin 0 ≃ axis ℂ 0 0 := Equiv.refl _
  let E₁ : Fin 0 ⊕ B ℂ ≃ axis ℂ 0 (0 + 1) := Equiv.sumCongr hf (Equiv.refl _)
  have hc : changeAxes hf p = constCube ℂ P :=
    GenLoop.ext _ _ fun y => show p (fun m => y (hf m)) = p (fun i => Fin.elim0 i) from
      congrArg p (Subsingleton.elim _ _)
  have h0 : classAt (j := 0) 0 (changeAxes E₁ (Cubes.susp (𝕜 := ℂ) p)) = 0 := by
    change classAt (j := 0) 0 (Cubes.susp (𝕜 := ℂ) (changeAxes hf p)) = 0
    rw [hc]
    exact hz
  have h1 : classAt (j := 0) 1 (changeAxes (Equiv.sumCongr E₁ (Equiv.refl (B ℂ)) :
      (Fin 0 ⊕ B ℂ) ⊕ B ℂ ≃ axis ℂ 0 (1 + 1)) (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) p))) = 0 := by
    change classAt (j := 0) (0 + 1) (Cubes.susp (𝕜 := ℂ) (changeAxes E₁ (Cubes.susp (𝕜 := ℂ) p))) = 0
    rw [classAt_susp]
    exact h0
  exact classAt_changeAxes_eq_zero _ _ e h1

theorem vanishAt_succ {n : ℕ} (ih : VanishAt C₀(cubeInterior (Fin 1), L) n) :
    VanishAt L (n + 1) := by
  intro ι _ _ p hp j a e
  let perm : Fin (n + 1) ≃ Fin 1 ⊕ Fin n := (finCongr (Nat.add_comm n 1)).trans finSumFinEquiv.symm
  have hq : IsNormalized (scalarQuotient ℂ («I» := L)) (changeAxes perm p) :=
    KTheory.normalized_changeAxes _ perm hp
  obtain ⟨k, b, Ξ, hΞ⟩ := susp_step (changeAxes perm p) hq
    (ih _
      (asm_normalized 1 (changeAxes perm p) hq))
  have h : classAt b (changeAxes ((Equiv.sumCongr (Equiv.sumCongr perm (Equiv.refl (B ℂ)))
      (Equiv.refl (B ℂ))).trans Ξ) (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) p))) = 0 := hΞ
  exact classAt_changeAxes_eq_zero _ _ e h

theorem vanishAt_all (q : R →A[ℂ] ℂ) (s : ℂ →A[ℂ] R) (hs : q.comp s = ContinuousAlgHom.id ℂ ℂ) (hv : ∀ n, SplitVanish q n) (j : ℤ) :
    Subsingleton (RelativeK q j) := by
  have hzero (x : RelativeK q j) : x = 0 := by
    have hx : TopK.map q j x.val = 0 :=
      AddMonoidHom.mem_ker.mp x.property
    obtain ⟨b, p, hp, hpx⟩ := relativeK_normalized_family q
      s hs x.val hx
    let τ : Fin (Fintype.card (axis ℂ j (b + 1))) ≃ axis ℂ j (b + 1) := (Fintype.equivFin _).symm
    have hp₀ := KTheory.normalized_changeAxes _ τ.symm hp
    have h0 := hv _ _ hp₀ j (b + 2)
      (Equiv.sumCongr (Equiv.sumCongr τ (Equiv.refl (B ℂ))) (Equiv.refl (B ℂ)))
    have hpp : changeAxes τ (changeAxes τ.symm p) = p := by
      rw [TopK.changeAxes_trans, Equiv.symm_trans_self, TopK.changeAxes_refl]
    have h1 : classAt (j := j) (b + 1 + 1) (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ)
        (changeAxes τ (changeAxes τ.symm p)))) = 0 := h0
    rw [hpp] at h1
    have h2 := classAt_susp (𝕜 := ℂ) (j := j) (b + 1) (Cubes.susp (𝕜 := ℂ) p)
    have h3 := classAt_susp (𝕜 := ℂ) (j := j) b p
    have h4 := classAt_family b p
    exact Subtype.ext ((h2.trans (h3.trans (h4.trans hpx))).symm.trans h1)
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end Vanish

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

attribute [local irreducible] HomotopyGroup.commGroup in
theorem lift_step (n : ℕ) (h : VanishAt (HaarCrossedProduct (suspensionAction α) μ) n) :
    VanishAt (HaarCrossedProduct α μ) (n + 1) := by
  let f := unitizedComparisonContinuous (haarSuspensionComparison α μ)
    (continuous_haarSuspensionComparison α μ)
  have hf : HasRelativeProjectionLifts f := haarSuspension_hasRelativeProjectionLifts (𝕜 := ℂ) α μ
  have hsq : (scalarQuotient ℂ («I» := C₀(cubeInterior (Fin 1), HaarCrossedProduct α μ))).comp
      (cellUnitized.comp f) = scalarQuotient ℂ («I» := HaarCrossedProduct (suspensionAction α) μ) :=
    ContinuousAlgHom.ext fun x =>
      (scalarQuotient_cellUnitized (f x)).trans
        (scalarQuotient_continuousComparison (haarSuspensionComparison α μ)
          (continuous_haarSuspensionComparison α μ) x)
  have hl := @lift_vanishing C₀(cubeInterior (Fin 1), HaarCrossedProduct α μ)
    (HaarCrossedProduct (suspensionAction α) μ)
    ↥(suspensionSections (𝕜 := ℂ) (A := HaarCrossedProduct α μ)) _ _ _ _ _ _ _ _ _ _ _ _ n _ _ f
  have hs := vanishAt_succ (L := HaarCrossedProduct α μ) (n := n)
  exact @hs (@hl hf (cellUnitized (E := HaarCrossedProduct α μ))
    (cellUnitizedInv (E := HaarCrossedProduct α μ)) (fun p => onCubes_cellUnitized_inv p) hsq h)

end Lift

def Vanishes (n : ℕ) : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {A : Type w} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] [α.StronglyContinuous],
    ComponentCompactlyGenerated G → AlmostConnectedVanishing μ α →
    VanishAt (HaarCrossedProduct α μ) n

attribute [local irreducible] HomotopyGroup.commGroup in
theorem vanishes_zero (hI : IdempotentReduction.{u, w}) : Vanishes.{u, w} 0 := by
  intro G _ _ _ _ _ _ _ _ μ _ A _ _ α _ _ hG hV
  have hz := vanishAt_zero (scalarQuotient ℂ («I» := HaarCrossedProduct α μ))
    (scalarSection ℂ) (scalarQuotient_section ℂ)
  have h0 := @hI G _ _ _ _ _ _ _ _ μ _ A _ _ α _ _ hG hV
  exact @hz h0

attribute [local irreducible] HomotopyGroup.commGroup in
theorem vanishes_succ (n : ℕ) (ih : Vanishes.{u, w} n) : Vanishes.{u, w} (n + 1) := by
  intro G _ _ _ _ _ _ _ _ μ _ A _ _ α _ _ hG hV
  have hVS : AlmostConnectedVanishing μ (suspensionAction α) := by
    intro H hH k
    have h1 := suspension_subsingleton (Statement.subgroupAction α H) (Statement.subgroupMeasure μ H) k
    have h2 := hV H hH (k + ((1 : ℕ) : ℤ))
    exact h1 h2.subsingletonK
  have hl := lift_step α μ n
  have hi := @ih G _ _ _ _ _ _ _ _ μ _ _ _ _ (suspensionAction α) _ _ hG hVS
  exact @hl hi

theorem vanishes (hI : IdempotentReduction.{u, w}) (n : ℕ) : Vanishes.{u, w} n := by
  induction n with
  | zero => exact vanishes_zero hI
  | succ n ih => exact vanishes_succ n ih

attribute [local irreducible] HomotopyGroup.commGroup in
theorem compactlyGeneratedOpen_of_idempotentReduction (hI : IdempotentReduction.{u, w}) :
    CompactlyGeneratedOpen.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ A _ _ α _ _ hG hV j
  have hv (n : ℕ) := @vanishes hI n G _ _ _ _ _ _ _ _ μ _ A _ _ α _ _ hG hV
  have hb := vanishAt_all (scalarQuotient ℂ («I» := HaarCrossedProduct α μ))
    (scalarSection ℂ) (scalarQuotient_section ℂ)
  exact hb hv j

end Bost.Graph.Degrees
