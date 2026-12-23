module

public import Bost.Analytic.CrossedInvolution
public import Bost.LocallyCompact.HaarConvolution
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace Bost.IsometricAction

variable {𝕜 G H A : Type*} [RCLike 𝕜] [Group G] [Group H] [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] {L : Subgroup G}

def comap (β : IsometricAction 𝕜 L A) (ρ : H →* G) : IsometricAction 𝕜 (L.comap ρ) A where
  toMonoidHom := β.toMonoidHom.comp (ρ.subgroupComap L)
  norm_toMonoidHom k a := β.norm_apply (ρ.subgroupComap L k) a
  smul_toMonoidHom k c a := β.map_smul (ρ.subgroupComap L k) c a

@[simp] theorem comap_apply (β : IsometricAction 𝕜 L A) (ρ : H →* G) (k : L.comap ρ) (a : A) :
    β.comap ρ k a = β (ρ.subgroupComap L k) a := rfl

instance [StarRing A] [CStarRing A] (β : IsometricAction 𝕜 L A) [β.PreservesStar]
    (ρ : H →* G) : (β.comap ρ).PreservesStar where
  map_star k a := PreservesStar.map_star (α := β) (ρ.subgroupComap L k) a

theorem comap_stronglyContinuous [TopologicalSpace G] [TopologicalSpace H]
    (β : IsometricAction 𝕜 L A) [β.StronglyContinuous] {ρ : H →* G} (hρ : Continuous ρ) :
    (β.comap ρ).StronglyContinuous where
  continuous_orbit a := (StronglyContinuous.continuous_orbit (α := β) a).comp
    (show Continuous fun k : L.comap ρ => ρ.subgroupComap L k from
      (hρ.comp continuous_subtype_val).subtype_mk _)

end Bost.IsometricAction

namespace Bost.Lafforgue.Dirac

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (L : Subgroup G)

theorem exists_isCompact_image_superset {K : Set (G ⧸ L)} (hK : IsCompact K) :
    ∃ K' : Set G, IsCompact K' ∧ K ⊆ ((↑) : G → G ⧸ L) '' K' := by
  obtain ⟨V, hVc, hV1⟩ := exists_compact_mem_nhds (1 : G)
  have hcover : K ⊆ ⋃ g : G, ((↑) : G → G ⧸ L) '' ((g * ·) '' interior V) := by
    intro x _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact mem_iUnion.2 ⟨g, g, ⟨1, mem_interior_iff_mem_nhds.2 hV1, mul_one g⟩, rfl⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _
    (fun g => QuotientGroup.isOpenMap_coe _ ((isOpenMap_mul_left g) _ isOpen_interior)) hcover
  refine ⟨⋃ g ∈ t, (g * ·) '' V,
    t.isCompact_biUnion fun g _ => hVc.image (continuous_const_mul g), ?_⟩
  intro x hx
  obtain ⟨g, hg, hx'⟩ := mem_iUnion₂.1 (ht hx)
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx'
  exact ⟨g * z, mem_iUnion₂.2 ⟨g, hg, z, interior_subset hz, rfl⟩, rfl⟩

end Lift

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (L : Subgroup G)

def VanishesModulo (φ : G → ℝ) : Prop :=
  ∀ ε > 0, ∃ K : Set (G ⧸ L), IsCompact K ∧ ∀ g : G, (g : G ⧸ L) ∉ K → φ g < ε

namespace VanishesModulo

variable {L}

omit [IsTopologicalGroup G] in
omit [IsTopologicalGroup G] in
theorem zero : VanishesModulo L fun _ => 0 :=
  fun _ hε => ⟨∅, isCompact_empty, fun _ _ => hε⟩

omit [IsTopologicalGroup G] in
theorem mono {φ ψ : G → ℝ} (hψ : VanishesModulo L ψ) (h : ∀ g, φ g ≤ ψ g) :
    VanishesModulo L φ := fun ε hε => by
  obtain ⟨K, hK, hKε⟩ := hψ ε hε
  exact ⟨K, hK, fun g hg => (h g).trans_lt (hKε g hg)⟩

omit [IsTopologicalGroup G] in
theorem add {φ ψ : G → ℝ} (hφ : VanishesModulo L φ) (hψ : VanishesModulo L ψ) :
    VanishesModulo L fun g => φ g + ψ g := fun ε hε => by
  obtain ⟨K₁, hK₁, h₁⟩ := hφ (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂, h₂⟩ := hψ (ε / 2) (half_pos hε)
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun g hg => ?_⟩
  rw [mem_union, not_or] at hg
  linarith [h₁ g hg.1, h₂ g hg.2]

omit [IsTopologicalGroup G] in
theorem const_mul {φ : G → ℝ} (hφ : VanishesModulo L φ) (c : ℝ) (hc : 0 ≤ c)
    (_hφ0 : ∀ g, 0 ≤ φ g) : VanishesModulo L fun g => c * φ g := fun ε hε => by
  obtain ⟨K, hK, hKε⟩ := hφ (ε / (c + 1)) (div_pos hε (by linarith))
  refine ⟨K, hK, fun g hg => ?_⟩
  have h1 := hKε g hg
  calc c * φ g ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left h1.le hc
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

end VanishesModulo

variable {𝕜 C : Type*} [RCLike 𝕜] [NonUnitalNormedRing C] [NormedSpace 𝕜 C]
  [StarRing C] [CStarRing C] (β : IsometricAction 𝕜 L C) [β.PreservesStar]

def inducedSubalgebra : NonUnitalStarSubalgebra 𝕜 (G →ᵇ C) where
  carrier := {f | (∀ (g : G) (l : L), f (g * l) = β l⁻¹ (f g)) ∧
    VanishesModulo L fun g => ‖f g‖}
  add_mem' {f h} hf hh := by
    refine ⟨fun g l => ?_, (hf.2.add hh.2).mono fun g => norm_add_le _ _⟩
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, hf.1 g l, hh.1 g l, map_add]
  zero_mem' := ⟨fun g l => by simp, VanishesModulo.zero.mono fun g => by simp⟩
  mul_mem' {f h} hf hh := by
    refine ⟨fun g l => ?_, (hh.2.const_mul ‖f‖ (norm_nonneg _) fun _ => norm_nonneg _).mono
      fun g => ?_⟩
    · simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, hf.1 g l, hh.1 g l, map_mul]
    · simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm g) (norm_nonneg _))
  smul_mem' c {f} hf := by
    refine ⟨fun g l => ?_, (hf.2.const_mul ‖c‖ (norm_nonneg _) fun _ => norm_nonneg _).mono
      fun g => ?_⟩
    · simp only [BoundedContinuousFunction.coe_smul, hf.1 g l,
        IsometricAction.map_smul]
    · simp only [BoundedContinuousFunction.coe_smul, norm_smul, le_refl]
  star_mem' {f} hf := by
    refine ⟨fun g l => ?_, hf.2.mono fun g => ?_⟩
    · simp only [BoundedContinuousFunction.star_apply, hf.1 g l,
        IsometricAction.PreservesStar.map_star]
    · simp only [BoundedContinuousFunction.star_apply, norm_star, le_refl]

omit [IsTopologicalGroup G] in
theorem mem_inducedSubalgebra {f : G →ᵇ C} :
    f ∈ inducedSubalgebra L β ↔ (∀ (g : G) (l : L), f (g * l) = β l⁻¹ (f g)) ∧
      VanishesModulo L fun g => ‖f g‖ := Iff.rfl

instance isClosed_inducedSubalgebra :
    IsClosed (inducedSubalgebra L β : Set (G →ᵇ C)) := by
  have h₁ : IsClosed {f : G →ᵇ C | ∀ (g : G) (l : L), f (g * l) = β l⁻¹ (f g)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun l =>
      isClosed_eq ((continuous_apply _).comp BoundedContinuousFunction.continuous_coe)
        ((β.continuous l⁻¹).comp ((continuous_apply g).comp BoundedContinuousFunction.continuous_coe))
  have h₂ : IsClosed {f : G →ᵇ C | VanishesModulo L fun g => ‖f g‖} := by
    refine isClosed_of_closure_subset fun f hf ε hε => ?_
    obtain ⟨h, hh, hfh⟩ := Metric.mem_closure_iff.1 hf (ε / 2) (half_pos hε)
    obtain ⟨K, hK, hKε⟩ := hh (ε / 2) (half_pos hε)
    refine ⟨K, hK, fun g hg => ?_⟩
    have h1 : ‖f g - h g‖ ≤ dist f h := by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist g
    calc ‖f g‖ ≤ ‖f g - h g‖ + ‖h g‖ := norm_le_norm_sub_add _ _
      _ < ε := by linarith [hKε g hg]
  exact h₁.inter h₂

abbrev Induced : Type _ := ↥(inducedSubalgebra L β)

instance : CStarRing (Induced L β) where
  norm_mul_self_le f := CStarRing.norm_mul_self_le f.val

instance [CompleteSpace C] : CompleteSpace (Induced L β) :=
  (isClosed_inducedSubalgebra L β).completeSpace_coe

variable {L β}

omit [IsTopologicalGroup G] in
theorem Induced.apply_mul (f : Induced L β) (g : G) (l : L) :
    (f : G →ᵇ C) (g * l) = β l⁻¹ ((f : G →ᵇ C) g) := f.2.1 g l

omit [IsTopologicalGroup G] in
theorem Induced.vanishes (f : Induced L β) :
    VanishesModulo L fun g => ‖(f : G →ᵇ C) g‖ := f.2.2

omit [IsTopologicalGroup G] in
theorem Induced.norm_apply_le (f : Induced L β) (g : G) :
    ‖(f : G →ᵇ C) g‖ ≤ ‖f‖ := (f : G →ᵇ C).norm_coe_le_norm g

variable (L β)

def translateFun (g : G) (f : Induced L β) : G →ᵇ C :=
  (f : G →ᵇ C).compContinuous ⟨fun x => g⁻¹ * x, continuous_const_mul _⟩

@[simp] theorem translateFun_apply (g : G) (f : Induced L β) (x : G) :
    translateFun L β g f x = (f : G →ᵇ C) (g⁻¹ * x) := rfl

theorem translateFun_mem (g : G) (f : Induced L β) :
    translateFun L β g f ∈ inducedSubalgebra L β := by
  refine ⟨fun x l => ?_, fun ε hε => ?_⟩
  · simp only [translateFun_apply, ← mul_assoc, f.apply_mul]
  · obtain ⟨K, hK, hKε⟩ := f.vanishes ε hε
    refine ⟨(g • ·) '' K, hK.image (continuous_const_smul g), fun x hx => ?_⟩
    refine hKε (g⁻¹ * x) fun h => hx ⟨_, h, ?_⟩
    change ((g * (g⁻¹ * x) : G) : G ⧸ L) = x
    rw [mul_inv_cancel_left]

def translate (g : G) (f : Induced L β) : Induced L β :=
  ⟨translateFun L β g f, translateFun_mem L β g f⟩

@[simp] theorem translate_apply (g : G) (f : Induced L β) (x : G) :
    ((translate L β g f : Induced L β) : G →ᵇ C) x = (f : G →ᵇ C) (g⁻¹ * x) := rfl

theorem translate_one (f : Induced L β) : translate L β 1 f = f := by
  ext x
  simp

theorem translate_mul (g h : G) (f : Induced L β) :
    translate L β (g * h) f = translate L β g (translate L β h f) := by
  ext x
  simp [mul_assoc]

def translateEquiv (g : G) : Induced L β ≃+* Induced L β where
  toFun := translate L β g
  invFun := translate L β g⁻¹
  left_inv f := by rw [← translate_mul, inv_mul_cancel, translate_one]
  right_inv f := by rw [← translate_mul, mul_inv_cancel, translate_one]
  map_mul' f h := by ext x; rfl
  map_add' f h := by ext x; rfl

theorem norm_translate_le (g : G) (f : Induced L β) : ‖translate L β g f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_compContinuous_le _ _

theorem norm_translate (g : G) (f : Induced L β) : ‖translate L β g f‖ = ‖f‖ := by
  refine le_antisymm (norm_translate_le L β g f) ?_
  have h := norm_translate_le L β g⁻¹ (translate L β g f)
  rwa [← translate_mul, inv_mul_cancel, translate_one] at h

def inducedAction : IsometricAction 𝕜 G (Induced L β) where
  toMonoidHom :=
    { toFun := translateEquiv L β
      map_one' := RingEquiv.ext fun f => translate_one L β f
      map_mul' g h := RingEquiv.ext fun f => translate_mul L β g h f }
  norm_toMonoidHom g f := norm_translate L β g f
  smul_toMonoidHom g c f := by ext x; rfl

@[simp] theorem inducedAction_apply (g : G) (f : Induced L β) (x : G) :
    ((inducedAction L β g f : Induced L β) : G →ᵇ C) x = (f : G →ᵇ C) (g⁻¹ * x) := rfl

instance : (inducedAction L β).PreservesStar where
  map_star g f := by ext x; rfl

section StrongContinuity

variable [LocallyCompactSpace G]

theorem tendsto_translate_one (f : Induced L β) :
    Tendsto (fun g : G => (inducedAction L β g f : Induced L β)) (𝓝 1) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := f.vanishes (ε / 4) (by linarith)
  obtain ⟨K', hK', hKK'⟩ := exists_isCompact_image_superset L hK
  have hcont₁ : Continuous fun z : G × G => ‖(f : G →ᵇ C) (z.1⁻¹ * z.2) - (f : G →ᵇ C) z.2‖ :=
    continuous_norm.comp (((f : G →ᵇ C).continuous.comp
      ((continuous_inv.comp continuous_fst).mul continuous_snd)).sub
      ((f : G →ᵇ C).continuous.comp continuous_snd))
  have hcont₂ : Continuous fun z : G × G => ‖(f : G →ᵇ C) (z.1 * z.2) - (f : G →ᵇ C) z.2‖ :=
    continuous_norm.comp (((f : G →ᵇ C).continuous.comp
      (continuous_fst.mul continuous_snd)).sub ((f : G →ᵇ C).continuous.comp continuous_snd))
  have e₁ : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ K',
      ‖(f : G →ᵇ C) (g⁻¹ * y) - (f : G →ᵇ C) y‖ < ε / 2 := by
    refine hK'.eventually_forall_of_forall_eventually fun y _ => ?_
    have := hcont₁.continuousAt (x := ((1 : G), y))
    exact this.eventually (gt_mem_nhds (by simp only [inv_one, one_mul, sub_self, norm_zero]; linarith))
  have e₂ : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ K',
      ‖(f : G →ᵇ C) (g * y) - (f : G →ᵇ C) y‖ < ε / 2 := by
    refine hK'.eventually_forall_of_forall_eventually fun y _ => ?_
    have := hcont₂.continuousAt (x := ((1 : G), y))
    exact this.eventually (gt_mem_nhds (by simp only [one_mul, sub_self, norm_zero]; linarith))
  filter_upwards [e₁, e₂] with g hg₁ hg₂
  have key : ∀ x : G, ‖(f : G →ᵇ C) (g⁻¹ * x) - (f : G →ᵇ C) x‖ ≤ ε / 2 := by
    intro x
    by_cases hx : (x : G ⧸ L) ∈ K
    · obtain ⟨y, hy, hyx⟩ := hKK' hx
      obtain ⟨l, rfl⟩ : ∃ l : L, x = y * l := by
        refine ⟨⟨y⁻¹ * x, QuotientGroup.eq.1 hyx⟩, ?_⟩
        simp
      rw [← mul_assoc, f.apply_mul, f.apply_mul, ← map_sub, IsometricAction.norm_apply]
      exact (hg₁ y hy).le
    · by_cases hx' : ((g⁻¹ * x : G) : G ⧸ L) ∈ K
      · obtain ⟨y, hy, hyx⟩ := hKK' hx'
        obtain ⟨l, hl⟩ : ∃ l : L, g⁻¹ * x = y * l := by
          refine ⟨⟨y⁻¹ * (g⁻¹ * x), QuotientGroup.eq.1 hyx⟩, ?_⟩
          simp
        have hx2 : x = g * y * l := by rw [mul_assoc, ← hl, mul_inv_cancel_left]
        rw [hl, hx2, f.apply_mul, f.apply_mul, ← map_sub, IsometricAction.norm_apply,
          norm_sub_rev]
        exact (hg₂ y hy).le
      · calc ‖(f : G →ᵇ C) (g⁻¹ * x) - (f : G →ᵇ C) x‖
            ≤ ‖(f : G →ᵇ C) (g⁻¹ * x)‖ + ‖(f : G →ᵇ C) x‖ := norm_sub_le _ _
          _ ≤ ε / 2 := by linarith [hKε _ hx', hKε _ hx]
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change ‖((inducedAction L β g f : Induced L β) : G →ᵇ C) - (f : G →ᵇ C)‖ ≤ ε / 2
  refine (BoundedContinuousFunction.norm_le (by linarith)).2 fun x => ?_
  simpa using key x

instance : (inducedAction L β).StronglyContinuous where
  continuous_orbit f := by
    rw [continuous_iff_continuousAt]
    intro g₀
    have h₁ : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
      have := ((continuous_const_mul g₀⁻¹).tendsto g₀)
      rwa [inv_mul_cancel] at this
    have h₂ := ((inducedAction L β).continuous g₀).continuousAt.tendsto.comp
      ((tendsto_translate_one L β f).comp h₁)
    refine h₂.congr' (Eventually.of_forall fun g => ?_)
    simp only [Function.comp_apply, ← IsometricAction.mul_apply, mul_inv_cancel_left]

end StrongContinuity

section Comap

variable {H : Type*} [Group H] [TopologicalSpace H] (ρ : H →* G)

def quotientMap : H ⧸ L.comap ρ → G ⧸ L :=
  Quotient.map' ρ fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa [Subgroup.mem_comap, map_mul, map_inv] using hab

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] in
@[simp] theorem quotientMap_mk (h : H) :
    quotientMap L ρ (h : H ⧸ L.comap ρ) = (ρ h : G ⧸ L) := rfl

variable {ρ}

omit [IsTopologicalGroup G] in
theorem continuous_quotientMap (hρ : Continuous ρ) : Continuous (quotientMap L ρ) :=
  hρ.quotient_map' _

theorem isOpenMap_quotientMap (hopen : IsOpenMap ρ) : IsOpenMap (quotientMap L ρ) := by
  intro U hU
  have h : quotientMap L ρ '' U = ((↑) : G → G ⧸ L) '' (ρ '' (((↑) : H → H ⧸ L.comap ρ) ⁻¹' U)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨ρ h, ⟨h, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨h, hh, rfl⟩
  rw [h]
  exact QuotientGroup.isOpenMap_coe _ (hopen _ (hU.preimage QuotientGroup.continuous_mk))

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] in
theorem quotientMap_injective : Function.Injective (quotientMap L ρ) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  change ((ρ a : G) : G ⧸ L) = ρ b at hxy
  rw [QuotientGroup.eq] at hxy ⊢
  simpa [Subgroup.mem_comap, map_mul, map_inv] using hxy

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] in
theorem mk_mul_eq (h : H) {l : G} (hl : l ∈ L) :
    ((ρ h * l : G) : G ⧸ L) = quotientMap L ρ (h : H ⧸ L.comap ρ) :=
  QuotientGroup.mk_mul_of_mem _ hl

variable (hρ : Continuous ρ) (hopen : IsOpenMap ρ) (hsurj : ∀ g : G, ∃ h : H, ∃ l ∈ L, ρ h * l = g)

include hsurj in
omit [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] in
theorem quotientMap_surjective : Function.Surjective (quotientMap L ρ) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, l, hl, rfl⟩ := hsurj g
  exact ⟨h, (mk_mul_eq L h hl).symm⟩

def quotientHomeomorph : H ⧸ L.comap ρ ≃ₜ G ⧸ L :=
  (Equiv.ofBijective _ ⟨quotientMap_injective L, quotientMap_surjective L hsurj⟩).toHomeomorphOfContinuousOpen
    (continuous_quotientMap L hρ) (isOpenMap_quotientMap L hopen)

@[simp] theorem quotientHomeomorph_apply (x : H ⧸ L.comap ρ) :
    quotientHomeomorph L hρ hopen hsurj x = quotientMap L ρ x := rfl

include hρ hopen hsurj in
theorem isCompact_preimage_quotientMap {K : Set (G ⧸ L)} (hK : IsCompact K) :
    IsCompact (quotientMap L ρ ⁻¹' K) :=
  (quotientHomeomorph L hρ hopen hsurj).isCompact_preimage.2 hK

include hopen hsurj in
theorem comapFun_mem (f : Induced L β) :
    (f : G →ᵇ C).compContinuous ⟨ρ, hρ⟩ ∈ inducedSubalgebra (L.comap ρ) (β.comap ρ) := by
  refine ⟨fun h k => ?_, fun ε hε => ?_⟩
  · simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, map_mul]
    rw [IsometricAction.comap_apply, map_inv]
    exact f.apply_mul (ρ h) (ρ.subgroupComap L k)
  · obtain ⟨K, hK, hKε⟩ := f.vanishes ε hε
    exact ⟨quotientMap L ρ ⁻¹' K, isCompact_preimage_quotientMap L hρ hopen hsurj hK,
      fun h hh => hKε (ρ h) hh⟩

def comapHom : Induced L β →⋆ₙₐ[𝕜] Induced (L.comap ρ) (β.comap ρ) where
  toFun f := ⟨_, comapFun_mem L β hρ hopen hsurj f⟩
  map_smul' c f := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' f g := by ext x; rfl
  map_mul' f g := by ext x; rfl
  map_star' f := by ext x; rfl

@[simp] theorem comapHom_apply (f : Induced L β) (h : H) :
    ((comapHom L β hρ hopen hsurj f : Induced (L.comap ρ) (β.comap ρ)) : H →ᵇ C) h =
      (f : G →ᵇ C) (ρ h) := rfl

theorem comapHom_injective : Function.Injective (comapHom L β hρ hopen hsurj) := by
  intro f f' hff'
  ext g
  obtain ⟨h, l, hl, rfl⟩ := hsurj g
  have h1 := congrArg (fun u : Induced (L.comap ρ) (β.comap ρ) => (u : H →ᵇ C) h) hff'
  simp only [comapHom_apply] at h1
  have e1 := f.apply_mul (ρ h) ⟨l, hl⟩
  have e2 := f'.apply_mul (ρ h) ⟨l, hl⟩
  simp only at e1 e2
  rw [e1, e2, h1]

theorem comapHom_surjective [β.StronglyContinuous] :
    Function.Surjective (comapHom L β hρ hopen hsurj) := by
  intro f'
  have hsurj' := hsurj
  choose hc lc hlc hρlc using hsurj'
  let F : G → C := fun g => β (⟨lc g, hlc g⟩ : L)⁻¹ ((f' : H →ᵇ C) (hc g))
  have key : ∀ (h : H) (l : L), F (ρ h * l) = β l⁻¹ ((f' : H →ᵇ C) h) := by
    intro h l
    have hk : h⁻¹ * hc (ρ h * l) ∈ L.comap ρ := by
      rw [Subgroup.mem_comap, map_mul, map_inv]
      have e : (ρ h)⁻¹ * ρ (hc (ρ h * l)) = l * (lc (ρ h * l))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, hρlc]
      rw [e]
      exact L.mul_mem l.2 (L.inv_mem (hlc _))
    have h1 : (f' : H →ᵇ C) (hc (ρ h * l)) =
        β (⟨ρ (h⁻¹ * hc (ρ h * l)), hk⟩ : L)⁻¹ ((f' : H →ᵇ C) h) := by
      have e := f'.apply_mul h ⟨_, hk⟩
      rw [mul_inv_cancel_left] at e
      rw [e, IsometricAction.comap_apply, map_inv]
      rfl
    have h2 : (⟨ρ (h⁻¹ * hc (ρ h * l)), hk⟩ : L) * ⟨lc (ρ h * l), hlc _⟩ = l := by
      ext
      simp only [Subgroup.coe_mul, map_mul, map_inv, mul_assoc, hρlc, inv_mul_cancel_left]
    change β (⟨lc (ρ h * l), hlc _⟩ : L)⁻¹ ((f' : H →ᵇ C) (hc (ρ h * l))) = _
    rw [h1, ← IsometricAction.mul_apply, ← mul_inv_rev, h2]
  have hm : Topology.IsQuotientMap fun p : H × L => ρ p.1 * (p.2 : G) := by
    refine IsOpenMap.isQuotientMap ?_
      ((hρ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) ?_
    · intro U hU
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨⟨h, l⟩, hp, rfl⟩
      obtain ⟨U1, U2, hU1, _, hh, hl, hsub⟩ := isOpen_prod_iff.1 hU h l hp
      refine Filter.mem_of_superset
        ((isOpenMap_mul_right (l : G) _ (hopen U1 hU1)).mem_nhds ⟨ρ h, ⟨h, hh, rfl⟩, rfl⟩) ?_
      rintro _ ⟨_, ⟨h', hh', rfl⟩, rfl⟩
      exact ⟨(h', l), hsub ⟨hh', hl⟩, rfl⟩
    · intro g
      exact ⟨(hc g, ⟨lc g, hlc g⟩), hρlc g⟩
  have hF : Continuous F := by
    rw [hm.continuous_iff]
    have e : (F ∘ fun p : H × L => ρ p.1 * (p.2 : G)) =
        fun p => β p.2⁻¹ ((f' : H →ᵇ C) p.1) := funext fun p => key p.1 p.2
    rw [e]
    exact (IsometricAction.continuous_uncurry β).comp
      ((continuous_inv.comp continuous_snd).prodMk ((f' : H →ᵇ C).continuous.comp continuous_fst))
  have hbound : ∀ g, ‖F g‖ ≤ ‖f'‖ := fun g => by
    change ‖β _ _‖ ≤ _
    rw [IsometricAction.norm_apply]
    exact f'.norm_apply_le _
  let F' : G →ᵇ C := BoundedContinuousFunction.ofNormedAddCommGroup F hF ‖f'‖ hbound
  have hF' : F' ∈ inducedSubalgebra L β := by
    refine ⟨fun g l => ?_, fun ε hε => ?_⟩
    · change F (g * l) = β l⁻¹ (F g)
      obtain ⟨h, l', hl', rfl⟩ : ∃ h : H, ∃ l' ∈ L, ρ h * l' = g := ⟨hc g, lc g, hlc g, hρlc g⟩
      have e1 := key h (⟨l', hl'⟩ * l)
      have e2 := key h ⟨l', hl'⟩
      simp only [Subgroup.coe_mul, ← mul_assoc] at e1
      rw [e1, e2, mul_inv_rev, IsometricAction.mul_apply]
    · obtain ⟨K, hK, hKε⟩ := f'.vanishes ε hε
      refine ⟨quotientMap L ρ '' K, hK.image (continuous_quotientMap L hρ), fun g hg => ?_⟩
      change ‖F g‖ < ε
      obtain ⟨h, l, hl, rfl⟩ : ∃ h : H, ∃ l ∈ L, ρ h * l = g := ⟨hc g, lc g, hlc g, hρlc g⟩
      rw [key h ⟨l, hl⟩, IsometricAction.norm_apply]
      refine hKε h fun hh => hg ?_
      rw [mk_mul_eq L h hl]
      exact ⟨_, hh, rfl⟩
  refine ⟨⟨F', hF'⟩, ?_⟩
  ext h
  change F (ρ h) = (f' : H →ᵇ C) h
  have e := key h 1
  rwa [Subgroup.coe_one, mul_one, inv_one, IsometricAction.one_apply] at e

def comapEquiv [β.StronglyContinuous] :
    Induced (L.comap ρ) (β.comap ρ) ≃⋆ₐ[𝕜] Induced L β :=
  (StarAlgEquiv.ofBijective (comapHom L β hρ hopen hsurj)
    ⟨comapHom_injective L β hρ hopen hsurj, comapHom_surjective L β hρ hopen hsurj⟩).symm

variable [IsTopologicalGroup H]

theorem comapHom_inducedAction (g : H) (f : Induced L β) :
    comapHom L β hρ hopen hsurj (inducedAction L β (ρ g) f) =
      inducedAction (L.comap ρ) (β.comap ρ) g (comapHom L β hρ hopen hsurj f) := by
  ext x
  simp [map_mul, map_inv]

theorem comapEquiv_inducedAction [β.StronglyContinuous] (g : H)
    (f : Induced (L.comap ρ) (β.comap ρ)) :
    comapEquiv L β hρ hopen hsurj (inducedAction (L.comap ρ) (β.comap ρ) g f) =
      inducedAction L β (ρ g) (comapEquiv L β hρ hopen hsurj f) := by
  apply comapHom_injective L β hρ hopen hsurj
  rw [comapHom_inducedAction]
  have e (u : Induced (L.comap ρ) (β.comap ρ)) :
      comapHom L β hρ hopen hsurj (comapEquiv L β hρ hopen hsurj u) = u :=
    (StarAlgEquiv.ofBijective (comapHom L β hρ hopen hsurj)
      ⟨comapHom_injective L β hρ hopen hsurj,
        comapHom_surjective L β hρ hopen hsurj⟩).apply_symm_apply u
  rw [e, e]

end Comap

section Separable

def cutoffFun (φ : C(G ⧸ L, ℝ)) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (f : Induced L β) : G →ᵇ C :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => (RCLike.ofReal (K := 𝕜) (φ (g : G ⧸ L))) • (f : G →ᵇ C) g)
    ((RCLike.continuous_ofReal.comp (φ.continuous.comp QuotientGroup.continuous_mk)).smul
      (f : G →ᵇ C).continuous)
    ‖f‖ fun g => by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hφ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ _).2).trans (f.norm_apply_le g)

omit [IsTopologicalGroup G] in
theorem cutoffFun_apply (φ : C(G ⧸ L, ℝ)) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (f : Induced L β)
    (g : G) : cutoffFun L β φ hφ f g = (RCLike.ofReal (K := 𝕜) (φ (g : G ⧸ L))) • (f : G →ᵇ C) g := rfl

omit [IsTopologicalGroup G] in
theorem cutoffFun_mem (φ : C(G ⧸ L, ℝ)) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (f : Induced L β) :
    cutoffFun L β φ hφ f ∈ inducedSubalgebra L β := by
  refine ⟨fun g l => ?_, f.vanishes.mono fun g => ?_⟩
  · rw [cutoffFun_apply, cutoffFun_apply, QuotientGroup.mk_mul_of_mem g l.2, f.apply_mul,
      IsometricAction.map_smul]
  · rw [cutoffFun_apply, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (hφ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ _).2

variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [IsClosed (L : Set G)] [TopologicalSpace.SeparableSpace C]

instance : TopologicalSpace.SeparableSpace (Induced L β) := by
  classical
  let K := CompactExhaustion.choice G
  have hdense : ∀ n, ∃ D : Set (Induced L β), D.Countable ∧ ∀ f : Induced L β, ∀ ε > 0,
      ∃ d ∈ D, ∀ y ∈ K n, ‖(f : G →ᵇ C) y - (d : G →ᵇ C) y‖ < ε := by
    intro n
    have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (K.isCompact n)
    let r : Induced L β → C(K n, C) := fun f => ((f : G →ᵇ C) : C(G, C)).restrict (K n)
    obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense (Set.range r)
    refine ⟨(fun x : Set.range r => x.2.choose) '' s, hs.image _, fun f ε hε => ?_⟩
    obtain ⟨x, hx, hxf⟩ := Metric.mem_closure_iff.1
      (hsd.closure_eq ▸ mem_univ (⟨r f, f, rfl⟩ : Set.range r)) ε hε
    refine ⟨x.2.choose, ⟨x, hx, rfl⟩, fun y hy => ?_⟩
    have hrx : r x.2.choose = x := x.2.choose_spec
    calc ‖(f : G →ᵇ C) y - (x.2.choose : G →ᵇ C) y‖
        = dist (r f ⟨y, hy⟩) (r x.2.choose ⟨y, hy⟩) := by rw [dist_eq_norm]; rfl
      _ ≤ dist (r f) (r x.2.choose) := ContinuousMap.dist_apply_le_dist _
      _ = dist (⟨r f, f, rfl⟩ : Set.range r) x := by rw [hrx]; rfl
      _ < ε := hxf
  choose D hDc hD using hdense
  have hcut : ∀ n, ∃ φ : C(G ⧸ L, ℝ), EqOn φ 1 (((↑) : G → G ⧸ L) '' K n) ∧
      EqOn φ 0 (((↑) : G → G ⧸ L) '' interior (K (n + 1)))ᶜ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
    intro n
    obtain ⟨φ, h1, h0, -, hI⟩ := exists_continuous_one_zero_of_isCompact (X := G ⧸ L)
      ((K.isCompact n).image QuotientGroup.continuous_mk)
      (QuotientGroup.isOpenMap_coe (N := L) _ isOpen_interior).isClosed_compl
      (disjoint_compl_right_iff_subset.2 (image_mono (K.subset_interior_succ n)))
    exact ⟨φ, h1, h0, hI⟩
  choose φ hφ1 hφ0 hφI using hcut
  refine ⟨⋃ n, (fun d => (⟨cutoffFun L β (φ n) (hφI n) d, cutoffFun_mem L β (φ n) (hφI n) d⟩ :
      Induced L β)) '' D (n + 1), countable_iUnion fun n => (hDc (n + 1)).image _, ?_⟩
  refine fun f => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨Kq, hKq, hKqε⟩ := f.vanishes (ε / 2) (half_pos hε)
  obtain ⟨K', hK', hKK'⟩ := exists_isCompact_image_superset L hKq
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hK'
  obtain ⟨d, hd, hdf⟩ := hD (n + 1) f (ε / 2) (half_pos hε)
  refine ⟨_, mem_iUnion.2 ⟨n, d, hd, rfl⟩, ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm]
  change ‖(f : G →ᵇ C) - cutoffFun L β (φ n) (hφI n) d‖ ≤ ε / 2
  refine (BoundedContinuousFunction.norm_le (by linarith)).2 fun g => ?_
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, cutoffFun_apply]
  set t := φ n (g : G ⧸ L) with ht
  have ht0 : 0 ≤ t := (hφI n _).1
  have ht1 : t ≤ 1 := (hφI n _).2
  have e : (f : G →ᵇ C) g - (RCLike.ofReal (K := 𝕜) t) • (d : G →ᵇ C) g =
      (RCLike.ofReal (K := 𝕜) (1 - t)) • (f : G →ᵇ C) g + (RCLike.ofReal (K := 𝕜) t) • ((f : G →ᵇ C) g - (d : G →ᵇ C) g) := by
    rw [RCLike.ofReal_sub, RCLike.ofReal_one]
    module
  have hA : (1 - t) * ‖(f : G →ᵇ C) g‖ ≤ (1 - t) * (ε / 2) := by
    by_cases hg : (g : G ⧸ L) ∈ Kq
    · have h1 : t = 1 := by
        obtain ⟨y, hy, hyg⟩ := hKK' hg
        rw [ht, ← hyg]
        exact hφ1 n ⟨y, hn hy, rfl⟩
      rw [h1, sub_self, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hKqε g hg).le (by linarith)
  have hB : t * ‖(f : G →ᵇ C) g - (d : G →ᵇ C) g‖ ≤ t * (ε / 2) := by
    by_cases hg : (g : G ⧸ L) ∈ ((↑) : G → G ⧸ L) '' interior (K (n + 1))
    · obtain ⟨y, hy, hyg⟩ := hg
      obtain ⟨l, rfl⟩ : ∃ l : L, g = y * l :=
        ⟨⟨y⁻¹ * g, QuotientGroup.eq.1 hyg⟩, by simp⟩
      rw [f.apply_mul, d.apply_mul, ← map_sub, IsometricAction.norm_apply]
      exact mul_le_mul_of_nonneg_left (hdf y (interior_subset hy)).le ht0
    · have h0 : t = 0 := hφ0 n hg
      rw [h0, zero_mul, zero_mul]
  rw [e]
  calc ‖(RCLike.ofReal (K := 𝕜) (1 - t)) • (f : G →ᵇ C) g + (RCLike.ofReal (K := 𝕜) t) • ((f : G →ᵇ C) g - (d : G →ᵇ C) g)‖
      ≤ (1 - t) * ‖(f : G →ᵇ C) g‖ + t * ‖(f : G →ᵇ C) g - (d : G →ᵇ C) g‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ ε / 2 := by nlinarith

end Separable

end Bost.Lafforgue.Dirac
