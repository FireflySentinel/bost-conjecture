module

public import Bost.Amenable.Asymptotic.ContinuousLift
public import Bost.Amenable.Asymptotic.UnitizationAction

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic OAI.Pureness

variable {G A C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous]
  (γ : IsometricAction ℂ G C) [γ.StronglyContinuous] [γ.PreservesStar]

local notation "T" => Set.Ici (1 : ℝ)

theorem unitization_mul_inr_mem {C : Type*} [NonUnitalCStarAlgebra C] (m : Unitization ℂ C)
    (c : C) : ∃ c' : C, Unitization.inrNonUnitalStarAlgHom ℂ C c' =
      m * Unitization.inrNonUnitalStarAlgHom ℂ C c := by
  refine ⟨m.fst • c + m.snd * c, ?_⟩
  change ((m.fst • c + m.snd * c : C) : Unitization ℂ C) = m * (c : Unitization ℂ C)
  conv_rhs => rw [← Unitization.inl_fst_add_inr_snd_eq m]
  rw [add_mul, Unitization.inr_add, Unitization.inl_mul_inr, Unitization.inr_mul]

theorem exists_asymptoticMorphism_of_asymptoticHom (F : A → T →ᵇ C)
    (hmul : ∀ a b, Tendsto (fun t => F (a * b) t - F a t * F b t) atTop (𝓝 0))
    (hadd : ∀ a b, Tendsto (fun t => F (a + b) t - F a t - F b t) atTop (𝓝 0))
    (hsmul : ∀ (c : ℂ) a, Tendsto (fun t => F (c • a) t - c • F a t) atTop (𝓝 0))
    (hstar : ∀ a, Tendsto (fun t => F (star a) t - star (F a t)) atTop (𝓝 0))
    (hequiv : ∀ g a, Tendsto (fun t => F (α g a) t - γ g (F a t)) atTop (𝓝 0)) :
    ∃ φ : AsymptoticMorphism α γ, ∀ a, Tendsto (fun t => φ.map t a - F a t) atTop (𝓝 0) := by
  let M := Unitization ℂ C
  let γM := unitizationAction γ
  let ι : C →⋆ₙₐ[ℂ] M := Unitization.inrNonUnitalStarAlgHom ℂ C
  have hι : Function.Injective ι := Unitization.inr_injective
  have hιn (c : C) : ‖ι c‖ = ‖c‖ := Unitization.norm_inr c
  have hιi : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hιn
  have hideal (m : M) (c : C) : ∃ c' : C, ι c' = m * ι c := unitization_mul_inr_mem m c
  have hγ (g : G) (c : C) : γM g (ι c) = ι (γ g c) := unitizationAction_inr γ g c
  have hrange : IsClosed (range ι) := hιi.isClosedEmbedding.isClosed_range
  let τ := trivialUnitAction M
  have hc (Y : T →ᵇ M) : Y ∈ contFns τ :=
    show Continuous fun g : PUnit.{1} => translateFun τ g Y from continuous_of_discreteTopology
  let K := vanishing τ
  let q := K.quotientStarHom
  have hq {x y : contFns τ} : q x = q y ↔ Tendsto (fun t => x.val t - y.val t) atTop (𝓝 0) := by
    rw [← sub_eq_zero, ← map_sub, K.quotientStarHom_eq_zero]
    exact mem_vanishing τ _
  have hl (e : T → C) (he : Tendsto e atTop (𝓝 0)) : Tendsto (fun t => ι (e t)) atTop (𝓝 0) := by
    have h := (hιi.continuous.tendsto (0 : C)).comp he
    rwa [map_zero] at h
  let emb (f : T →ᵇ C) : contFns τ := ⟨f.comp ι hιi.lipschitzWith, hc _⟩
  let π₀ : A →⋆ₙₐ[ℂ] K.Quotient :=
    { toFun := fun a => q (emb (F a))
      map_smul' := fun c a => by
        refine (hq.mpr ?_ : q (emb (F (c • a))) = q (c • emb (F a))).trans (map_smul q c _)
        refine (hl _ (hsmul c a)).congr fun t => ?_
        change ι (F (c • a) t - c • F a t) = ι (F (c • a) t) - c • ι (F a t)
        rw [map_sub, map_smul]
      map_zero' := by
        refine (hq.mpr ?_ : q (emb (F 0)) = q 0).trans (map_zero q)
        refine (hl _ (hsmul 0 0)).congr fun t => ?_
        change ι (F ((0 : ℂ) • 0) t - (0 : ℂ) • F 0 t) = ι (F 0 t) - 0
        rw [zero_smul, zero_smul, sub_zero, sub_zero]
      map_add' := fun a b => by
        refine (hq.mpr ?_ : q (emb (F (a + b))) = q (emb (F a) + emb (F b))).trans (map_add q _ _)
        refine (hl _ (hadd a b)).congr fun t => ?_
        change ι (F (a + b) t - F a t - F b t) = ι (F (a + b) t) - (ι (F a t) + ι (F b t))
        rw [map_sub, map_sub, sub_sub]
      map_mul' := fun a b => by
        refine (hq.mpr ?_ : q (emb (F (a * b))) = q (emb (F a) * emb (F b))).trans (map_mul q _ _)
        refine (hl _ (hmul a b)).congr fun t => ?_
        change ι (F (a * b) t - F a t * F b t) = ι (F (a * b) t) - ι (F a t) * ι (F b t)
        rw [map_sub, map_mul]
      map_star' := fun a => by
        refine (hq.mpr ?_ : q (emb (F (star a))) = q (star (emb (F a)))).trans (map_star q _)
        refine (hl _ (hstar a)).congr fun t => ?_
        change ι (F (star a) t - star (F a t)) = ι (F (star a) t) - star (ι (F a t))
        rw [map_sub, map_star] }
  have hπ₀ (a b : A) : ‖π₀ a - π₀ b‖ ≤ ‖a - b‖ := by
    rw [← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le π₀ _
  have horbit (a : A) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝 (1 : G),
      ∀ᶠ t in atTop, ‖γ g (F a t) - F a t‖ ≤ ε := by
    have h : Tendsto (fun g : G => α g a) (𝓝 1) (𝓝 a) := by
      have h := (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).tendsto 1
      rwa [show α 1 a = a from DFunLike.congr_fun (map_one α.toMonoidHom) a] at h
    filter_upwards [Metric.tendsto_nhds.mp h (ε / 4) (by positivity)] with g hg
    rw [dist_eq_norm] at hg
    have h1 := (hπ₀ (α g a) a).trans_lt hg
    change ‖q (emb (F (α g a))) - q (emb (F a))‖ < ε / 4 at h1
    rw [← map_sub] at h1
    obtain ⟨u, hu, hun⟩ := K.quotient_norm_lt_rep
      (q (emb (F (α g a)) - emb (F a))) (show (0 : ℝ) < ε / 4 by positivity)
    have h2 : Tendsto (fun t => u.val t - (emb (F (α g a)) - emb (F a)).val t) atTop (𝓝 0) :=
      hq.mp hu
    filter_upwards [Metric.tendsto_nhds.mp h2 (ε / 4) (by positivity),
      Metric.tendsto_nhds.mp (hequiv g a) (ε / 4) (by positivity)] with t h3 h4
    rw [dist_zero_right] at h3 h4
    change ‖u.val t - (ι (F (α g a) t) - ι (F a t))‖ < ε / 4 at h3
    have h5 : ‖u.val t‖ ≤ ‖u‖ := u.val.norm_coe_le_norm t
    have h6 := norm_le_norm_add_norm_sub (u.val t) (ι (F (α g a) t) - ι (F a t))
    rw [← map_sub, hιn] at h6
    rw [← map_sub] at h3
    have h7 := norm_sub_le_norm_sub_add_norm_sub (γ g (F a t)) (F (α g a) t) (F a t)
    rw [norm_sub_rev (γ g (F a t)) (F (α g a) t)] at h7
    linarith
  have hcontinuous (a : A) : ∃ Z : contFns γM, (∀ t, Z.val t ∈ range ι) ∧
      Tendsto (fun t => Z.val t - ι (F a t)) atTop (𝓝 0) :=
    exists_continuous_representative γ γM ι hι hγ hideal (F a) fun ε hε => horbit a hε
  choose Z hZι hZ using hcontinuous
  let I := vanishing γM
  let p := I.quotientStarHom
  have hp {x y : contFns γM} : p x = p y ↔ Tendsto (fun t => x.val t - y.val t) atTop (𝓝 0) := by
    rw [← sub_eq_zero, ← map_sub, I.quotientStarHom_eq_zero]
    exact mem_vanishing γM _
  have hZF (a b : A) (c : contFns γM) (d : contFns τ)
      (hcd : Tendsto (fun t => c.val t - d.val t) atTop (𝓝 0)) (hd : q d = q (emb (F b)))
      (hab : Tendsto (fun t => (Z a).val t - c.val t) atTop (𝓝 0)) :
      Tendsto (fun t => (Z a).val t - ι (F b t)) atTop (𝓝 0) := by
    have h := (hab.add hcd).add (hq.mp hd)
    simp only [add_zero] at h
    refine h.congr fun t => ?_
    change _ + (d.val t - ι (F b t)) = _
    abel
  have hZq (a : A) : q ⟨(Z a).val, hc _⟩ = π₀ a := hq.mpr (hZ a)
  have hZp {a : A} {x : contFns γM} (h : q ⟨x.val, hc _⟩ = π₀ a) : p (Z a) = p x := by
    have h' : q ⟨(Z a).val, hc _⟩ = q ⟨x.val, hc _⟩ := (hZq a).trans h.symm
    have h'' := hq.mp h'
    exact hp.mpr h''
  let inc (z : contFns γM) : contFns τ := ⟨z.val, hc _⟩
  have hπ : ∃ π : A →⋆ₙₐ[ℂ] I.Quotient, ∀ a, π a = p (Z a) := by
    refine ⟨{ toFun := fun a => p (Z a)
              map_smul' := fun c a => (hZp (x := c • Z a) ?_).trans (map_smul p c _)
              map_zero' := (hZp (x := 0) ?_).trans (map_zero p)
              map_add' := fun a b => (hZp (x := Z a + Z b) ?_).trans (map_add p _ _)
              map_mul' := fun a b => (hZp (x := Z a * Z b) ?_).trans (map_mul p _ _)
              map_star' := fun a => (hZp (x := star (Z a)) ?_).trans (map_star p _) },
      fun a => rfl⟩
    · change q (c • inc (Z a)) = π₀ (c • a)
      rw [map_smul q, map_smul π₀]
      exact congrArg (c • ·) (hZq a)
    · change q 0 = π₀ 0
      rw [map_zero q, map_zero π₀]
    · change q (inc (Z a) + inc (Z b)) = π₀ (a + b)
      rw [map_add q, map_add π₀]
      exact congrArg₂ (· + ·) (hZq a) (hZq b)
    · change q (inc (Z a) * inc (Z b)) = π₀ (a * b)
      rw [map_mul q, map_mul π₀]
      exact congrArg₂ (· * ·) (hZq a) (hZq b)
    · change q (star (inc (Z a))) = π₀ (star a)
      rw [map_star q, map_star π₀]
      exact congrArg star (hZq a)
  obtain ⟨π, hπ⟩ := hπ
  have hπc : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le π x).trans_eq (one_mul _).symm
  have hπim (a : A) : π a ∈ idealImage γM ι := by
    rw [hπ]
    exact ⟨Z a, hZι a, rfl⟩
  obtain ⟨σ, hσc, hσI, hσ⟩ := exists_continuous_idealLift γM ι hideal hrange
  let S (a : A) : contFns γM := σ ⟨π a, hπim a⟩
  have hpS (a : A) : p (S a) = π a := hσ ⟨π a, hπim a⟩
  have hSc : Continuous S := hσc.comp (hπc.subtype_mk _)
  choose φ hφ using fun a => hσI ⟨π a, hπim a⟩
  have hφS (a : A) (t : T) : ι (φ a t) = (S a).val t := hφ a t
  have hlim (x y : contFns γM) (h : p x = p y) (e : T → C)
      (he : ∀ t, ι (e t) = x.val t - y.val t) : Tendsto e atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h' := (hp.mp h).norm
    rw [norm_zero] at h'
    exact h'.congr fun t => by rw [← he, hιn]
  refine ⟨{ map := fun t a => φ a t
            bounded := fun a => ⟨‖S a‖, fun t => ?_⟩
            continuous_time := fun a => ?_
            equicontinuous_orbit := ?_
            asymptotic_mul := fun a b => ?_
            asymptotic_add := fun a b => ?_
            asymptotic_smul := fun c a => ?_
            asymptotic_star := fun a => ?_
            asymptotic_equivariant := fun g a => ?_ },
          fun a => ?_⟩
  · rw [← hιn, hφS]
    exact (S a).val.norm_coe_le_norm t
  · refine hιi.isEmbedding.continuous_iff.mpr ?_
    exact (S a).val.continuous.congr fun t => (hφS a t).symm
  · have hS : Continuous fun z : G × A => translateFun γM z.1 (S z.2).val := by
      refine continuous_iff_continuousAt.mpr fun z₀ => ?_
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h1 : Tendsto (fun z : G × A => ‖(S z.2).val - (S z₀.2).val‖) (𝓝 z₀) (𝓝 0) := by
        have h := (continuous_subtype_val.comp (hSc.comp continuous_snd)).tendsto z₀
        exact tendsto_iff_norm_sub_tendsto_zero.mp h
      have h2 : Tendsto (fun z : G × A =>
          ‖translateFun γM z.1 (S z₀.2).val - translateFun γM z₀.1 (S z₀.2).val‖) (𝓝 z₀) (𝓝 0) := by
        have h : Continuous fun g : G => translateFun γM g (S z₀.2).val := (S z₀.2).property
        exact tendsto_iff_norm_sub_tendsto_zero.mp ((h.comp continuous_fst).tendsto z₀)
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3
      refine (norm_sub_le_norm_sub_add_norm_sub _ (translateFun γM z.1 (S z₀.2).val) _).trans ?_
      rw [norm_translateFun_sub]
    refine fun z₀ => Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hS.tendsto z₀) ε hε] with z hz t
    have h (z : G × A) : ι (γ z.1 (φ z.2 t)) = translateFun γM z.1 (S z.2).val t := by
      change _ = γM z.1 ((S z.2).val t)
      rw [← hφS]
      exact (unitizationAction_inr γ z.1 (φ z.2 t)).symm
    rw [← hιi.dist_eq, h, h, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hz
  · refine hlim (S (a * b)) (S a * S b) ?_ _ fun t => ?_
    · rw [map_mul p, hpS, hpS, hpS, map_mul π]
    · rw [map_sub, map_mul, hφS, hφS, hφS]
      rfl
  · refine hlim (S (a + b)) (S a + S b) ?_ _ fun t => ?_
    · rw [map_add p, hpS, hpS, hpS, map_add π]
    · rw [map_sub, map_sub, hφS, hφS, hφS, sub_sub]
      rfl
  · refine hlim (S (c • a)) (c • S a) ?_ _ fun t => ?_
    · rw [map_smul p, hpS, hpS, map_smul π]
    · rw [map_sub, map_smul, hφS, hφS]
      rfl
  · refine hlim (S (star a)) (star (S a)) ?_ _ fun t => ?_
    · rw [map_star p, hpS, hpS, map_star π]
    · rw [map_sub, map_star, hφS, hφS]
      rfl
  · have h1 : Tendsto (fun t => (S (α g a)).val t - ι (F (α g a) t)) atTop (𝓝 0) := by
      have h : p (S (α g a)) = p (Z (α g a)) := (hpS _).trans (hπ _)
      have h' := (hp.mp h).add (hZ (α g a))
      rw [add_zero] at h'
      exact h'.congr fun t => by abel
    have h2 : Tendsto (fun t => (S a).val t - ι (F a t)) atTop (𝓝 0) := by
      have h : p (S a) = p (Z a) := (hpS _).trans (hπ _)
      have h' := (hp.mp h).add (hZ a)
      rw [add_zero] at h'
      exact h'.congr fun t => by abel
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h3 : Tendsto (fun t => γM g ((S a).val t - ι (F a t))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun t => (γM.norm_toMonoidHom g _).le) ?_
      have h := h2.norm
      rwa [norm_zero] at h
    have h4 := ((h1.sub h3).add (hl _ (hequiv g a))).norm
    rw [sub_zero, add_zero, norm_zero] at h4
    refine h4.congr fun t => ?_
    have h5 : γM g (ι (F a t)) = ι (γ g (F a t)) := unitizationAction_inr γ g (F a t)
    have h6 : γM g (ι (φ a t)) = ι (γ g (φ a t)) := unitizationAction_inr γ g (φ a t)
    rw [← hιn, map_sub ι, map_sub ι, map_sub (γM g), h5, ← hφS, ← hφS, h6]
    congr 1
    abel
  · have h : p (S a) = p (Z a) := (hpS _).trans (hπ _)
    have h' := (hp.mp h).add (hZ a)
    rw [add_zero] at h'
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h'' := h'.norm
    rw [norm_zero] at h''
    refine h''.congr fun t => ?_
    rw [← hιn, map_sub ι, hφS]
    congr 1
    abel

end Bost.Asymptotic
