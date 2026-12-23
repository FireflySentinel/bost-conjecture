module

public import Bost.Amenable.HigsonKasparovCubeCalculus
public import Bost.Amenable.Asymptotic.Morphism
public import Definitions.Analytic.KasparovPathAction

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Asymptotic Bost.Statement Function
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Type u} [NonUnitalCStarAlgebra K] {B : Type u} [CStarAlgebra B]
  (ι : K →⋆ₙₐ[ℂ] B) (hι : Injective ι)

include hι in
omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cubeLift_exists {a : B} {ha : IsSelfAdjoint a}
    (h : ∀ f : C₀(openCube 1,ℂ), cfc (extendZero cubeCoordinate f) a ∈ range ι) :
    ∃ Γ : C₀(openCube 1,ULift.{u} ℂ) →⋆ₙₐ[ℂ] K,
      ∀ x, ι (Γ x) = cubeCalculus a ha (downSections x) := by
  choose k hk using fun x : C₀(openCube 1,ULift.{u} ℂ) => h (downSections x)
  let Φ := (cubeCalculus a ha).comp downSections
  have hk' (x) : ι (k x) = Φ x := hk x
  refine ⟨{ toFun := k, map_smul' := fun c x => hι ?_, map_zero' := hι ?_,
            map_add' := fun x y => hι ?_, map_mul' := fun x y => hι ?_,
            map_star' := fun x => hι ?_ },hk⟩
  · rw [map_smul ι,hk',hk']
    exact map_smul Φ c x
  · rw [map_zero ι,hk']
    exact map_zero Φ
  · rw [map_add ι,hk',hk',hk']
    exact map_add Φ x y
  · rw [map_mul ι,hk',hk',hk']
    exact map_mul Φ x y
  · rw [map_star ι,hk',hk']
    exact map_star Φ x

variable (τ : G → B →⋆ₐ[ℂ] B) (hτn : ∀ g b, ‖τ g b‖ = ‖b‖)
  (hτm : ∀ g h b, τ (g*h) b = τ g (τ h b))
  (β : Bost.IsometricAction ℂ G K) (hβ : ∀ g k, ι (β g k) = τ g (ι k))
  (α : Bost.IsometricAction ℂ G C₀(openCube 1,ULift.{u} ℂ)) (hα : ∀ g x, α g x = x)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
include hτn in
theorem translate_cfc_star (g : G) {a : B} (ha : IsSelfAdjoint a) {f : ℂ → ℂ}
    (hf : Continuous f) : τ g (cfc f a) = cfc f (τ g a) := by
  have : IsStarNormal a := ha.isStarNormal
  have hc : Continuous (τ g) := AddMonoidHomClass.continuous_of_bound (τ g) 1 fun b => by
    rw [one_mul]
    exact (hτn g b).le
  exact StarAlgHom.map_cfc (S:=ℂ) (τ g) f a hf.continuousOn hc

include hι hτn hτm hβ hα in
theorem exists_cubePath (W : I → Ici (1:ℝ) → B) (hsa : ∀ r t, IsSelfAdjoint (W r t))
    (hn : ∀ r t, ‖W r t‖ ≤ 9) (hcont : Continuous fun p : I × Ici (1:ℝ) => W p.1 p.2)
    (hK : ∀ (f : C₀(openCube 1,ℂ)) (r : I) (t : Ici (1:ℝ)),
      cfc (extendZero cubeCoordinate f) (W r t) ∈ range ι)
    (heq : ∀ (g : G), ∀ ε > 0, ∀ᶠ t in atTop, ∀ r, ‖τ g (W r t)-W r t‖ ≤ ε)
    (huc : ∀ ε > 0, ∀ᶠ g in 𝓝 (1:G), ∀ r t, ‖τ g (W r t)-W r t‖ ≤ ε) :
    ∃ Φ : AsymptoticMorphism α (Bost.Analytic.sectionAction (J:=I) β),
      ∀ t x r, ι (Φ.map t x r) = cfc (extendZero cubeCoordinate (downSections x)) (W r t) := by
  have hιn (k : K) : ‖ι k‖ = ‖k‖ := NonUnitalStarAlgHom.norm_map ι hι k
  choose Γ hΓ using fun r t => cubeLift_exists ι hι (ha:=hsa r t) (fun f => hK f r t)
  have hf (x : C₀(openCube 1,ULift.{u} ℂ)) :=
    continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate (downSections x)
  have hcfc (x : C₀(openCube 1,ULift.{u} ℂ)) :
      Continuous fun p : I × Ici (1:ℝ) =>
        cfc (extendZero cubeCoordinate (downSections x)) (W p.1 p.2) :=
    continuous_cfc_family hcont (fun p => hsa p.1 p.2) (R:=9) (by norm_num)
      (fun p => hn p.1 p.2) (hf x)
  have hΓc (x : C₀(openCube 1,ULift.{u} ℂ)) : Continuous fun p : I × Ici (1:ℝ) => Γ p.1 p.2 x := by
    refine (AddMonoidHomClass.isometry_of_norm ι hιn).isEmbedding.continuous_iff.mpr ?_
    exact (hcfc x).congr fun p => (hΓ p.1 p.2 x).symm
  let Φ (t : Ici (1:ℝ)) (x : C₀(openCube 1,ULift.{u} ℂ)) : C(I,K) :=
    ⟨fun r => Γ r t x,(hΓc x).comp (continuous_id.prodMk continuous_const)⟩
  have hΦn (t x) : ‖Φ t x‖ ≤ ‖x‖ := (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun r =>
    (NonUnitalStarAlgHom.norm_apply_le (Γ r t) x)
  refine ⟨{ map := Φ
            bounded := fun x => ⟨‖x‖,fun t => hΦn t x⟩
            continuous_time := fun x => ?_
            equicontinuous_orbit := ?_
            asymptotic_mul := fun x y => tendsto_const_nhds.congr fun t =>
              (sub_eq_zero.mpr (ContinuousMap.ext fun r => map_mul (Γ r t) x y)).symm
            asymptotic_add := fun x y => tendsto_const_nhds.congr fun t => by
              have h : Φ t (x+y) = Φ t x+Φ t y :=
                ContinuousMap.ext fun r => map_add (Γ r t) x y
              rw [h,add_sub_cancel_left,sub_self]
            asymptotic_smul := fun c x => tendsto_const_nhds.congr fun t =>
              (sub_eq_zero.mpr (ContinuousMap.ext fun r => map_smul (Γ r t) c x)).symm
            asymptotic_star := fun x => tendsto_const_nhds.congr fun t =>
              (sub_eq_zero.mpr (ContinuousMap.ext fun r => map_star (Γ r t) x)).symm
            asymptotic_equivariant := fun g x => ?_ },fun t x r => hΓ r t x⟩
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (hΓc x).comp (continuous_snd.prodMk continuous_fst)
  · rintro ⟨g₀,x₀⟩
    refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hm⟩ := exists_cfc_modulus (hf x₀) (show (0:ℝ) ≤ 9 by norm_num)
      (show 0 < ε/4 by positivity)
    have ht : Tendsto (fun p : G × C₀(openCube 1,ULift.{u} ℂ) => g₀⁻¹*p.1) (𝓝 (g₀,x₀))
        (𝓝 1) := by
      have h : Tendsto (fun p : G × C₀(openCube 1,ULift.{u} ℂ) => g₀⁻¹*p.1) (𝓝 (g₀,x₀))
          (𝓝 (g₀⁻¹*g₀)) := by
        exact (continuous_const.mul continuous_fst).tendsto (g₀,x₀)
      rwa [inv_mul_cancel] at h
    have hx : ∀ᶠ p : G × C₀(openCube 1,ULift.{u} ℂ) in 𝓝 (g₀,x₀), dist p.2 x₀ < ε/4 :=
      (continuous_snd.tendsto (g₀,x₀)).eventually
        (Metric.ball_mem_nhds x₀ (show 0 < ε/4 by positivity))
    filter_upwards [ht.eventually (huc δ hδ),hx] with p hp hpx
    intro t
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ ε/2 by positivity)).mpr fun r => ?_)
      (half_lt_self hε)
    change dist (β g₀ (Γ r t x₀)) (β p.1 (Γ r t p.2)) ≤ ε/2
    rw [dist_eq_norm,← sub_add_sub_cancel _ (β p.1 (Γ r t x₀))]
    have h₁ : ‖β g₀ (Γ r t x₀)-β p.1 (Γ r t x₀)‖ ≤ ε/4 := by
      rw [← hιn,map_sub,hβ,hβ]
      have he : τ p.1 (ι (Γ r t x₀)) = τ g₀ (τ (g₀⁻¹*p.1) (ι (Γ r t x₀))) := by
        rw [← hτm,mul_inv_cancel_left]
      rw [he,← map_sub,hτn,norm_sub_rev,hΓ,cubeCalculus_apply,
        translate_cfc_star τ hτn _ (hsa r t) (hf x₀)]
      refine hm _ _ _ ((hsa r t).map (τ (g₀⁻¹*p.1))) (hsa r t) ?_ (hn r t) (hp r t)
      rw [hτn]
      exact hn r t
    have h₂ : ‖β p.1 (Γ r t x₀)-β p.1 (Γ r t p.2)‖ ≤ ε/4 := by
      rw [← map_sub,β.norm_toMonoidHom,← map_sub]
      refine (NonUnitalStarAlgHom.norm_apply_le (Γ r t) _).trans (le_of_lt ?_)
      exact (norm_sub_rev _ _).trans_lt (by simpa only [dist_eq_norm] using hpx)
    exact (norm_add_le _ _).trans (by linarith)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hm⟩ := exists_cfc_modulus (hf x) (show (0:ℝ) ≤ 9 by norm_num) (half_pos hε)
    filter_upwards [heq g δ hδ] with t ht
    rw [dist_zero_right,hα]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).mpr fun r => ?_)
      (half_lt_self hε)
    change ‖Γ r t x-β g (Γ r t x)‖ ≤ ε/2
    rw [← hιn,map_sub,hβ,hΓ,cubeCalculus_apply,norm_sub_rev,
      translate_cfc_star τ hτn g (hsa r t) (hf x)]
    refine hm _ _ _ ((hsa r t).map (τ g)) (hsa r t) ?_ (hn r t) (ht r)
    rw [hτn]
    exact hn r t

end Bost.Amenable.HigsonKasparov
