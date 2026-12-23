module

public import Bost.Amenable.Asymptotic.CentralMorphism
public import Definitions.Statement.OpenCube

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction Topology
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement OAI.Pureness

def cubeCoordinate (x : openCube 1) : ℝ := x.val 0

theorem mem_openCube_one (y : Fin 1 → I) : y ∈ openCube 1 ↔ 0 < (y 0 : ℝ) ∧ (y 0 : ℝ) < 1 := by
  change (¬ ∃ i, y i = 0 ∨ y i = 1) ↔ _
  rw [Fin.exists_fin_one, not_or, unitInterval.coe_pos, unitInterval.coe_lt_one,
    unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]

theorem isOpen_openCube_one : IsOpen (openCube 1) := by
  have h : openCube 1 = (fun y : Fin 1 → I => (y 0 : ℝ)) ⁻¹' Ioo 0 1 :=
    Set.ext mem_openCube_one
  rw [h]
  exact isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply 0))

theorem range_cubeCoordinate : range cubeCoordinate = Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ fun r hr => ?_
  · rintro _ ⟨x, rfl⟩
    exact (mem_openCube_one x.val).mp x.property
  · exact ⟨⟨fun _ => ⟨r, hr.1.le, hr.2.le⟩, (mem_openCube_one _).mpr hr⟩, rfl⟩

theorem isOpenEmbedding_cubeCoordinate : IsOpenEmbedding cubeCoordinate := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))
    (fun x y h => Subtype.ext (funext fun i => ?_)) fun U hU => ?_
  · rw [Subsingleton.elim i 0]
    exact Subtype.ext h
  · obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    have hc : Continuous fun r : ℝ => (fun _ : Fin 1 => projIcc (0 : ℝ) 1 zero_le_one r) :=
      continuous_pi fun _ => continuous_projIcc
    have h : cubeCoordinate '' (Subtype.val ⁻¹' V) =
        Ioo 0 1 ∩ (fun r : ℝ => (fun _ : Fin 1 => projIcc (0 : ℝ) 1 zero_le_one r)) ⁻¹' V := by
      have hp (x : openCube 1) :
          (fun _ : Fin 1 => projIcc (0 : ℝ) 1 zero_le_one (cubeCoordinate x)) = x.val :=
        funext fun i => by
          rw [Subsingleton.elim i 0]
          exact projIcc_val zero_le_one (x.val 0)
      refine Subset.antisymm ?_ fun r hr => ?_
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨(mem_openCube_one x.val).mp x.property, ?_⟩
        rw [mem_preimage, hp]
        exact hx
      · have hr' : r ∈ range cubeCoordinate := by
          rw [range_cubeCoordinate]
          exact hr.1
        obtain ⟨x, rfl⟩ := hr'
        refine ⟨x, ?_, rfl⟩
        have h := hr.2
        rwa [mem_preimage, hp] at h
    rw [h]
    exact isOpen_Ioo.inter (hV.preimage hc)

theorem zero_notMem_range_cubeCoordinate : (0 : ℝ) ∉ range cubeCoordinate := by
  rw [range_cubeCoordinate]
  exact fun h => lt_irrefl _ h.1

theorem one_notMem_range_cubeCoordinate : (1 : ℝ) ∉ range cubeCoordinate := by
  rw [range_cubeCoordinate]
  exact fun h => lt_irrefl _ h.2

variable {G J M A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [NonUnitalCStarAlgebra J] [CStarAlgebra M] [NonUnitalCStarAlgebra A]

local notation "T" => Set.Ici (1 : ℝ)

theorem exists_centralAsymptoticMorphism (αJ : IsometricAction ℂ G J) [αJ.StronglyContinuous]
    (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)
    (hι : Function.Injective ι) (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) (s : A → M)
    (hsc : ∀ a, Continuous fun g : G => αM g (s a))
    (hmul : ∀ a b, s (a * b) - s a * s b ∈ range ι)
    (hadd : ∀ a b, s (a + b) - (s a + s b) ∈ range ι)
    (hsmul : ∀ (c : ℂ) a, s (c • a) - c • s a ∈ range ι)
    (hstar : ∀ a, s (star a) - star (s a) ∈ range ι)
    (αA : IsometricAction ℂ G A) (hsg : ∀ g a, αM g (s a) - s (αA g a) ∈ range ι)
    (u : QuasicentralUnit αJ ι (range s)) :
    ∃ φ : AsymptoticMorphism (suspensionAction αA 1) αJ,
      ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
        ι (φ.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (ι (u.unit t)) * s a) atTop (𝓝 0) := by
  have : LocallyCompactSpace (openCube 1) := isOpen_openCube_one.locallyCompactSpace
  obtain ⟨F, hFc, hFr, hFm, hFa, hFs, hFst, hFg, hFe⟩ :=
    exists_centralHom (A := A) (X := openCube 1) αJ αM ι hι hideal hιg s hsc hmul hadd hsmul hstar
      αA hsg u cubeCoordinate isOpenEmbedding_cubeCoordinate zero_notMem_range_cubeCoordinate
      one_notMem_range_cubeCoordinate
  have hιn (k : J) : ‖ι k‖ = ‖k‖ := NonUnitalStarAlgHom.norm_map ι hι k
  have hιi : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hιn
  choose φ hφ using hFr
  have hlim (z : contFns αM) (hz : z ∈ (vanishing αM).ideal) (ψ : T → J)
      (h : ∀ t, ι (ψ t) = z.val t) : Tendsto ψ atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h' := ((mem_vanishing αM _).mp hz).norm
    rw [norm_zero] at h'
    exact h'.congr fun t => by rw [← h, hιn]
  refine ⟨{ map := fun t x => φ x t
            bounded := fun x => ⟨‖F x‖, fun t => ?_⟩
            continuous_time := fun x => ?_
            equicontinuous_orbit := ?_
            asymptotic_mul := fun x y => hlim _ (hFm x y) _ fun t => ?_
            asymptotic_add := fun x y => hlim _ (hFa x y) _ fun t => ?_
            asymptotic_smul := fun c x => hlim _ (hFs c x) _ fun t => ?_
            asymptotic_star := fun x => hlim _ (hFst x) _ fun t => ?_
            asymptotic_equivariant := fun g x =>
              hlim _ (hFg g x (suspensionAction αA 1 g x) fun y => rfl) _ fun t => ?_ },
          fun f a => ?_⟩
  · rw [← hιn, hφ]
    exact (F x).val.norm_coe_le_norm t
  · refine hιi.isEmbedding.continuous_iff.mpr ?_
    exact (F x).val.continuous.congr fun t => (hφ x t).symm
  · have hS : Continuous fun p : G × Susp 1 A => translateFun αM p.1 (F p.2).val := by
      refine continuous_iff_continuousAt.mpr fun p₀ => ?_
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h1 : Tendsto (fun p : G × Susp 1 A => ‖(F p.2).val - (F p₀.2).val‖) (𝓝 p₀) (𝓝 0) := by
        have h := (continuous_subtype_val.comp (hFc.comp continuous_snd)).tendsto p₀
        exact tendsto_iff_norm_sub_tendsto_zero.mp h
      have h2 : Tendsto (fun p : G × Susp 1 A =>
          ‖translateFun αM p.1 (F p₀.2).val - translateFun αM p₀.1 (F p₀.2).val‖) (𝓝 p₀) (𝓝 0) := by
        have h : Continuous fun g : G => translateFun αM g (F p₀.2).val := (F p₀.2).property
        exact tendsto_iff_norm_sub_tendsto_zero.mp ((h.comp continuous_fst).tendsto p₀)
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) h3
      refine (norm_sub_le_norm_sub_add_norm_sub _ (translateFun αM p.1 (F p₀.2).val) _).trans ?_
      rw [norm_translateFun_sub]
    refine fun p₀ => Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hS.tendsto p₀) ε hε] with p hp t
    have h (p : G × Susp 1 A) : ι (αJ p.1 (φ p.2 t)) = translateFun αM p.1 (F p.2).val t := by
      rw [hιg, hφ]
      rfl
    rw [← hιi.dist_eq, h, h, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hp
  · rw [map_sub, map_mul, hφ, hφ, hφ]
    rfl
  · rw [map_sub, map_sub, hφ, hφ, hφ, sub_sub]
    rfl
  · rw [map_sub, map_smul, hφ, hφ]
    rfl
  · rw [map_sub, map_star, hφ, hφ]
    rfl
  · rw [map_sub, hιg, hφ, hφ]
    rfl
  · exact (hFe f a).congr fun t => by rw [hφ]

end Bost.Asymptotic
