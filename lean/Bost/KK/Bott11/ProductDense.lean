module

public import Bost.KK.Bott11.ProductAlpha
public import Bost.KK.Bott11.Plane.Essential

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal Suspension

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "N" => HilbertTensor.hilb M H
local notation "W" => C₀(Plane.Euc, B₀)

local instance productDenseFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance productDenseStar : StarRing (N).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable N

attribute [local irreducible] rho flipOp diracValue

def planeElement (e o : W) (he : mirrorCLM e = e) (ho : mirrorCLM o = -o) : sub X :=
  ⟨{ toFun := fun t => (form X).ι (e (toPlane t)) + Complex.I • (form X).ι (o (toPlane t))
     continuous_toFun := by
       have hι : Continuous (form X).ι :=
         (AddMonoidHomClass.isometry_of_norm (form X).ι (form X).norm_ι).continuous
       exact (hι.comp (e.continuous.comp toPlane.continuous)).add
         ((hι.comp (o.continuous.comp toPlane.continuous)).const_smul Complex.I)
     zero_at_infty' := by
       have hι : Continuous (form X).ι :=
         (AddMonoidHomClass.isometry_of_norm (form X).ι (form X).norm_ι).continuous
       have h (u : W) : Filter.Tendsto (fun t => (form X).ι (u (toPlane t)))
           (Filter.cocompact (ℝ × ℝ)) (nhds 0) := by
         have h0 := hι.tendsto 0
         rw [map_zero] at h0
         exact h0.comp (u.zero_at_infty'.comp toPlane.isClosedEmbedding.tendsto_cocompact)
       have := (h e).add ((h o).const_smul Complex.I)
       rwa [smul_zero, add_zero] at this }, fun x y => by
    have hm : toPlane (x, -y) = Plane.mirror (toPlane (x, y)) := (mirror_toPlane x y).symm
    have he' : e (Plane.mirror (toPlane (x, y))) = e (toPlane (x, y)) :=
      DFunLike.congr_fun he (toPlane (x, y))
    have ho' : o (Plane.mirror (toPlane (x, y))) = -o (toPlane (x, y)) :=
      DFunLike.congr_fun ho (toPlane (x, y))
    change (form X).ι (e (toPlane (x, -y))) + Complex.I • (form X).ι (o (toPlane (x, -y))) =
      (form X).conj ((form X).ι (e (toPlane (x, y))) + Complex.I • (form X).ι (o (toPlane (x, y))))
    rw [hm, he', ho', Existence.RealForm.conj, (form X).re_mk, (form X).im_mk]⟩

theorem evenPart_planeElement (e o : W) (he : mirrorCLM e = e) (ho : mirrorCLM o = -o) :
    evenPart X (planeElement X e o he ho) = e :=
  ZeroAtInftyContinuousMap.ext fun s => by
    rw [evenPart_apply]
    change (form X).re ((form X).ι (e (toPlane (toPlane.symm s))) +
      Complex.I • (form X).ι (o (toPlane (toPlane.symm s)))) = e s
    rw [(form X).re_mk, toPlane.apply_symm_apply]

theorem oddPart_planeElement (e o : W) (he : mirrorCLM e = e) (ho : mirrorCLM o = -o) :
    oddPart X (planeElement X e o he ho) = o :=
  ZeroAtInftyContinuousMap.ext fun s => by
    rw [oddPart_apply]
    change (form X).im ((form X).ι (e (toPlane (toPlane.symm s))) +
      Complex.I • (form X).ι (o (toPlane (toPlane.symm s)))) = o s
    rw [(form X).im_mk, toPlane.apply_symm_apply]

theorem rho_mem_span_pi (g : W) (z : (N).V) :
    rho X g z ∈ Submodule.span ℝ (range fun p : sub X × (N).V => diracValue X p.1 p.2) := by
  let a : W := (2⁻¹ : ℝ) • (g + mirrorCLM g)
  let b : W := (2⁻¹ : ℝ) • (g - mirrorCLM g)
  have ha : mirrorCLM a = a := by
    simp only [a, map_smul, map_add, mirrorCLM_mirrorCLM, add_comm]
  have hb : mirrorCLM b = -b := by
    simp only [b, map_smul, map_sub, mirrorCLM_mirrorCLM, ← smul_neg, neg_sub]
  have hab : g = a + b := by
    simp only [a, b, ← smul_add]
    rw [add_add_sub_cancel, ← two_smul ℝ g, inv_smul_smul₀ two_ne_zero]
  have h0a : mirrorCLM (0 : W) = 0 := map_zero _
  have h0b : mirrorCLM (0 : W) = -(0 : W) := by rw [neg_zero]; exact map_zero _
  have h1 : rho X a z = diracValue X (planeElement X a 0 ha h0b) z := by
    rw [diracValue, pairValue, evenPart_planeElement, oddPart_planeElement, rho_zero, zero_mul,
      add_zero]
  have h2 : rho X b z = diracValue X (planeElement X 0 b h0a hb) (flipOp X z) := by
    rw [diracValue, pairValue, evenPart_planeElement, oddPart_planeElement, rho_zero, zero_add]
    have hS := DFunLike.congr_fun (flip_flip X) z
    change flipOp X (flipOp X z) = z at hS
    change rho X b z = rho X b (flipOp X (flipOp X z))
    rw [hS]
  have h : rho X g z = rho X a z + rho X b z := by
    rw [hab, rho_add, add_apply]
  rw [h, h1, h2]
  exact add_mem (Submodule.subset_span ⟨(_, _), rfl⟩) (Submodule.subset_span ⟨(_, _), rfl⟩)

theorem diracValue_dense :
    Dense (Submodule.span ℝ (range fun p : sub X × (N).V => diracValue X p.1 p.2) : Set (N).V) := by
  let S := (Submodule.span ℝ (range fun p : sub X × (N).V => diracValue X p.1 p.2)).topologicalClosure
  have hscalar (φ : C₀(Plane.Euc, ℝ)) (v : H) (a : B₀) :
      HilbertTensor.tmul M H (Plane.rep ℝ φ.toBCF v) a ∈ S := by
    let F := HilbertTensor.tmul M H (Plane.rep ℝ φ.toBCF v)
    have hspan : Submodule.span ℝ (range fun p : B₀ × B₀ => p.1 * star p.2) ≤ S.comap F.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨b, c⟩, rfl⟩
      change F (b * star c) ∈ S
      have he : F (b * star c) = rho X (scalarCoefficientSection φ b) (HilbertTensor.tmul M H v (star c)) :=
        (rho_section_tmul X φ b v (star c)).symm
      rw [he]
      exact Submodule.le_topologicalClosure _ (rho_mem_span_pi X _ _)
    exact closure_minimal (fun z hz => hspan hz)
      ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
      (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a)
  have htmul (v : H) (a : B₀) : HilbertTensor.tmul M H v a ∈ S := by
    let F := (HilbertTensor.tmul M H).flip a
    exact closure_minimal
      (s := range (fun p : C₀(Plane.Euc, ℝ) × H => Plane.rep ℝ p.1.toBCF p.2))
      (by rintro _ ⟨⟨φ, w⟩, rfl⟩; exact hscalar φ w a)
      ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
      (Plane.dense_rep_range ℝ v)
  have hN : Dense (S : Set (N).V) := (HilbertTensor.dense_span_tmul M H).mono (Submodule.span_le.mpr
    (by rintro _ ⟨⟨v, a⟩, rfl⟩; exact htmul v a))
  exact dense_closure.mp hN

end Bost.KK.Bott11
