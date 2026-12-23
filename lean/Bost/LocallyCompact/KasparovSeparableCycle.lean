module

public import Bost.LocallyCompact.KasparovSeparableData
public import Bost.Analytic.HilbertModuleStageGeneration
public import Bost.KK.Descent.PushWitness
public import Bost.Analytic.KasparovCoefficientEquiv

@[expose] public noncomputable section
open Set Topology TopologicalSpace

namespace Bost.Analytic

open Statement KK.RealCStar


variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]

theorem HilbertModule.right_closure (M : HilbertModule 𝕜 B) (hB : IsCStar 𝕜 B) (x : M.V) :
    x ∈ closure (range fun b => M.right b x) := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
  have : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ B B := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ B B := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
  obtain ⟨b,hb⟩ := M.inner_positive x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y,hy⟩ := exists_near_mul_star (isCStar_real hB) b (δ := ε^2) (by positivity)
  refine ⟨_,⟨star y,rfl⟩,?_⟩
  rw [dist_eq_norm]
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp
  have hx : M.inner (x - M.right (star y) x) x = star (b-b*star y) * b := by
    rw [← M.inner_star x, M.inner_sub_right, M.inner_right, star_sub, star_mul, M.inner_star,
      hb, star_sub, star_mul]
    noncomm_ring
  rw [← M.inner_norm,M.inner_sub_right,M.inner_right,hx,mul_assoc,← mul_sub,
    CStarRing.norm_star_mul_self]
  nlinarith

variable {G A : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B]
  [SMulCommClass ℝ B B] [StarModule ℝ B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  {c : ContinuousKasparovCycle α β}

local instance (D : NonUnitalStarSubalgebra 𝕜 B) : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

omit [SecondCountableTopology G] [CStarRing A] in
theorem restriction_countable (hB : IsCStar 𝕜 B) (D : NonUnitalStarSubalgebra 𝕜 B)
    (hD : IsClosed (D : Set B)) (d : c.toKasparovCycle.RestrictionData D)
    {W : Set c.E.hilbert.V} (hW : W.Countable)
    (hV : d.V = c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D W)) :
    d.hilbert.CountablyGenerated := by
  have : CompleteSpace D := hD.completeSpace_coe
  exact c.E.hilbert.countablyGenerated_restrictCoefficients D d.V d.right d.inner d.closed d.positive W hW hV
    (fun x => d.hilbert.right_closure (closed_isCStar D hD hB) x)

variable {D : NonUnitalStarSubalgebra 𝕜 B} {δ : IsometricAction 𝕜 G D}
    [δ.StronglyContinuous] (d : c.toKasparovCycle.RestrictionData D)
    (hδ : ∀ g b, (δ g b).val = β g b.val) (hc : d.hilbert.CountablyGenerated)
    {T : Type*} [NonUnitalNormedRing T] [NormedSpace 𝕜 T] [StarRing T] [CStarRing T]
    [StarModule 𝕜 T] {τ : IsometricAction 𝕜 G T} (e : IsometricStarAlgebraEquiv 𝕜 D T)
    (he : ∀ g b, e.toLinearIsometryEquiv (δ g b) = τ g (e.toLinearIsometryEquiv b))
    (ι : T →⋆ₙₐ[𝕜] B) (hι : ∀ t : D, ι (e.toLinearIsometryEquiv t) = t.val)

def restrictChange : ContinuousKasparovCycle α τ :=
  (c.restrictCycle d hδ hc).changeCoefficients e he

def restrictCreation : d.V →L[𝕜] B →L[𝕜] c.E.hilbert.V :=
  c.E.hilbert.right.flip.comp d.V.subtypeL

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SecondCountableTopology G]
    [CStarRing A] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] [StarModule ℝ B] in
theorem restrictCreation_dense (v : ℕ → c.E.hilbert.V) (hv : ∀ n, v n ∈ d.V)
    (hd : Dense (Submodule.span 𝕜 {z | ∃ n b, c.E.hilbert.right b (v n) = z} : Set c.E.hilbert.V)) :
    Dense (Submodule.span 𝕜 (range fun p : d.V × B => restrictCreation d p.1 p.2) :
      Set c.E.hilbert.V) := by
  refine hd.mono (Submodule.span_mono ?_)
  rintro _ ⟨n,b,rfl⟩
  exact ⟨(⟨v n,hv n⟩,b),rfl⟩

def restrictPush (v : ℕ → c.E.hilbert.V) (hv : ∀ n, v n ∈ d.V)
    (hd : Dense (Submodule.span 𝕜 {z | ∃ n b, c.E.hilbert.right b (v n) = z} : Set c.E.hilbert.V)) :
    KasparovCycle.PushWitness (restrictChange d hδ hc e he).toKasparovCycle ι
      c.toKasparovCycle where
  T := restrictCreation d
  inner x y b b' := by
    change c.E.hilbert.inner (c.E.hilbert.right b x.val) (c.E.hilbert.right b' y.val) =
      star b * (ι (e.toLinearIsometryEquiv (d.hilbert.inner x y)) * b')
    rw [c.E.hilbert.inner_right_left,c.E.hilbert.inner_right,hι]
    rfl
  right x a b := c.E.hilbert.right_mul a b x.val
  dense := restrictCreation_dense d v hv hd
  rep a x b := (c.representation_star a).rightLinear x.val b
  grading x b := (c.E.hilbert.isAdjoint_star c.grading).rightLinear x.val b
  act g x b := c.E.act_right g x.val b
  operator x b := (c.E.hilbert.isAdjoint_star c.operator).rightLinear x.val b

end Bost.Analytic
