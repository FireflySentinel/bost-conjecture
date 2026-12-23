module
public import Bost.KK.BottResolvent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
@[expose] public section
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap Set
namespace Bost.KK.BottResolvent
variable {𝕜 : Type*} [RCLike 𝕜]
  {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
set_option backward.isDefEq.respectTransparency false

def WeakGraph (T K : H →L[𝕜] V) (u : H × H) (v : V × V) : Prop :=
  inner 𝕜 v.2 (T u.1) - inner 𝕜 v.1 (T u.2) = inner 𝕜 v.1 (K u.1)

omit [CompleteSpace H] [CompleteSpace V] in
theorem weakGraph_closure (T K : H →L[𝕜] V) (s : Set (H×H)) (t : Set (V×V))
    (h : ∀ u∈s, ∀ v∈t, WeakGraph T K u v) :
    ∀ u∈closure s, ∀ v∈closure t, WeakGraph T K u v := by
  intro u hu v hv
  have hclosed (v : V×V) : IsClosed {u : H×H | WeakGraph T K u v} :=
    isClosed_eq ((continuous_const.inner (T.continuous.comp continuous_fst)).sub
      (continuous_const.inner (T.continuous.comp continuous_snd))) (continuous_const.inner (K.continuous.comp continuous_fst))
  have hclosed' : IsClosed {v : V×V | WeakGraph T K u v} :=
    isClosed_eq ((continuous_snd.inner continuous_const).sub (continuous_fst.inner continuous_const))
      (continuous_fst.inner continuous_const)
  exact closure_minimal (fun v hv => closure_minimal (fun u hu => h u hu v hv) (hclosed v) hu) hclosed' hv

omit [CompleteSpace H] in
theorem identity_of_weak (r : ℝ) (Q₁ R₁ : H →L[𝕜] H) (Q₂ R₂ : V →L[𝕜] V)
    (T K : H →L[𝕜] V) (hQ₂ : IsSelfAdjoint Q₂) (hR₂ : IsSelfAdjoint R₂)
    (hQ : ∀ x y, WeakGraph T K (Q₁ x,R₁ x) (Q₂ y,R₂ y))
    (hR : ∀ x y, WeakGraph T K (R₁ x,(1-(r:𝕜) • Q₁) x) (R₂ y,(1-(r:𝕜) • Q₂) y)) :
    R₂.comp T - T.comp R₁ =
      (r:𝕜) • Q₂.comp (K.comp Q₁) - R₂.comp (K.comp R₁) := by
  have hQ₂' := isSelfAdjoint_iff_isSymmetric.mp hQ₂
  have hR₂' := isSelfAdjoint_iff_isSymmetric.mp hR₂
  have hs : IsSelfAdjoint ((1:V →L[𝕜] V)-(r:𝕜) • Q₂) := by
    rw [isSelfAdjoint_iff]
    simp [star_sub,star_smul,hQ₂.star_eq,RCLike.star_def]
  have hs' := isSelfAdjoint_iff_isSymmetric.mp hs
  have eqQ (a b : V) : inner 𝕜 (Q₂ a) b = inner 𝕜 a (Q₂ b) := hQ₂' a b
  have eqR (a b : V) : inner 𝕜 (R₂ a) b = inner 𝕜 a (R₂ b) := hR₂' a b
  have eqS (a b : V) : inner 𝕜 ((1-(r:𝕜) • Q₂) a) b = inner 𝕜 a ((1-(r:𝕜) • Q₂) b) := hs' a b
  apply identity
  · ext1 x
    apply ext_inner_left 𝕜
    intro y
    have he := hQ x y
    simp only [WeakGraph] at he
    change inner 𝕜 y (Q₂ (K (Q₁ x))) =
      inner 𝕜 y (R₂ (T (Q₁ x))-Q₂ (T (R₁ x)))
    rw [inner_sub_right,← eqQ,← eqR,← eqQ]
    exact he.symm
  · ext1 x
    apply ext_inner_left 𝕜
    intro y
    have he := hR x y
    simp only [WeakGraph] at he
    change inner 𝕜 y (R₂ (K (R₁ x))) =
      inner 𝕜 y ((1-(r:𝕜) • Q₂) (T (R₁ x))-R₂ (T ((1-(r:𝕜) • Q₁) x)))
    rw [inner_sub_right,← eqR,← eqS,← eqR]
    exact he.symm

end Bost.KK.BottResolvent
