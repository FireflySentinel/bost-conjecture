module

public import Bost.KK.Descent.Factorization.CycleGraphPush
public import Bost.KK.Descent.Factorization.CycleAlgebraFullMaps
public import Bost.KK.Descent.Factorization.PushCreationAdjoint
public import Bost.KK.Associativity.CreationCorner

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal Associativity

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Y' : Obj.{u} 𝕜 G} (c : X.Cycle Y) (d : X.Cycle Y') (g : EquivHom Y Y')
  (w : KasparovCycle.PushWitness c.toKasparovCycle g.toHom d.toKasparovCycle) (s : EvenStandard c)

local notation "M" => d.E.hilbert
local notation "N" => (selfHilbertModule (𝕜:=𝕜) (B:=Y'.alg.carrier))

set_option backward.isDefEq.respectTransparency false

local instance pushMixedSourceCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance pushMixedTargetCStar : Fact (IsCStar 𝕜 Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩

theorem pushCreation_compact (e : c.E.hilbert.V) : w.T e ∈ (N).mixedCompactOperators (M) := by
  have hgen : ∃ x : ℕ → c.E.hilbert.V, Dense
      (Submodule.span 𝕜 {z : c.E.hilbert.V | ∃ n b, c.E.hilbert.right b (x n)=z} : Set c.E.hilbert.V) := c.countablyGenerated
  obtain ⟨x,hx⟩ := hgen
  let K := (N).mixedCompactOperators (M)
  let L : c.E.hilbert.V →L[𝕜] (Y'.alg.carrier →L[𝕜] (M).V) := w.T
  change L e ∈ K
  refine closedSpan_map (𝕜 := 𝕜) (U := c.E.hilbert.V) (W := Y'.alg.carrier →L[𝕜] (M).V)
    L K (Submodule.isClosed_topologicalClosure _) (S := {z : c.E.hilbert.V | ∃ n b, c.E.hilbert.right b (x n)=z}) e (hx e) ?_
  rintro _ ⟨n,b,rfl⟩
  have he : L (c.E.hilbert.right b (x n)) = (M).right.flip (L (x n) (g.toHom b)) := by
    apply ContinuousLinearMap.ext
    intro a
    change w.T (c.E.hilbert.right b (x n)) a=(M).right a (w.T (x n) (g.toHom b))
    rw [Amplify.T_balanced w.inner w.dense,w.right]
  rw [he]
  exact d.toKasparovCycle.right_mem_mixedCompact _

def cornerGamma (b : Y.alg.carrier) : (N).V →L[𝕜] (M).V := w.T (s.create b)

def cornerGammaAdj (b : Y.alg.carrier) : (M).V →L[𝕜] (N).V :=
  Amplify.pushCreationAdjoint (η:=g.toHom) (T:=w.T) (s.create b)

theorem cornerGamma_isAdjoint (b : Y.alg.carrier) (x : (N).V) (y : (M).V) :
    (M).inner (cornerGamma c d g w s b x) y=(N).inner x (cornerGammaAdj c d g w s b y) :=
  Amplify.pushCreationAdjoint_inner w.inner w.dense g.norm_le (s.create b) x y

theorem cornerGammaAdj_apply (a : Y.alg.carrier) (e : c.E.hilbert.V) (b : Y'.alg.carrier) :
    cornerGammaAdj c d g w s a (w.T e b) = g.toHom (c.E.hilbert.inner (s.create a) e) * b :=
  Amplify.pushCreationAdjoint_apply w.inner w.dense g.norm_le (s.create a) e b

theorem cornerGamma_compact (b : Y.alg.carrier) :
    cornerGamma c d g w s b ∈ (N).mixedCompactOperators (M) :=
  pushCreation_compact c d g w (s.create b)

def pushCornerAlpha (a : Y.alg.carrier) : (M).adjointable :=
  pushAmp c d g w (s.cornerData.cornerAdjHom a)

def pushCornerBeta (b : Y.alg.carrier) : (N).adjointable := Kernel.fullLeftHom Y' (g.toHom b)

theorem pushCornerAlpha_apply (a : Y.alg.carrier) (e : c.E.hilbert.V) (b : Y'.alg.carrier) :
    (pushCornerAlpha c d g w s a).val (w.T e b) = w.T (s.create (a*s.annihilate e)) b :=
  pushAmp_apply c d g w (s.cornerData.cornerAdjHom a) e b

theorem pushCornerAlpha_gamma (a b : Y.alg.carrier) :
    (pushCornerAlpha c d g w s a).val.comp (cornerGamma c d g w s b) = cornerGamma c d g w s (a*b) := by
  apply ContinuousLinearMap.ext
  intro z
  change (pushCornerAlpha c d g w s a).val (w.T (s.create b) z)=w.T (s.create (a*b)) z
  rw [pushCornerAlpha_apply,s.annihilate_create]

theorem cornerGamma_beta (a b : Y.alg.carrier) :
    (cornerGamma c d g w s a).comp (pushCornerBeta g b).val = cornerGamma c d g w s (a*b) := by
  apply ContinuousLinearMap.ext
  intro z
  change w.T (s.create a) (g.toHom b*z)=w.T (s.create (a*b)) z
  rw [← Amplify.T_balanced w.inner w.dense,s.cornerData.create_right]

theorem cornerGamma_gammaAdj (a b : Y.alg.carrier) :
    (cornerGamma c d g w s a).comp (cornerGammaAdj c d g w s (star b)) = (pushCornerAlpha c d g w s (a*b)).val := by
  apply Amplify.ext_of_T w.dense
  intro e z
  change w.T (s.create a) (cornerGammaAdj c d g w s (star b) (w.T e z)) =
    (pushCornerAlpha c d g w s (a*b)).val (w.T e z)
  rw [cornerGammaAdj_apply,s.adjoint,star_star,pushCornerAlpha_apply,← Amplify.T_balanced w.inner w.dense,
    s.cornerData.create_right,mul_assoc]

theorem cornerGammaAdj_gamma (a b : Y.alg.carrier) :
    (cornerGammaAdj c d g w s (star a)).comp (cornerGamma c d g w s b) = (pushCornerBeta g (a*b)).val := by
  apply ContinuousLinearMap.ext
  intro z
  change cornerGammaAdj c d g w s (star a) (w.T (s.create b) z)=g.toHom (a*b)*z
  rw [cornerGammaAdj_apply,s.adjoint,s.annihilate_create,star_star]

theorem pushCornerAlpha_mul (a b : Y.alg.carrier) :
    pushCornerAlpha c d g w s a * pushCornerAlpha c d g w s b = pushCornerAlpha c d g w s (a*b) := by
  unfold pushCornerAlpha
  rw [map_mul,map_mul]

theorem pushCornerBeta_mul (a b : Y.alg.carrier) : pushCornerBeta g a * pushCornerBeta g b = pushCornerBeta g (a*b) := by
  unfold pushCornerBeta
  rw [map_mul,map_mul]

theorem pushMixedExt {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {L R : (M).V →L[𝕜] W} (h : ∀ e b, L (w.T e b)=R (w.T e b)) : L=R := by
  apply ContinuousLinearMap.ext
  intro z
  have hz := Amplify.mem_of_dense w.dense ((L-R).ker) (L-R).isClosed_ker
    (fun e b => by
      change (L-R) (w.T e b)=0
      rw [sub_apply,h,sub_self]) z
  change (L-R) z=0 at hz
  exact sub_eq_zero.mp hz

theorem cornerGammaAdj_alpha (a b : Y.alg.carrier) :
    (cornerGammaAdj c d g w s (star a)).comp (pushCornerAlpha c d g w s b).val = cornerGammaAdj c d g w s (star (a*b)) := by
  apply pushMixedExt c d g w (W:=Y'.alg.carrier)
  intro e z
  change cornerGammaAdj c d g w s (star a) ((pushCornerAlpha c d g w s b).val (w.T e z)) =
    cornerGammaAdj c d g w s (star (a*b)) (w.T e z)
  rw [pushCornerAlpha_apply,cornerGammaAdj_apply,cornerGammaAdj_apply]
  simp only [s.adjoint,s.annihilate_create,star_star,mul_assoc]

theorem beta_cornerGammaAdj (a b : Y.alg.carrier) :
    (pushCornerBeta g a).val.comp (cornerGammaAdj c d g w s (star b)) = cornerGammaAdj c d g w s (star (a*b)) := by
  apply pushMixedExt c d g w (W:=Y'.alg.carrier)
  intro e z
  change g.toHom a * cornerGammaAdj c d g w s (star b) (w.T e z) =
    cornerGammaAdj c d g w s (star (a*b)) (w.T e z)
  rw [cornerGammaAdj_apply,cornerGammaAdj_apply]
  simp only [s.adjoint,star_star,map_mul,mul_assoc]

theorem cornerGamma_equivariant (k : G) (a : Y.alg.carrier) (z : Y'.alg.carrier) :
    d.E.act k (cornerGamma c d g w s a (Y'.alg.action k⁻¹ z)) = cornerGamma c d g w s (Y.alg.action k a) z := by
  change d.E.act k (w.T (s.create a) (Y'.alg.action k⁻¹ z))=w.T (s.create (Y.alg.action k a)) z
  rw [w.act,s.create_equivariant,← Y'.alg.action.mul_apply,mul_inv_cancel,Y'.alg.action.one_apply]

end Bost.KK.Factorization
