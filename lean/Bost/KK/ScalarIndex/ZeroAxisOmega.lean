module

public import Bost.KK.ScalarIndex.Omega
public import Bost.KTheory.Matrix

@[expose] public noncomputable section

attribute [-instance] Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra

open TopologicalSpace CategoryTheory Matrix Bost.TopK Bost.Spec Bost.Finite Bost.KTheory
open scoped Classical Matrix.Norms.Operator

namespace Bost.KK.ScalarIndex

open Analytic Statement

universe u

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {X Z : Obj.{u} 𝕜 singletonGroup} {n : ℕ}

local notation "V" => BanachUnitization 𝕜 X.alg.carrier

theorem omega_ofHom_idem (φ : Z.alg.carrier →ₙₐ[𝕜] Matrix (Fin n) (Fin n) V)
    (L : NonUnitalK 𝕜 («I» := Z.alg.carrier) 0 →+ K 𝕜 V 0)
    (hL : ∀ (p : Z.alg.carrier) (hp : p*p=p) (h : φ p*φ p=φ p),
      L (idealIdempotentKZero p hp) = idemClass 𝕜 (φ p) h)
    (t : EquivHom (scalarObj.{u,0} 𝕜 singletonGroup) Z) (z : Z.alg.carrier)
    (ht : t.toHom scalarUnit = z) (hz : z*z=z) (hi : φ z*φ z=φ z) :
    L (omega Z (ofHom t)) = idemClass 𝕜 (φ z) hi := by
  subst ht
  rw [omega_hom]
  exact hL _ _ hi

theorem omega_val_of_relation [NeZero n]
    (φ : Z.alg.carrier →ₙₐ[𝕜] Matrix (Fin n) (Fin n) V) (hφ : Continuous φ)
    (j : EquivHom X Z) (hj : ∀ a, φ (j.toHom a) = (corner (𝕜 := 𝕜) n a).map (includeIdeal 𝕜))
    (a : scalarObj.{u,0} 𝕜 singletonGroup ⟶ X)
    (f g : EquivHom (scalarObj.{u,0} 𝕜 singletonGroup) Z) (h : a ≫ ofHom j = ofHom f - ofHom g)
    (zf zg : Z.alg.carrier) (hf : f.toHom scalarUnit = zf) (hzf : zf*zf=zf)
    (hg : g.toHom scalarUnit = zg) (hzg : zg*zg=zg)
    (hif : φ zf*φ zf=φ zf) (hig : φ zg*φ zg=φ zg) :
    (omega X a).val = idemClass 𝕜 (φ zf) hif - idemClass 𝕜 (φ zg) hig := by
  obtain ⟨L,hL,hcorner⟩ := exists_matrixKZeroMap_corner n φ hφ j.toHom.toNonUnitalAlgHom
    (Criterion.Haar.continuous j) hj
  have hk := congrArg (L ∘ omega Z) h
  change L (omega Z (a ≫ ofHom j)) = L (omega Z (ofHom f - ofHom g)) at hk
  rw [omega_natural, scalarKMap_ofHom, hcorner, map_sub, map_sub,
    omega_ofHom_idem φ L hL f zf hf hzf hif, omega_ofHom_idem φ L hL g zg hg hzg hig] at hk
  exact hk

end Bost.KK.ScalarIndex
