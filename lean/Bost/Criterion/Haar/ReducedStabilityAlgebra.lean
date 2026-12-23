module

public import Bost.Criterion.Haar.UntwistCorner
public import Bost.Criterion.Haar.ReducedUntwistK

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact

def KBijective {R S : Type*} [NonUnitalNormedRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] [NonUnitalNormedRing S] [NormedSpace ℂ S] [IsScalarTower ℂ S S]
    [SMulCommClass ℂ S S] [BottData ℂ] [NeZero (BottData.d ℂ)] (f : R →ₙₐ[ℂ] S) (j : ℤ) : Prop :=
  ∀ hf : Continuous f, Function.Bijective (nonUnitalKComparisonMap f hf j)

variable {L A B C : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalNormedRing C] [NormedSpace ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
  (f : A →ₙₐ[ℂ] B) (g : B →ₙₐ[ℂ] C) (h : A →ₙₐ[ℂ] C)
  (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)

include hf hg hh in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] in
theorem denseComposite_eq (q : L → A) (hq : DenseRange q)
    (he : ∀ x, g (f (q x)) = h (q x)) : g.comp f = h :=
  NonUnitalAlgHom.ext (congrFun (hq.equalizer (hg.comp hf) hh (funext he)))

variable [BottData ℂ] [NeZero (BottData.d ℂ)] (j : ℤ)

theorem comparison_comp_bijective
    (hF : Function.Bijective (nonUnitalKComparisonMap f hf j))
    (hG : Function.Bijective (nonUnitalKComparisonMap g hg j)) :
    Function.Bijective (nonUnitalKComparisonMap (g.comp f) (hg.comp hf) j) := by
  rw [nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)]
  exact hG.comp hF

theorem comparison_first_bijective (he : g.comp f = h)
    (hG : Function.Bijective (nonUnitalKComparisonMap g hg j))
    (hH : Function.Bijective (nonUnitalKComparisonMap h hh j)) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) := by
  have hK := (nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    (nonUnitalKComparisonMap_congr j he (hg.comp hf) hh)
  exact bijective_composite (nonUnitalKComparisonMap f hf j) (nonUnitalKComparisonMap g hg j)
    (nonUnitalKComparisonMap h hh j) hK hG hH

theorem comparison_second_bijective (he : g.comp f = h)
    (hF : Function.Bijective (nonUnitalKComparisonMap f hf j))
    (hH : Function.Bijective (nonUnitalKComparisonMap h hh j)) :
    Function.Bijective (nonUnitalKComparisonMap g hg j) := by
  have hK := (nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    (nonUnitalKComparisonMap_congr j he (hg.comp hf) hh)
  rw [← hK] at hH
  exact (Function.Bijective.of_comp_iff (nonUnitalKComparisonMap g hg j) hF).mp hH

section MatrixCorner

variable {X Y Z : Type*} [NonUnitalNormedRing X] [NormedSpace ℂ X] [CompleteSpace X]
  [IsScalarTower ℂ X X] [SMulCommClass ℂ X X]
  [NonUnitalNormedRing Y] [NormedSpace ℂ Y] [CompleteSpace Y] [StarRing Y]
  [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y]
  [NonUnitalNormedRing Z] [NormedSpace ℂ Z] [StarRing Z]
  [IsScalarTower ℂ Z Z] [SMulCommClass ℂ Z Z]
  {ι : Type*} (M : MatrixFamily ℂ X Y ι) (e : IsometricStarAlgebraEquiv ℂ Z Y)
  (p : ι) (hs : M.Spans)

include hs in
theorem matrixUntwistCorner_bijective (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap
      ((isometricStarBackward e).comp (M.atCorner p))
      ((continuous_isometricStarBackward e).comp (M.continuous_atCorner p)) j) :=
  comparison_comp_bijective (M.atCorner p) (isometricStarBackward e)
    (M.continuous_atCorner p) (continuous_isometricStarBackward e) j
    (M.atCorner_bijective p hs j) (isometricStarBackward_K_bijective e j)

include hs in
theorem matrixFixedCorner_bijective (f : X →ₙₐ[ℂ] Z) (hf : Continuous f)
    (h : (isometricStarForward e).comp f = M.atCorner p) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) :=
  comparison_first_bijective f (isometricStarForward e) (M.atCorner p)
    hf (continuous_isometricStarForward e) (M.continuous_atCorner p) j h
    (isometricStarForward_K_bijective e j) (M.atCorner_bijective p hs j)

include hs in
theorem matrixFixedCorner_KBijective (f : X →ₙₐ[ℂ] Z)
    (h : (isometricStarForward e).comp f = M.atCorner p) (j : ℤ) : KBijective f j :=
  fun hf => matrixFixedCorner_bijective M e p hs f hf h j

variable {Y' Z' : Type*} [NonUnitalNormedRing Y'] [NormedSpace ℂ Y'] [CompleteSpace Y'] [StarRing Y']
  [IsScalarTower ℂ Y' Y'] [SMulCommClass ℂ Y' Y']
  [NonUnitalNormedRing Z'] [NormedSpace ℂ Z'] [StarRing Z'] [IsScalarTower ℂ Z' Z'] [SMulCommClass ℂ Z' Z']
  {κ : Type*} (N : MatrixFamily ℂ X Y' κ) (d : IsometricStarAlgebraEquiv ℂ Z' Y')
  (q : κ) (ht : N.Spans)

include hs ht in
theorem matrixCornerInclusion_bijective (f : Z →ₙₐ[ℂ] Z') (hf : Continuous f)
    (h : f.comp ((isometricStarBackward e).comp (M.atCorner p)) =
      (isometricStarBackward d).comp (N.atCorner q)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) :=
  comparison_second_bijective ((isometricStarBackward e).comp (M.atCorner p)) f
    ((isometricStarBackward d).comp (N.atCorner q))
    ((continuous_isometricStarBackward e).comp (M.continuous_atCorner p)) hf
    ((continuous_isometricStarBackward d).comp (N.continuous_atCorner q)) j h
    (matrixUntwistCorner_bijective M e p hs j) (matrixUntwistCorner_bijective N d q ht j)

include hs ht in
theorem matrixCornerInclusion_KBijective (f : Z →ₙₐ[ℂ] Z')
    (h : f.comp ((isometricStarBackward e).comp (M.atCorner p)) =
      (isometricStarBackward d).comp (N.atCorner q)) (j : ℤ) : KBijective f j :=
  fun hf => matrixCornerInclusion_bijective M e p hs N d q ht f hf h j

end MatrixCorner

end Bost.Criterion.Haar
