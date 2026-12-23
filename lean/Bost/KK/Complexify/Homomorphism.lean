module

public import Bost.KK.Complexify.Cycle
public import Bost.KK.Complexify.PathData
public import Bost.KK.Relations

@[expose] public noncomputable section

open scoped Classical unitInterval
open Set Topology TopologicalSpace

namespace Bost.KK.Complexify

open Analytic

universe u v w



open Existence

variable {G : Type v} [Group G] {A B : Type u}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B] [StarModule ℝ B]
  {A' B' : Type u} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
  {L : RealForm A A'} {R : RealForm B B'}
  {α : IsometricAction ℝ G A} {β : IsometricAction ℝ G B}
  {α' : IsometricAction ℂ G A'} {β' : IsometricAction ℂ G B'}
  (hα : IsCompat (asData L) α α') (hβ : IsCompat (asData R) β β')

section Map

variable (R) {M : HilbertModule ℝ B} (U : M.V →L[ℝ] B)

def toComplex : (hilbert (asData R) M).V →L[ℂ] B' where
  toFun u := R.ι (U (hre u)) + Complex.I • R.ι (U (him u))
  map_add' x y := by
    simp only [hre_add, him_add, map_add, smul_add]
    abel
  map_smul' r x := by
    simp only [hre_smul, him_smul, map_sub U, map_add U, map_smul U, RingHom.id_apply, R.smul_mk]
    rw [add_comm (r.re • U (him x))]
  cont := by
    have hj : Continuous R.ι := (AddMonoidHomClass.isometry_of_norm R.ι R.norm_ι).continuous
    have hp := (htoProdL (D := asData R) (M := M)).continuous
    exact (hj.comp (U.continuous.comp hp.fst)).add
      ((hj.comp (U.continuous.comp hp.snd)).const_smul Complex.I)

omit [StarModule ℝ B] in
theorem toComplex_apply (x : (hilbert (asData R) M).V) :
    toComplex R U x = R.ι (U (hre x)) + Complex.I • R.ι (U (him x)) := rfl

omit [StarModule ℝ B] in
theorem toComplex_surjective (h : Function.Surjective U) : Function.Surjective (toComplex R U) := by
  intro b
  obtain ⟨x, hx⟩ := h (R.re b)
  obtain ⟨y, hy⟩ := h (R.im b)
  exact ⟨hmk x y, by rw [toComplex_apply, hre_hmk, him_hmk, hx, hy, R.decompose]⟩

omit [StarModule ℝ B] in
theorem toComplex_inner (h : ∀ v w, star (U v) * U w = M.inner v w)
    (x y : (hilbert (asData R) M).V) :
    star (toComplex R U x) * toComplex R U y = (hilbert (asData R) M).inner x y := by
  rw [toComplex_apply, toComplex_apply, R.star_mk, R.mul_mk, neg_mul, neg_mul, sub_neg_eq_add,
    ← sub_eq_add_neg, h, h, h, h, hinner_def]
  rfl

end Map

omit [CStarRing A] in
theorem isHomomorphism {f : A →⋆ₙₐ[ℝ] B} {g : A' →⋆ₙₐ[ℂ] B'} (hf : ∀ a, g (L.ι a) = R.ι (f a))
    {c : KasparovCycle.{w} α β} (hc : c.IsHomomorphismCycle f) :
    (KCycle.complexify hα hβ c).IsHomomorphismCycle g := by
  obtain ⟨U, hs, hi, ha, hp, hg, ho⟩ := hc
  refine ⟨toComplex R U, toComplex_surjective R U hs, toComplex_inner R U hi, ?_, ?_, ?_, ?_⟩
  · intro k x
    change (hilbert (asData R) c.E.hilbert).V at x
    change toComplex R U (EquivModule.cact c.E hβ k x) = β' k (toComplex R U x)
    rw [toComplex_apply, toComplex_apply, EquivModule.cact_apply, hre_cmap, him_cmap,
      EquivModule.actL_apply, EquivModule.actL_apply, ha, ha]
    exact (hβ.apply_mk k _ _).symm
  · intro a x
    change (hilbert (asData R) c.E.hilbert).V at x
    change toComplex R U (crep (D := asData R) (asData L) c.representation a x) =
      g a * toComplex R U x
    have ha' : g a = R.ι (f (L.re a)) + Complex.I • R.ι (f (L.im a)) := by
      conv_lhs => rw [← L.decompose a, map_add, map_smul, hf, hf]
    rw [ha', toComplex_apply, toComplex_apply, R.mul_mk]
    simp only [crep_apply, add_apply, smul_apply, hre_add,
      him_add, hre_smul, him_smul, hre_cmap, him_cmap, Complex.I_re, Complex.I_im, zero_smul,
      one_smul, zero_add, zero_sub, ← sub_eq_add_neg, map_sub U, map_add U, hp]
    rfl
  · change cadj (D := asData R) c.grading = 1
    rw [hg, cadj_one]
  · change cadj (D := asData R) c.operator = 0
    rw [ho, cadj_zero]

end Bost.KK.Complexify
