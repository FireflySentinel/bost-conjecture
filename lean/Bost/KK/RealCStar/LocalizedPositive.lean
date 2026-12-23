module

public import Bost.KK.RealCStar.PositiveParts

@[expose] public noncomputable section

namespace Bost.KK.RealCStar

variable {P C Q : Type*}
  [NormedRing P] [NormedAlgebra ℝ P] [StarRing P] [StarModule ℝ P] [CompleteSpace P] [CStarRing P]
  [Nontrivial P] [NormOneClass P]
  [NormedRing C] [NormedAlgebra ℝ C] [StarRing C] [StarModule ℝ C] [CompleteSpace C] [CStarRing C]
  [NormedRing Q] [NormedAlgebra ℝ Q] [StarRing Q]


theorem pos_map_of_starMul (hP : SpecReal P) {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [StarRing R] (f : P →⋆ₐ[ℝ] R) (hR : ∀ x : R, Pos (star x*x)) {x : P} (hx : Pos x) : Pos (f x) := by
  obtain ⟨s,hs,hss,-⟩ := hx.sqrt hP
  have he : x=star s*s := by rw [hs.1.star_eq,hss]
  rw [he,map_mul,map_star]
  exact hR _

theorem pos_of_localized {A : Type*} (hP : SpecReal P) (f : P →⋆ₐ[ℝ] C) (q : P →⋆ₐ[ℝ] Q)
    (π : A → C) (hC : ∀ [Nontrivial C], SpecReal C)
    (hStarC : ∀ x : C, Pos (star x*x)) (hStarQ : ∀ x : Q, Pos (star x*x))
    (hcomm : ∀ (p : P) (a : A), Commute (π a) (f p))
    (hzero : ∀ p : P, (∀ a, f p*π a=0) → q p=0)
    (H : P) (hH : IsSelfAdjoint H) (hpos : ∀ a, Pos (star (π a)*f H*π a)) : Pos (q H) := by
  obtain ⟨R,S,hR,hS,hRS,hz,-⟩ := exists_positiveParts hP hH
  have hr (a : A) : f R*π a=0 := by
    rcases subsingleton_or_nontrivial C with htr | hntr
    · exact Subsingleton.elim _ _
    · let : Nontrivial C := hntr
      have hRS' : f H=f S-f R := by rw [hRS,map_sub]
      have hz' : f R*f S=0 := by rw [← map_mul,hz,map_zero]
      exact negativePart_annihilates hC π (pos_map_of_starMul hP f hStarC hR)
        (pos_map_of_starMul hP f hStarC hS) hRS' hz' (hcomm R) hpos hStarC a
  have hRzero := hzero R hr
  rw [hRS,map_sub,hRzero,sub_zero]
  exact pos_map_of_starMul hP q hStarQ hS

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [StarModule ℝ D]

omit [StarModule ℝ C] [CompleteSpace C] [CStarRing C] [StarModule ℝ D] in
theorem pos_of_symm_image (q : D →⋆ₐ[ℝ] C) (hStarC : ∀ x : C, Pos (star x*x)) (H a k : D)
    (hH : IsSelfAdjoint H) (hk : q k=0)
    (hp : ∃ u : D, (1/2:ℝ) • (star a*H*a+k+star (star a*H*a+k))=star u*u) :
    Pos (star (q a)*q H*q a) := by
  let W := star a*H*a+k
  obtain ⟨u,hu⟩ := hp
  change (1/2:ℝ) • (W+star W)=star u*u at hu
  have hW : q W=star (q a)*q H*q a := by
    dsimp [W]
    rw [map_add,map_mul,map_mul,map_star,hk,add_zero]
  have hWstar : star (q W)=q W := by
    rw [hW,star_mul,star_mul,star_star,show star (q H)=q H by rw [← map_star,hH.star_eq],mul_assoc]
  have hx : q ((1/2:ℝ) • (W+star W))=q W := by
    rw [map_smul,map_add,map_star,hWstar,← two_smul ℝ,smul_smul]; norm_num
  rw [← hW,← hx,hu,map_mul,map_star]
  exact hStarC _

end Bost.KK.RealCStar
