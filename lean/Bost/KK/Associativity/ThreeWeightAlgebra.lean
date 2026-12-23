module

public import Bost.KK.Associativity.PositiveSign

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem three_square_lower {a b c : D} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hc : IsSelfAdjoint c) (hsum : a+b+c=1) :
    (1/3 : ℝ) • (1 : D) ≤ a*a+b*b+c*c := by
  let T := a*a+b*b+c*c
  have h (x y : D) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) : 0 ≤ (x-y)*(x-y) := by
    have hs : star (x-y)=x-y := by rw [star_sub,hx.star_eq,hy.star_eq]
    simpa only [hs] using star_mul_self_nonneg (x-y)
  have h₀ : 0≤(a-b)*(a-b)+(a-c)*(a-c)+(b-c)*(b-c) := add_nonneg (add_nonneg (h a b ha hb)
    (h a c ha hc)) (h b c hb hc)
  have he : (3 : ℝ) • T-1=(a-b)*(a-b)+(a-c)*(a-c)+(b-c)*(b-c) := by
    calc
      _ = (3 : ℝ) • T-(a+b+c)*(a+b+c) := by rw [hsum,one_mul]
      _ = _ := by
        simp only [T,show (3 : ℝ) = (1+1)+1 by norm_num,add_smul,one_smul]
        noncomm_ring
  have hT : (1 : D) ≤ (3 : ℝ) • T := sub_nonneg.mp (he.symm ▸ h₀)
  have h' := smul_le_smul_of_nonneg_left hT (show (0 : ℝ) ≤ 1/3 by norm_num)
  simpa only [smul_smul,show (1/3 : ℝ)*3=1 by norm_num,one_smul,T] using h'

theorem weighted_anticommutator_nonneg {a b c x y z v p : D}
    (hax : Commute a v) (hbx : Commute b v) (hcx : Commute c v)
    (h1 : 0 ≤ p*(a*(x*v+v*x))*star p)
    (h2 : 0 ≤ p*(b*(y*v+v*y))*star p)
    (h3 : 0 ≤ p*(c*(z*v+v*z))*star p) :
    0 ≤ p*((a*x+b*y+c*z)*v+v*(a*x+b*y+c*z))*star p := by
  have he : p*((a*x+b*y+c*z)*v+v*(a*x+b*y+c*z))*star p =
      p*(a*(x*v+v*x))*star p+p*(b*(y*v+v*y))*star p+p*(c*(z*v+v*z))*star p := by
    calc
      _ = p*((a*x+b*y+c*z)*v+(v*a)*x+(v*b)*y+(v*c)*z)*star p := by noncomm_ring
      _ = _ := by rw [← hax.eq,← hbx.eq,← hcx.eq]; noncomm_ring
  rw [he]
  exact add_nonneg (add_nonneg h1 h2) h3

theorem three_weight_square_lower {a b c x y z p : D} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hc : IsSelfAdjoint c) (hsum : a+b+c=1)
    (hax : Commute x a) (hay : Commute x b) (haz : Commute x c)
    (hbx : Commute y a) (hby : Commute y b) (hbz : Commute y c)
    (hcx : Commute z a) (hcy : Commute z b) (hcz : Commute z c)
    (hab : Commute b a) (hac : Commute c a) (hbc : Commute c b)
    (hx : a*(x*x-1)*star p=0) (hy : b*(y*y-1)*star p=0) (hz : c*(z*z-1)*star p=0)
    (hxy : 0 ≤ p*((a*b)*(x*y+y*x))*star p)
    (hxz : 0 ≤ p*((a*c)*(x*z+z*x))*star p)
    (hyz : 0 ≤ p*((b*c)*(y*z+z*y))*star p) :
    (1/3 : ℝ) • (p*star p) ≤ p*((a*x+b*y+c*z)*(a*x+b*y+c*z))*star p := by
  let F := a*x+b*y+c*z
  have hDiag (r v : D) (h : r*(v*v-1)*star p=0) :
      p*((r*r)*(v*v))*star p=p*(r*r)*star p := by
    have hh : p*r*(r*(v*v-1)*star p)=0 := by rw [h,mul_zero]
    apply sub_eq_zero.mp
    rwa [show p*((r*r)*(v*v))*star p - p*(r*r)*star p=p*r*(r*(v*v-1)*star p) by noncomm_ring]
  have hSq : p*(F*F)*star p =
      p*(a*a+b*b+c*c)*star p + p*((a*b)*(x*y+y*x))*star p +
        p*((a*c)*(x*z+z*x))*star p + p*((b*c)*(y*z+z*y))*star p := by
    calc
      _ = p*((a*(x*a)*x+a*(x*b)*y+a*(x*c)*z)+(b*(y*a)*x+b*(y*b)*y+b*(y*c)*z)+
        (c*(z*a)*x+c*(z*b)*y+c*(z*c)*z))*star p := by
          dsimp only [F]
          noncomm_ring
      _ = p*((a*a)*(x*x))*star p+p*((b*b)*(y*y))*star p+p*((c*c)*(z*z))*star p+
          p*((a*b)*(x*y+y*x))*star p+p*((a*c)*(x*z+z*x))*star p+p*((b*c)*(y*z+z*y))*star p := by
        rw [hax.eq,hay.eq,haz.eq,hbx.eq,hby.eq,hbz.eq,hcx.eq,hcy.eq,hcz.eq,
          ← mul_assoc a b x,← mul_assoc a c x,← mul_assoc b a y,← mul_assoc b c y,← mul_assoc c a z,← mul_assoc c b z,
          hab.eq,hac.eq,hbc.eq]
        noncomm_ring
      _ = _ := by rw [hDiag a x hx,hDiag b y hy,hDiag c z hz]; noncomm_ring
  have hLower := star_left_conjugate_le_conjugate (three_square_lower ha hb hc hsum) (star p)
  rw [star_star,mul_smul_comm,mul_one,smul_mul_assoc] at hLower
  change (1/3 : ℝ) • (p*star p) ≤ p*(F*F)*star p
  rw [hSq]
  exact ((hLower.trans (le_add_of_nonneg_right hxy)).trans (le_add_of_nonneg_right hxz)).trans
    (le_add_of_nonneg_right hyz)

end Bost.KK.Associativity
