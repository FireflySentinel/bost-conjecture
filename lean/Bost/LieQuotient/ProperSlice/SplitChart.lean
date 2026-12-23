module

public import Bost.LieQuotient.ProperSlice.LocalProduct
public import Bost.LieQuotient.ProperSlice.Complement
public import Bost.LieQuotient.ProperSlice.NearIdentity

@[expose] public noncomputable section

open Set Filter Topology
open scoped NNReal

namespace Bost.LieQuotient.Gleason.Chart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {d : ℕ}
    {Φ : Chart G d} {N : GleasonNorm G} (D : ExpEstimates Φ N)
    {K : Subgroup G} {hK : IsClosed (K : Set G)}
    (P : InvariantProjection Φ K hK)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => Φ.exponential
local notation "p" => P.p
local notation "q" => (QuotientGroup.mk : G → G ⧸ K)

def splitMap (v : E) : E := D.log (e (p v)*e (v-p v))

structure SplitChart (k : ℝ≥0) where
  R : ℝ
  R_pos : 0<R
  R_small : R≤D.radius
  product_mem : ∀ v : E, ‖v‖≤R → e (p v)*e (v-p v)∈D.domain
  near : Bost.LieQuotient.NearIdentityOn (splitMap D P) R k

theorem nonempty_splitChart (k : ℝ≥0) (hk : 0<k) :
    Nonempty (SplitChart D P k) := by
  let δ := (k:ℝ)/(1+2*‖p‖)
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hd : 0<δ := div_pos hk' (by positivity)
  obtain ⟨r,hr,hrD,hprod,he⟩ := D.exists_log_mul_error_lipschitz δ hd
  let R := r/(1+‖p‖)
  have hR : 0<R := div_pos hr (by positivity)
  have hRr : R≤r := by
    dsimp only [R]
    rw [div_le_iff₀ (by positivity : 0<1+‖p‖)]
    nlinarith [mul_nonneg hr.le (norm_nonneg p)]
  have hvp (v : E) (hv : ‖v‖≤R) : ‖p v‖≤r := by
    have h := P.p.le_opNorm v
    have h' := (le_div_iff₀ (by positivity : 0<1+‖p‖)).mp hv
    nlinarith [norm_nonneg v]
  have hvq (v : E) (hv : ‖v‖≤R) : ‖v-p v‖≤r := by
    have h := P.p.le_opNorm v
    have h' := (le_div_iff₀ (by positivity : 0<1+‖p‖)).mp hv
    linarith [norm_sub_le v (p v)]
  refine ⟨⟨R,hR,hRr.trans hrD,fun v hv => hprod _ _ (hvp v hv) (hvq v hv),?_⟩⟩
  constructor
  · simp only [splitMap,map_zero,sub_zero,Φ.exponential_zero,mul_one]
    rw [← Φ.exponential_zero,D.log_exp (by simpa using D.radius_pos.le)]
  · intro v w hv hw
    have h := he (p w) (p v) (w-p w) (v-p v) (hvp w hw) (hvp v hv) (hvq w hw) (hvq v hv)
    rw [show p v+(v-p v)=v by abel,show p w+(w-p w)=w by abel,← map_sub] at h
    change ‖splitMap D P v-v-(splitMap D P w-w)‖≤_
    refine h.trans ?_
    rw [show v-p v-(w-p w)=(v-w)-p (v-w) by rw [map_sub]; abel]
    calc
      _ ≤ δ*(‖p (v-w)‖+(‖v-w‖+‖p (v-w)‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (norm_sub_le _ _)) hd.le
      _ ≤ δ*(‖p‖*‖v-w‖+(‖v-w‖+‖p‖*‖v-w‖)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (P.p.le_opNorm _) (add_le_add (le_refl _) (P.p.le_opNorm _))) hd.le
      _ = _ := by dsimp [δ]; field_simp; ring

namespace SplitChart

variable {D P} {k : ℝ≥0} (S : SplitChart D P k) (hk : k<1)

def good (g : G) : Prop := g∈D.domain ∧ ‖D.log g‖≤(1-(k:ℝ))*S.R

def inverseVec (g : G) : E := S.near.inverse S.R_pos.le hk (D.log g)

theorem inverse_spec {g : G} (hg : S.good g) :
    ‖S.inverseVec hk g‖≤S.R ∧ splitMap D P (S.inverseVec hk g)=D.log g :=
  S.near.inverse_spec S.R_pos.le hk hg.2

theorem factorization {g : G} (hg : S.good g) :
    e (p (S.inverseVec hk g))*e (S.inverseVec hk g-p (S.inverseVec hk g))=g := by
  have hv := S.inverse_spec hk hg
  have hp := S.product_mem _ hv.1
  calc
    _ = e (D.log (e (p (S.inverseVec hk g))*e (S.inverseVec hk g-p (S.inverseVec hk g)))) :=
      (D.exp_log hp).symm
    _ = e (D.log g) := congrArg e hv.2
    _ = _ := D.exp_log hg.1

theorem inverse_norm {g : G} (hg : S.good g) :
    ‖S.inverseVec hk g‖ ≤ ‖D.log g‖/(1-(k:ℝ)) := by
  have hv := S.inverse_spec hk hg
  have h := S.near.injectivity_bound hv.1 (show ‖(0:E)‖≤S.R by simpa using S.R_pos.le)
  rw [hv.2,S.near.1,sub_zero,sub_zero] at h
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hk))]
  simpa only [mul_comm] using h

theorem exists_good_small (s : ℝ) (hs : 0<s) :
    ∃ ε>0, ∀ g : G, N.nrm g≤ε → S.good g ∧ ‖S.inverseVec hk g‖≤s := by
  obtain ⟨ε,hε,hb⟩ := D.exists_domain_ball
  let L := 2/D.a
  have hL : 0<L := div_pos two_pos D.ha
  have hk' : 0<1-(k:ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  let t := min ε (((1-(k:ℝ))*min s S.R)/L)
  have ht : 0<t := lt_min hε (div_pos (mul_pos hk' (lt_min hs S.R_pos)) hL)
  refine ⟨t,ht,fun g hg => ?_⟩
  have hgd := hb g (hg.trans (min_le_left _ _))
  have hnorm := D.log_norm hgd
  have h := (le_div_iff₀ hL).mp (hg.trans (min_le_right _ _))
  have hlog : ‖D.log g‖≤(1-(k:ℝ))*min s S.R := by linarith
  have hgood : S.good g := ⟨hgd,hlog.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hk'.le)⟩
  refine ⟨hgood,(S.inverse_norm hk hgood).trans ?_⟩
  rw [div_le_iff₀ hk']
  exact hlog.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hk'.le).trans_eq (by ring))

end SplitChart

end Bost.LieQuotient.Gleason.Chart
