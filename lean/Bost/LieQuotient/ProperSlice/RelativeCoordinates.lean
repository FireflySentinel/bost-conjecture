module

public import Bost.LieQuotient.ProperSlice.QuotientChart

@[expose] public noncomputable section

open Set Filter Topology
open scoped NNReal

namespace Bost.LieQuotient.Gleason.Chart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {d : ℕ}
    {Φ : Chart G d} {N : GleasonNorm G} {D : ExpEstimates Φ N}
    {K : Subgroup G} {hK : IsClosed (K : Set G)} {P : InvariantProjection Φ K hK}
    {k : ℝ≥0} (S : SplitChart D P k) (hk : k<1)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => Φ.exponential
local notation "p" => P.p
local notation "q" => (QuotientGroup.mk : G → G ⧸ K)
local notation "qe" => (q ∘ e)

namespace CosetChart

variable (C : CosetChart P)

def restrictRadius (t : ℝ) (ht : 0<t) (hle : t≤C.radius) : CosetChart P :=
  ⟨t,ht,fun _ ha _ hb he => C.inj ⟨ha.1,ha.2.trans hle⟩ ⟨hb.1,hb.2.trans hle⟩ he⟩

theorem coordinate_eq_zero_of_not_mem {x : G ⧸ K} (hx : x ∉ C.domain) : C.coordinate x = 0 := by
  unfold coordinate
  exact dite_eq_right hx

theorem coordinate_fixed (x : G ⧸ K) : p (C.coordinate x)=C.coordinate x := by
  by_cases hx : x∈C.domain
  · exact (C.coordinate_mem hx).1
  · rw [C.coordinate_eq_zero_of_not_mem hx,map_zero]

theorem coordinate_norm (x : G ⧸ K) : ‖C.coordinate x‖≤C.radius := by
  by_cases hx : x∈C.domain
  · exact (C.coordinate_mem hx).2
  · rw [C.coordinate_eq_zero_of_not_mem hx,norm_zero]
    exact C.radius_pos.le

theorem qe_Ad (g : K) (v : E) : qe (Φ.Ad (g:G) v)=(g:G) • qe v := by
  change q (e (Φ.Ad (g:G) v))=q ((g:G)*e v)
  rw [Φ.Ad_apply,show e (Φ.adFun (g:G) v)=g*e v*(g:G)⁻¹ from Φ.adFun_spec _ _ 1]
  apply QuotientGroup.eq.mpr
  rw [show ((g:G)*e v*(g:G)⁻¹)⁻¹*((g:G)*e v)=g by group]
  exact g.property

theorem coordinate_Ad (g : K) {x : G ⧸ K} (hx : x∈C.domain)
    (hn : ‖Φ.Ad (g:G) (C.coordinate x)‖≤C.radius) :
    C.coordinate ((g:G) • x)=Φ.Ad (g:G) (C.coordinate x) := by
  have hp : p (Φ.Ad (g:G) (C.coordinate x))=Φ.Ad (g:G) (C.coordinate x) := by
    rw [P.commute,C.coordinate_fixed]
  have h := C.coordinate_qe ⟨hp,hn⟩
  rw [qe_Ad g,C.coordinate_eq hx] at h
  exact h

include S hk in
theorem relativeCoordinates (δ : ℝ) (hδ : 0<δ) :
    ∃ r>0, r≤C.radius ∧
    (∀ a b : E, ‖a‖≤r → ‖b‖≤r → q (e (-a)*e b)∈C.domain) ∧
    ∀ a a' b b' : E, ‖a‖≤r → ‖a'‖≤r → ‖b‖≤r → ‖b'‖≤r →
      p a=a → p a'=a' → p b=b → p b'=b' →
      ‖(C.coordinate (q (e (-a')*e b'))-(b'-a'))-
        (C.coordinate (q (e (-a)*e b))-(b-a))‖ ≤
      ‖p‖*(δ+((k:ℝ)/(1-(k:ℝ)))*(1+δ))*(‖a'-a‖+‖b'-b‖) := by
  obtain ⟨r,hr,hrD,_,hprod⟩ := D.exists_log_mul_error_lipschitz δ hδ
  obtain ⟨ε,hε,hsmall⟩ := S.exists_good_small hk (C.radius/(1+‖p‖)) (div_pos C.radius_pos (by positivity))
  let t := min (min r C.radius) (ε/(4*D.b))
  have ht : 0<t := lt_min (lt_min hr C.radius_pos) (div_pos hε (mul_pos (by norm_num) D.hb))
  have htr : t≤r := (min_le_left _ _).trans (min_le_left _ _)
  have htC : t≤C.radius := (min_le_left _ _).trans (min_le_right _ _)
  have htε := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) D.hb)).mp
    (min_le_right (min r C.radius) (ε/(4*D.b)))
  have hgood (a b : E) (ha : ‖a‖≤t) (hb : ‖b‖≤t) :
      S.good (e (-a)*e b) ∧ ‖p (S.inverseVec hk (e (-a)*e b))‖≤C.radius := by
    have hna : ‖-a‖≤D.r := by rw [norm_neg]; linarith [D.radius_le,D.hr]
    have hnb : ‖b‖≤D.r := by linarith [D.radius_le,D.hr]
    have hng := N.nrm_mul_le (e (-a)) (e b)
    have h1 := D.nrm_exp_le hna
    have h2 := D.nrm_exp_le hnb
    rw [norm_neg] at h1
    obtain ⟨hg,hv⟩ := hsmall (e (-a)*e b) (by
      nlinarith [mul_le_mul_of_nonneg_left ha D.hb.le,mul_le_mul_of_nonneg_left hb D.hb.le])
    refine ⟨hg,?_⟩
    have hp := P.p.le_opNorm (S.inverseVec hk (e (-a)*e b))
    have h := (le_div_iff₀ (by positivity : 0<1+‖p‖)).mp hv
    nlinarith [norm_nonneg (S.inverseVec hk (e (-a)*e b))]
  refine ⟨t,ht,htC,fun a b ha hb => C.mem_domain_of_factor S hk (hgood a b ha hb).1 (hgood a b ha hb).2,
    fun a a' b b' ha ha' hb hb' hpa hpa' hpb hpb' => ?_⟩
  let g := e (-a)*e b
  let h := e (-a')*e b'
  let z := D.log g
  let w := D.log h
  let M := ‖a'-a‖+‖b'-b‖
  have hg := hgood a b ha hb
  have hh := hgood a' b' ha' hb'
  have h₁ := hprod (-a) (-a') b b' ((norm_neg _).trans_le (ha.trans htr))
    ((norm_neg _).trans_le (ha'.trans htr)) (hb.trans htr) (hb'.trans htr)
  rw [show -a'+b'=b'-a' by abel,show -a+b=b-a by abel,
    show -a' - -a = -(a'-a) by abel,norm_neg] at h₁
  have h₁' : ‖(w-(b'-a'))-(z-(b-a))‖≤δ*M := h₁
  have h₂ : ‖w-z‖≤(1+δ)*M := by
    rw [show w-z=(w-(b'-a')-(z-(b-a)))+((b'-b)-(a'-a)) by abel]
    calc
      _ ≤ ‖(w-(b'-a'))-(z-(b-a))‖+‖(b'-b)-(a'-a)‖ := norm_add_le _ _
      _ ≤ δ*M+(‖b'-b‖+‖a'-a‖) := add_le_add h₁' (norm_sub_le _ _)
      _ = _ := by dsimp only [M]; ring
  have hi := S.near.inverse_error_bound S.R_pos.le hk hh.1.2 hg.1.2
  let v := S.inverseVec hk h
  let u := S.inverseVec hk g
  have hi' : ‖(v-w)-(u-z)‖≤((k:ℝ)/(1-(k:ℝ)))*‖w-z‖ := hi
  have heh : C.coordinate (q h) = p v := C.coordinate_factor S hk hh.1 hh.2
  have heg : C.coordinate (q g) = p u := C.coordinate_factor S hk hg.1 hg.2
  have hLin : p ((v-(b'-a'))-(u-(b-a))) = (p v-(b'-a'))-(p u-(b-a)) := by
    simp only [_root_.map_sub,hpb',hpa',hpb,hpa]
  change ‖(C.coordinate (q h)-(b'-a'))-(C.coordinate (q g)-(b-a))‖≤_
  rw [heh,heg,← hLin,
    show (v-(b'-a'))-(u-(b-a))=(v-w-(u-z))+(w-(b'-a')-(z-(b-a))) by abel]
  have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
  have hrat : 0≤(k:ℝ)/(1-(k:ℝ)) := div_nonneg k.property (sub_nonneg.mpr hk'.le)
  refine (P.p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hi'.trans (mul_le_mul_of_nonneg_left h₂ hrat)) h₁')) (norm_nonneg p) |>.trans_eq ?_)
  dsimp only [M]
  ring

end CosetChart
end Bost.LieQuotient.Gleason.Chart
