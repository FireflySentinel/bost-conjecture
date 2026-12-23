module

public import Bost.LieQuotient.ProperSlice.SplitChart
public import Mathlib.Topology.Algebra.ProperAction.Basic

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

include hk in
theorem SplitChart.exists_transversal_injective :
    ∃ s>0, s≤S.R ∧
      ∀ a b : E, p a=a → p b=b → ‖a‖≤s → ‖b‖≤s → qe a=qe b → a=b := by
  have hS : Metric.closedBall (0:E) (S.R/2) ∈ 𝓝 (0:E) :=
    Metric.closedBall_mem_nhds _ (half_pos S.R_pos)
  have hlocal := Φ.mem_nhds K hK _ hS
  obtain ⟨O,hO,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hlocal
  obtain ⟨ε,hε,hb⟩ := N.hasBasis.mem_iff.mp hO
  let s := min (S.R/2) (ε/(4*D.b))
  have hs : 0<s := lt_min (half_pos S.R_pos) (div_pos hε (mul_pos (by norm_num) D.hb))
  have hsR : s≤S.R/2 := min_le_left _ _
  have hsε := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) D.hb)).mp (min_le_right (S.R/2) (ε/(4*D.b)))
  refine ⟨s,hs,by linarith [S.R_pos],fun a b ha hb' hna hnb he => ?_⟩
  let g := (e a)⁻¹*e b
  have hgK : g∈K := QuotientGroup.eq.mp he
  have hnaD : ‖a‖≤D.r := by linarith [S.R_small,D.radius_le,D.hr]
  have hnbD : ‖b‖≤D.r := by linarith [S.R_small,D.radius_le,D.hr]
  have hng : N.nrm g<ε := by
    have h := N.nrm_mul_le (e a)⁻¹ (e b)
    rw [N.nrm_inv] at h
    have h1 := D.nrm_exp_le hnaD
    have h2 := D.nrm_exp_le hnbD
    change N.nrm ((e a)⁻¹*e b)<ε
    nlinarith [mul_le_mul_of_nonneg_left hna D.hb.le,mul_le_mul_of_nonneg_left hnb D.hb.le]
  obtain ⟨v,⟨hv,hvK⟩,hve⟩ := hsub ⟨hb hng,hgK⟩
  have hvn : ‖v‖≤S.R/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  have hvp : p v=0 := P.vanishes v hvK
  have hav : ‖a+v‖≤S.R := (norm_add_le _ _).trans (by linarith)
  have hae : p (a+v)=a := by rw [_root_.map_add,ha,hvp,add_zero]
  have hsplit : splitMap D P (a+v)=b := by
    rw [splitMap,hae,show a+v-a=v by abel]
    change e v=g at hve
    rw [hve,show e a*g=e b by dsimp [g]; group,D.log_exp (by linarith [S.R_small])]
  have hsplit' : splitMap D P b=b := by
    rw [splitMap,hb',sub_self,Φ.exponential_zero,mul_one,D.log_exp (by linarith [S.R_small])]
  have hab := S.near.injectiveOn hk hav (show ‖b‖≤S.R by linarith) (hsplit.trans hsplit'.symm)
  have hpab := congrArg p hab
  rwa [hae,hb'] at hpab

def transversal (P : InvariantProjection Φ K hK) (s : ℝ) : Set E :=
  {v | P.p v=v ∧ ‖v‖≤s}

structure CosetChart (P : InvariantProjection Φ K hK) where
  radius : ℝ
  radius_pos : 0<radius
  inj : Set.InjOn qe (transversal P radius)

include S hk in
theorem SplitChart.nonempty_cosetChart :
    Nonempty (CosetChart P) := by
  obtain ⟨s,hs,_,hi⟩ := S.exists_transversal_injective hk
  exact ⟨⟨s,hs,fun a ha b hb hab => hi a b ha.1 hb.1 ha.2 hb.2 hab⟩⟩

namespace CosetChart

variable (C : CosetChart P)

def domain : Set (G ⧸ K) := qe '' transversal P C.radius

theorem isCompact_transversal : IsCompact (transversal P C.radius) := by
  apply (isCompact_closedBall (0:E) C.radius).of_isClosed_subset
  · exact (isClosed_eq P.p.continuous continuous_id).inter (isClosed_le continuous_norm continuous_const)
  · exact fun x hx => by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2

theorem isCompact_domain : IsCompact C.domain :=
  C.isCompact_transversal.image (QuotientGroup.continuous_mk.comp Φ.continuous_exponential)

private theorem quotient_factor {g : G} (hg : S.good g) :
    q (e (p (S.inverseVec hk g))) = q g := by
  let v := S.inverseVec hk g
  have he : e (p v) * e (v - p v) = g := S.factorization hk hg
  apply QuotientGroup.eq.mpr
  change (e (p v))⁻¹ * g ∈ K
  have h : (e (p v))⁻¹ * g = e (v-p v) := by
    calc
      _ = (e (p v))⁻¹ * (e (p v) * e (v - p v)) := congrArg (fun y => (e (p v))⁻¹ * y) he.symm
      _ = _ := inv_mul_cancel_left _ _
  rw [h]
  exact P.exp_residual v

theorem mem_domain_of_factor {g : G} (hg : S.good g)
    (hn : ‖p (S.inverseVec hk g)‖≤C.radius) : q g ∈ C.domain := by
  exact ⟨p (S.inverseVec hk g),⟨P.p_idempotent _,hn⟩,quotient_factor S hk hg⟩

include S hk in
theorem domain_mem_nhds : C.domain ∈ 𝓝 (q 1) := by
  obtain ⟨ε,hε,hgood⟩ := S.exists_good_small hk (C.radius/(1+‖p‖))
    (div_pos C.radius_pos (by positivity))
  have hnh : {g : G | N.nrm g<ε}∈𝓝 (1:G) := N.hasBasis.mem_of_mem hε
  apply mem_of_superset (QuotientGroup.isOpenMap_coe.image_mem_nhds hnh)
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨hg',hv⟩ := hgood g hg.le
  apply C.mem_domain_of_factor S hk hg'
  have hpn := P.p.le_opNorm (S.inverseVec hk g)
  have h := (le_div_iff₀ (by positivity : 0<1+‖p‖)).mp hv
  nlinarith [norm_nonneg (S.inverseVec hk g)]

open Classical in
def coordinate (x : G ⧸ K) : E :=
  if hx : x∈C.domain then Classical.choose hx else 0

theorem coordinate_mem {x : G ⧸ K} (hx : x∈C.domain) : C.coordinate x∈transversal P C.radius := by
  rw [coordinate,dite_eq_left hx]
  exact (Classical.choose_spec hx).1

theorem coordinate_eq {x : G ⧸ K} (hx : x∈C.domain) : qe (C.coordinate x)=x := by
  rw [coordinate,dite_eq_left hx]
  exact (Classical.choose_spec hx).2

theorem coordinate_qe {a : E} (ha : a∈transversal P C.radius) : C.coordinate (qe a)=a :=
  C.inj (C.coordinate_mem ⟨a,ha,rfl⟩) ha (C.coordinate_eq ⟨a,ha,rfl⟩)

theorem coordinate_continuousOn : ContinuousOn C.coordinate C.domain := by
  let : IsClosed (K : Set G) := hK
  let : CompactSpace (transversal P C.radius) := isCompact_iff_compactSpace.mp C.isCompact_transversal
  let f (v : transversal P C.radius) : C.domain := ⟨qe v,⟨v,v.property,rfl⟩⟩
  have hf : Continuous f := ((QuotientGroup.continuous_mk.comp Φ.continuous_exponential).comp
    continuous_subtype_val).subtype_mk _
  have hfb : Function.Bijective f := ⟨fun v w he => Subtype.ext (C.inj v.property w.property
    (congrArg Subtype.val he)),fun x => by
      obtain ⟨a,ha,he⟩ := x.property
      exact ⟨⟨a,ha⟩,Subtype.ext he⟩⟩
  let h := (Equiv.ofBijective f hfb).toHomeomorphOfContinuousClosed hf hf.isClosedMap
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (continuous_subtype_val.comp h.symm.continuous).congr fun x => ?_
  have he : qe ((h.symm x : transversal P C.radius):E) = x := congrArg Subtype.val (h.apply_symm_apply x)
  exact C.inj (h.symm x).property (C.coordinate_mem x.property)
    (he.trans (C.coordinate_eq x.property).symm)

theorem coordinate_factor {g : G} (hg : S.good g)
    (hn : ‖p (S.inverseVec hk g)‖≤C.radius) :
    C.coordinate (q g)=p (S.inverseVec hk g) := by
  have h := C.mem_domain_of_factor S hk hg hn
  apply C.inj (C.coordinate_mem h) ⟨P.p_idempotent _,hn⟩
  exact (C.coordinate_eq h).trans (quotient_factor S hk hg).symm

end CosetChart
end Bost.LieQuotient.Gleason.Chart
