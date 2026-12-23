module

public import Bost.LieQuotient.ProperSlice.RelativeCoordinates

@[expose] public noncomputable section

open Set Filter Topology
open scoped NNReal

namespace Bost.LieQuotient.Gleason.Chart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {d : ℕ}
    {Φ : Chart G d} {N : GleasonNorm G}
    {K : Subgroup G} {hK : IsClosed (K : Set G)} (P : InvariantProjection Φ K hK)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => Φ.exponential
local notation "p" => P.p
local notation "q" => (QuotientGroup.mk : G → G ⧸ K)
local notation "qe" => (q ∘ e)

structure BarycenterChart where
  C : CosetChart P
  r : ℝ
  r_pos : 0<r
  r_le : r≤C.radius
  smallDomain : ∀ t (ht : 0<t) (hle : t≤C.radius), (C.restrictRadius t ht hle).domain ∈ 𝓝 (q 1)
  relative_mem : ∀ a b : E, ‖a‖≤r → ‖b‖≤r → q (e (-a)*e b)∈C.domain
  relative_error : ∀ a a' b b' : E, a∈transversal P r → a'∈transversal P r →
    b∈transversal P r → b'∈transversal P r →
    ‖(C.coordinate (q (e (-a')*e b'))-(b'-a'))-(C.coordinate (q (e (-a)*e b))-(b-a))‖≤
      (1/2:ℝ)*(‖a'-a‖+‖b'-b‖)

theorem nonempty_barycenterChart (D : ExpEstimates Φ N) : Nonempty (BarycenterChart P) := by
  let δ : ℝ≥0 := ⟨1/(16*(1+‖p‖)),by positivity⟩
  have hδ : (0:ℝ)<δ := div_pos one_pos (by positivity)
  have hδ' : (δ:ℝ)≤1/16 := by
    change 1/(16*(1+‖p‖)) ≤ 1/16
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<16)]
    linarith [norm_nonneg p]
  have hk : δ<1 := by exact_mod_cast (show (δ:ℝ)<1 by linarith)
  obtain ⟨S⟩ := nonempty_splitChart D P δ (by exact_mod_cast hδ)
  obtain ⟨C⟩ := S.nonempty_cosetChart hk
  obtain ⟨r,hr,hrC,hm,he⟩ := C.relativeCoordinates S hk δ hδ
  have hrat : (δ:ℝ)/(1-(δ:ℝ)) ≤ 2*(δ:ℝ) := by
    rw [div_le_iff₀ (show 0<1-(δ:ℝ) by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show (δ:ℝ)≤1/2 by linarith) hδ.le]
  have hc : ‖p‖*((δ:ℝ)+((δ:ℝ)/(1-(δ:ℝ)))*(1+(δ:ℝ)))≤1/2 := by
    calc
      _ ≤ ‖p‖*(δ+2*(δ:ℝ)*2) := by
        gcongr
        linarith
      _ = 5*‖p‖*(δ:ℝ) := by ring
      _ ≤ 1/2 := by
        change 5*‖p‖*(1/(16*(1+‖p‖)))≤1/2
        rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<16*(1+‖p‖))]
        linarith [norm_nonneg p]
  refine ⟨⟨C,r,hr,hrC,fun t ht hle => (C.restrictRadius t ht hle).domain_mem_nhds S hk,
    hm,fun a a' b b' ha ha' hb hb' => ?_⟩⟩
  exact (he a a' b b' ha.2 ha'.2 hb.2 hb'.2 ha.1 ha'.1 hb.1 hb'.1).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

namespace BarycenterChart

variable {P} (B : BarycenterChart P)

def rel (a : E) (x : G ⧸ K) : E := B.C.coordinate (e (-a) • x)

theorem rel_qe (a b : E) : B.rel a (qe b)=B.C.coordinate (q (e (-a)*e b)) := rfl

theorem rel_zero (b : E) (hb : b∈transversal P B.r) : B.rel 0 (qe b)=b := by
  rw [rel_qe,neg_zero,Φ.exponential_zero,one_mul]
  exact B.C.coordinate_qe ⟨hb.1,hb.2.trans B.r_le⟩

theorem rel_error {a a' b : E} (ha : a∈transversal P B.r) (ha' : a'∈transversal P B.r)
    (hb : b∈transversal P B.r) :
    ‖(a'+B.rel a' (qe b))-(a+B.rel a (qe b))‖≤(1/2:ℝ)*‖a'-a‖ := by
  have h := B.relative_error a a' b b ha ha' hb hb
  rw [sub_self,norm_zero,add_zero] at h
  rw [B.rel_qe,B.rel_qe]
  have he : (a'+B.C.coordinate (q (e (-a')*e b)))-(a+B.C.coordinate (q (e (-a)*e b))) =
      (B.C.coordinate (q (e (-a')*e b))-(b-a'))-(B.C.coordinate (q (e (-a)*e b))-(b-a)) := by
    abel
  rw [he]
  exact h

theorem rel_norm {a b : E} (ha : a∈transversal P B.r) (hb : b∈transversal P B.r) :
    ‖B.rel a (qe b)‖≤(3/2:ℝ)*(‖a‖+‖b‖) := by
  have h0 : (0:E)∈transversal P B.r := ⟨map_zero _,by simp [B.r_pos.le]⟩
  have h := B.rel_error h0 ha hb
  rw [B.rel_zero b hb,zero_add,sub_zero] at h
  have h1 := norm_add_le (a+B.rel a (qe b)-b) (b-a)
  rw [show a+B.rel a (qe b)-b+(b-a)=B.rel a (qe b) by abel] at h1
  linarith [norm_sub_le b a,norm_nonneg b]

theorem rel_fixed (a : E) (x : G ⧸ K) : p (B.rel a x)=B.rel a x :=
  B.C.coordinate_fixed _

end BarycenterChart
end Bost.LieQuotient.Gleason.Chart
