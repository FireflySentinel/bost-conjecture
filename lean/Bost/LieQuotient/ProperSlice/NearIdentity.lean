module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace Bost.LieQuotient

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

theorem exists_fixedPoint_closedSet (f : E → E) (S : Set E) (hS : IsClosed S)
    (hne : S.Nonempty) (k : ℝ≥0) (hk : k<1) (hmap : MapsTo f S S)
    (hlip : ∀ v ∈ S, ∀ w ∈ S, ‖f v-f w‖≤(k:ℝ)*‖v-w‖) :
    ∃ v∈S, f v=v := by
  let : CompleteSpace S := hS.isComplete.completeSpace_coe
  let : Nonempty S := hne.to_subtype
  let F (v : S) : S := ⟨f v,hmap v.property⟩
  have hF : ContractingWith k F := ⟨hk,lipschitzWith_iff_dist_le_mul.mpr fun v w => by
    change dist (f v) (f w) ≤ (k:ℝ)*dist (v:E) w
    rw [dist_eq_norm,dist_eq_norm]
    exact hlip v v.property w w.property⟩
  let v := hF.fixedPoint
  exact ⟨v,v.property,congrArg Subtype.val hF.fixedPoint_isFixedPt.eq⟩

theorem exists_fixedPoint_closedBall (f : E → E) (r : ℝ) (hr : 0≤r) (k : ℝ≥0)
    (hk : k<1) (hmap : ∀ v, ‖v‖≤r → ‖f v‖≤r)
    (hlip : ∀ v w, ‖v‖≤r → ‖w‖≤r → ‖f v-f w‖≤(k:ℝ)*‖v-w‖) :
    ∃ v, ‖v‖≤r ∧ f v=v :=
  exists_fixedPoint_closedSet f {v | ‖v‖≤r} (isClosed_le continuous_norm continuous_const)
    ⟨0,by simpa using hr⟩ k hk (fun v hv => hmap v hv) (fun v hv w hw => hlip v w hv hw)

variable (F : E → E) (r : ℝ) (k : ℝ≥0)

def NearIdentityOn : Prop :=
  F 0=0 ∧ ∀ v w, ‖v‖≤r → ‖w‖≤r → ‖(F v-v)-(F w-w)‖≤(k:ℝ)*‖v-w‖

namespace NearIdentityOn

variable {F r k} (hF : NearIdentityOn F r k)
include hF

omit [CompleteSpace E] in
theorem injectivity_bound {v w : E} (hv : ‖v‖≤r) (hw : ‖w‖≤r) :
    (1-(k:ℝ))*‖v-w‖ ≤ ‖F v-F w‖ := by
  have h := norm_sub_le (F v-F w) ((F v-v)-(F w-w))
  rw [show F v-F w-(F v-v-(F w-w))=v-w by abel] at h
  dsimp only [NearIdentityOn] at hF
  linarith [hF.2 v w hv hw]

theorem exists_preimage (hr : 0≤r) (hk : k<1) {z : E} (hz : ‖z‖≤(1-(k:ℝ))*r) :
    ∃ v, ‖v‖≤r ∧ F v=z := by
  let T (v : E) := z-(F v-v)
  have hT (v : E) (hv : ‖v‖≤r) : ‖T v‖≤r := by
    have h := hF.2 v 0 hv (by simpa using hr)
    simp only [hF.1,sub_zero] at h
    refine (norm_sub_le _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_left hv (show 0≤(k:ℝ) from k.property)]
  have hl (v w : E) (hv : ‖v‖≤r) (hw : ‖w‖≤r) :
      ‖T v-T w‖≤(k:ℝ)*‖v-w‖ := by
    change ‖z-(F v-v)-(z-(F w-w))‖≤_
    rw [show z-(F v-v)-(z-(F w-w)) = -((F v-v)-(F w-w)) by abel,norm_neg]
    exact hF.2 v w hv hw
  obtain ⟨v,hv,he⟩ := exists_fixedPoint_closedBall T r hr k hk hT hl
  refine ⟨v,hv,?_⟩
  change z-(F v-v)=v at he
  calc
    F v = v+(F v-v) := by abel
    _ = z := (sub_eq_iff_eq_add.mp he).symm

omit [CompleteSpace E] in
theorem injectiveOn (hk : k<1) : Set.InjOn F {v : E | ‖v‖≤r} := by
  intro v hv w hw h
  have hd := hF.injectivity_bound hv hw
  rw [h,sub_self,norm_zero] at hd
  have hk' : 0<1-(k:ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hd hk') (norm_nonneg _)))

open Classical in
def inverse (hr : 0≤r) (hk : k<1) (z : E) : E :=
  if hz : ‖z‖≤(1-(k:ℝ))*r then Classical.choose (hF.exists_preimage hr hk hz) else 0

theorem inverse_spec (hr : 0≤r) (hk : k<1) {z : E} (hz : ‖z‖≤(1-(k:ℝ))*r) :
    ‖hF.inverse hr hk z‖≤r ∧ F (hF.inverse hr hk z)=z := by
  unfold inverse
  rw [dite_eq_left hz]
  exact Classical.choose_spec (hF.exists_preimage hr hk hz)

theorem inverse_error_bound (hr : 0≤r) (hk : k<1) {z w : E}
    (hz : ‖z‖≤(1-(k:ℝ))*r) (hw : ‖w‖≤(1-(k:ℝ))*r) :
    ‖(hF.inverse hr hk z-z)-(hF.inverse hr hk w-w)‖ ≤
      ((k:ℝ)/(1-(k:ℝ)))*‖z-w‖ := by
  let v := hF.inverse hr hk z
  let u := hF.inverse hr hk w
  have hv := hF.inverse_spec hr hk hz
  have hu := hF.inverse_spec hr hk hw
  have hi := hF.injectivity_bound hv.1 hu.1
  rw [hv.2,hu.2] at hi
  have h := hF.2 v u hv.1 hu.1
  change ‖(F (hF.inverse hr hk z)-v)-(F (hF.inverse hr hk w)-u)‖≤_ at h
  rw [hv.2,hu.2] at h
  have hk' : 0<1-(k:ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  have hd : ‖v-u‖ ≤ ‖z-w‖/(1-(k:ℝ)) := (le_div_iff₀ hk').mpr (by simpa [mul_comm] using hi)
  change ‖(v-z)-(u-w)‖≤_
  rw [show v-z-(u-w)= -((z-v)-(w-u)) by abel,norm_neg]
  calc
    ‖z-v-(w-u)‖ ≤ (k:ℝ)*‖v-u‖ := h
    _ ≤ (k:ℝ)*(‖z-w‖/(1-(k:ℝ))) := mul_le_mul_of_nonneg_left hd k.property
    _ = ((k:ℝ)/(1-(k:ℝ)))*‖z-w‖ := by
      rw [← mul_div_assoc,div_mul_eq_mul_div]

end NearIdentityOn
end Bost.LieQuotient
