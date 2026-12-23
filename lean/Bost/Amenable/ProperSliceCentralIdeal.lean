module

public import Bost.Amenable.ProperSliceQuotientAction
public import Bost.KK.ProperSupportedObject

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "U" => Unitization ℂ A
local notation "X" => P.space

def centerUnit (f : C₀(X,ℂ)) : U := (P.centerHom f : U)

theorem centerUnit_commute (f : C₀(X,ℂ)) (a : U) : Commute (P.centerUnit f) a := by
  apply Unitization.ext
  · simp [centerUnit]
  · simp only [centerUnit,Unitization.snd_mul,Unitization.fst_inr,Unitization.snd_inr,zero_smul,zero_add,add_zero]
    rw [(P.central f a.snd).eq]

def sliceGenerators (S : Set X) : Set U :=
  {a | ∃ f : C₀(X,ℂ), (∀ x ∈ S, f x=0) ∧ ∃ b : U, a=P.centerUnit f*b}

def sliceSpan (S : Set X) : Submodule ℂ U := Submodule.span ℂ (P.sliceGenerators S)

abbrev sliceClosure (S : Set X) : Submodule ℂ U := (P.sliceSpan S).topologicalClosure

theorem sliceGenerator_mem (S : Set X) (f : C₀(X,ℂ)) (hf : ∀ x ∈ S, f x=0) (b : U) :
    P.centerUnit f*b ∈ P.sliceSpan S := Submodule.subset_span ⟨f,hf,b,rfl⟩

theorem sliceSpan_right (S : Set X) (a : U) {b : U} (hb : b ∈ P.sliceSpan S) : b*a ∈ P.sliceSpan S := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f,hf,d,rfl⟩ := hb
    rw [mul_assoc]
    exact P.sliceGenerator_mem S f hf (d*a)
  | zero => simpa only [zero_mul] using (P.sliceSpan S).zero_mem
  | add b c hb hc h₁ h₂ => rw [add_mul]; exact (P.sliceSpan S).add_mem h₁ h₂
  | smul r b hb h => rw [smul_mul_assoc]; exact (P.sliceSpan S).smul_mem r h

theorem sliceSpan_left (S : Set X) (a : U) {b : U} (hb : b ∈ P.sliceSpan S) : a*b ∈ P.sliceSpan S := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f,hf,d,rfl⟩ := hb
    rw [← mul_assoc,← (P.centerUnit_commute f a).eq,mul_assoc]
    exact P.sliceGenerator_mem S f hf (a*d)
  | zero => simpa only [mul_zero] using (P.sliceSpan S).zero_mem
  | add b c hb hc h₁ h₂ => rw [mul_add]; exact (P.sliceSpan S).add_mem h₁ h₂
  | smul r b hb h => rw [mul_smul_comm]; exact (P.sliceSpan S).smul_mem r h

theorem sliceSpan_star (S : Set X) {a : U} (ha : a ∈ P.sliceSpan S) : star a ∈ P.sliceSpan S := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f,hf,b,rfl⟩ := ha
    have he : star (P.centerUnit f) = P.centerUnit (star f) := by
      unfold centerUnit
      rw [← Unitization.inr_star,map_star]
    rw [star_mul,he,← (P.centerUnit_commute (star f) (star b)).eq]
    exact P.sliceGenerator_mem S (star f) (fun x hx => by change star (f x)=0; rw [hf x hx,star_zero]) (star b)
  | zero => simpa only [star_zero] using (P.sliceSpan S).zero_mem
  | add a b ha hb h₁ h₂ => rw [star_add]; exact (P.sliceSpan S).add_mem h₁ h₂
  | smul r a ha h => rw [star_smul]; exact (P.sliceSpan S).smul_mem (star r) h

theorem sliceClosure_right (S : Set X) (a : U) {b : U} (hb : b ∈ P.sliceClosure S) : b*a ∈ P.sliceClosure S := by
  have hc : IsClosed {z : U | z*a ∈ P.sliceClosure S} :=
    (P.sliceSpan S).isClosed_topologicalClosure.preimage (continuous_id.mul continuous_const)
  exact closure_minimal (show (P.sliceSpan S : Set U) ⊆ {z : U | z*a ∈ P.sliceClosure S} from
    fun z hz => Submodule.le_topologicalClosure _ (P.sliceSpan_right S a hz)) hc hb

theorem sliceClosure_left (S : Set X) (a : U) {b : U} (hb : b ∈ P.sliceClosure S) : a*b ∈ P.sliceClosure S := by
  have hc : IsClosed {z : U | a*z ∈ P.sliceClosure S} :=
    (P.sliceSpan S).isClosed_topologicalClosure.preimage (continuous_const.mul continuous_id)
  exact closure_minimal (show (P.sliceSpan S : Set U) ⊆ {z : U | a*z ∈ P.sliceClosure S} from
    fun z hz => Submodule.le_topologicalClosure _ (P.sliceSpan_left S a hz)) hc hb

theorem sliceClosure_star (S : Set X) {a : U} (ha : a ∈ P.sliceClosure S) : star a ∈ P.sliceClosure S := by
  have hc : IsClosed {z : U | star z ∈ P.sliceClosure S} :=
    (P.sliceSpan S).isClosed_topologicalClosure.preimage continuous_star
  exact closure_minimal (show (P.sliceSpan S : Set U) ⊆ {z : U | star z ∈ P.sliceClosure S} from
    fun z hz => Submodule.le_topologicalClosure _ (P.sliceSpan_star S hz)) hc ha

theorem sliceSpan_fst_zero (S : Set X) {a : U} (ha : a ∈ P.sliceSpan S) : a.fst=0 := by
  induction ha using Submodule.span_induction with
  | mem a ha => obtain ⟨f,hf,b,rfl⟩ := ha; simp [centerUnit]
  | zero => rfl
  | add a b ha hb h₁ h₂ => rw [Unitization.fst_add,h₁,h₂,add_zero]
  | smul r a ha h => rw [Unitization.fst_smul,h,smul_zero]

theorem sliceClosure_fst_zero (S : Set X) {a : U} (ha : a ∈ P.sliceClosure S) : a.fst=0 :=
  closure_minimal (fun _ hz => P.sliceSpan_fst_zero S hz)
    (isClosed_eq Unitization.continuous_fst continuous_const) ha

def sliceTwoSidedIdeal (S : Set X) : TwoSidedIdeal U :=
  TwoSidedIdeal.mk' (P.sliceClosure S : Set U)
    (P.sliceClosure S).zero_mem (fun h₁ h₂ => (P.sliceClosure S).add_mem h₁ h₂)
    (fun h => (P.sliceClosure S).neg_mem h)
    (fun {a _} h => P.sliceClosure_left S a h)
    (fun {_ b} h => P.sliceClosure_right S b h)

theorem sliceTwoSidedIdeal_mem (S : Set X) (a : U) : a ∈ P.sliceTwoSidedIdeal S ↔ a ∈ P.sliceClosure S := by
  unfold sliceTwoSidedIdeal
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

def sliceIdeal (S : Set X) : SliceIdeal A where
  ideal :=
    { ideal := P.sliceTwoSidedIdeal S
      star_mem := fun {a} h => (P.sliceTwoSidedIdeal_mem S _).mpr (P.sliceClosure_star S ((P.sliceTwoSidedIdeal_mem S _).mp h))
      isClosed := by
        rw [show (P.sliceTwoSidedIdeal S : Set U) = (P.sliceClosure S : Set U) from Set.ext (P.sliceTwoSidedIdeal_mem S)]
        exact (P.sliceSpan S).isClosed_topologicalClosure }
  fst_zero _ h := P.sliceClosure_fst_zero S ((P.sliceTwoSidedIdeal_mem S _).mp h)

theorem sliceIdeal_mem (S : Set X) (a : U) : a ∈ (P.sliceIdeal S).ideal.ideal ↔ a ∈ P.sliceClosure S :=
  P.sliceTwoSidedIdeal_mem S a

theorem sliceIdeal_center_zero (S : Set X) (f : C₀(X,ℂ)) (hf : ∀ x ∈ S, f x=0) :
    (P.sliceIdeal S).fiberHom (P.centerHom f)=0 := by
  rw [(P.sliceIdeal S).fiberHom_eq_zero,P.sliceIdeal_mem]
  apply Submodule.le_topologicalClosure
  change P.centerUnit f ∈ P.sliceSpan S
  simpa only [mul_one] using P.sliceGenerator_mem S f hf (1:U)

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
