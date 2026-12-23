module

public import Bost.Analytic.ClosedStarIdealQuotientMap
public import Bost.KK.Graded.LocalPositive
public import Mathlib.Topology.Algebra.StarSubalgebra

@[expose] public noncomputable section

namespace Bost.KK.Graded

open scoped CStarAlgebra

variable {D R A : Type*} [CStarAlgebra D] [CStarAlgebra R] [Star A]
    (f : D →⋆ₐ[ℂ] R) (ρ : A → R) (S : StarSubalgebra ℂ D)

def relativeCommutant : StarSubalgebra ℂ D :=
  (StarSubalgebra.centralizer ℂ (Set.range ρ)).comap f ⊓ S

omit [Star A] in
theorem isClosed_relativeCommutant (hS : IsClosed (S : Set D)) :
    IsClosed (relativeCommutant f ρ S : Set D) := by
  rw [relativeCommutant,StarSubalgebra.coe_inf,StarSubalgebra.coe_comap,StarSubalgebra.coe_centralizer]
  exact ((Set.isClosed_centralizer _).preimage (AddMonoidHomClass.continuous_of_bound f 1 (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le f x).trans_eq (one_mul _).symm))).inter hS

theorem mem_relativeCommutant (hρ : ∀ a, ρ (star a)=star (ρ a)) (x : D) :
    x∈relativeCommutant f ρ S ↔ (∀ a, Commute (ρ a) (f x)) ∧ x∈S := by
  change f x∈StarSubalgebra.centralizer ℂ (Set.range ρ) ∧ x∈S ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨fun a => (h (ρ a) (Set.mem_range_self a)).1,hx⟩
  · rintro ⟨h,hx⟩
    refine ⟨?_,hx⟩
    rintro y ⟨a,rfl⟩
    exact ⟨h a,by rw [← hρ a]; exact h (star a)⟩

variable [Fact (IsClosed (S : Set D))] (hρ : ∀ a, ρ (star a)=star (ρ a))

local notation "N" => relativeCommutant f ρ S
instance relativeCommutantCStar : CStarAlgebra N :=
  StarSubalgebra.cstarAlgebra N (h_closed:=isClosed_relativeCommutant f ρ S Fact.out)
local instance relativeCommutantOrder : PartialOrder N := CStarAlgebra.spectralOrder _
local instance relativeCommutantStarOrder : StarOrderedRing N := CStarAlgebra.spectralOrderedRing _

def relativeCommutantInclusion : N →⋆ₐ[ℂ] D where
  toFun x := x.val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

omit [Fact (IsClosed (S : Set D))] in
include hρ in
theorem relativeCommute (x : N) (a : A) : Commute (ρ a) (f x.val) :=
  ((mem_relativeCommutant f ρ S hρ x.val).mp x.property).1 a

include hρ in
def relativeCompactIdeal : OAI.Pureness.ClosedStarIdeal N where
  ideal := TwoSidedIdeal.mk' {x : N | ∀ a, f x.val*ρ a=0}
    (by intro a; rw [show (0 : N).val=(0:D) from rfl,map_zero,zero_mul])
    (by
      intro x y hx hy a
      change f (x.val+y.val)*ρ a=0
      rw [map_add,add_mul,hx,hy,add_zero])
    (by
      intro x hx a
      change f (-x.val)*ρ a=0
      rw [map_neg,neg_mul,hx,neg_zero])
    (by
      intro x y hy a
      change f (x.val*y.val)*ρ a=0
      rw [map_mul,mul_assoc,hy,mul_zero])
    (by
      intro x y hx a
      change f (x.val*y.val)*ρ a=0
      rw [map_mul,mul_assoc,(relativeCommute f ρ S hρ y a).eq.symm,← mul_assoc,hx,zero_mul])
  star_mem := by
    intro x hx
    rw [TwoSidedIdeal.mem_mk'] at hx ⊢
    intro a
    change f (star x.val)*ρ a=0
    have h := congrArg star (hx (star a))
    rw [star_mul,hρ,star_star,star_zero] at h
    have he := (relativeCommute f ρ S hρ (star x) a).eq
    change ρ a*f (star x.val)=f (star x.val)*ρ a at he
    rw [map_star] at he ⊢
    exact he.symm.trans h
  isClosed := by
    rw [TwoSidedIdeal.coe_mk']
    have he : {x : N | ∀ a, f x.val*ρ a=0} = ⋂ a : A, {x : N | f x.val*ρ a=0} := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    rw [he]
    exact isClosed_iInter fun a =>
      isClosed_eq (((AddMonoidHomClass.continuous_of_bound f 1 (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le f x).trans_eq (one_mul _).symm)).comp continuous_subtype_val).mul continuous_const) continuous_const

theorem mem_relativeCompactIdeal (x : N) :
    x∈(relativeCompactIdeal f ρ S hρ).ideal ↔ ∀ a, f x.val*ρ a=0 := by
  rw [relativeCompactIdeal,TwoSidedIdeal.mem_mk']
  rfl

variable {η : D →⋆ₐ[ℂ] D} {ηR : R →⋆ₐ[ℂ] R}
  (hη : ∀ x, f (η x)=ηR (f x))
  (hηInv : ∀ a, ∃ b, ηR (ρ b)=ρ a)
  (hηS : ∀ x ∈ S, η x∈S)

omit [Fact (IsClosed (S : Set D))] in
include hρ hη hηInv hηS in
theorem relativeCommutant_stable {x : D} (hx : x∈N) : η x∈N := by
  obtain ⟨h,hx⟩ := (mem_relativeCommutant f ρ S hρ x).mp hx
  refine (mem_relativeCommutant f ρ S hρ (η x)).mpr ⟨fun a => ?_,hηS x hx⟩
  obtain ⟨b,hb⟩ := hηInv a
  rw [hη,← hb]
  exact (h b).map ηR

def relativeCommutantMap : N →⋆ₐ[ℂ] N where
  toFun x := ⟨η x.val,relativeCommutant_stable f ρ S hρ hη hηInv hηS x.property⟩
  map_zero' := Subtype.ext (map_zero η)
  map_one' := Subtype.ext (map_one η)
  map_add' x y := Subtype.ext (map_add η x.val y.val)
  map_mul' x y := Subtype.ext (map_mul η x.val y.val)
  map_star' x := Subtype.ext (map_star η x.val)
  commutes' r := Subtype.ext (η.commutes r)

theorem relativeCompactIdeal_stable (x : N) (hx : x∈(relativeCompactIdeal f ρ S hρ).ideal) :
    relativeCommutantMap f ρ S hρ hη hηInv hηS x ∈ (relativeCompactIdeal f ρ S hρ).ideal := by
  apply (mem_relativeCompactIdeal f ρ S hρ _).mpr
  intro a
  obtain ⟨b,hb⟩ := hηInv a
  change f (η x.val)*ρ a=0
  rw [hη,← hb,← map_mul,(mem_relativeCompactIdeal f ρ S hρ x).mp hx b,map_zero]

def relativeCalkinMap :
    (relativeCompactIdeal f ρ S hρ).Quotient →⋆ₐ[ℂ] (relativeCompactIdeal f ρ S hρ).Quotient :=
  (relativeCompactIdeal f ρ S hρ).mapQuotient _ (relativeCommutantMap f ρ S hρ hη hηInv hηS)
    (relativeCompactIdeal_stable f ρ S hρ hη hηInv hηS)

local notation "J" => relativeCompactIdeal f ρ S hρ
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

variable [PartialOrder R] [StarOrderedRing R]

theorem relativeCalkin_nonneg (x : N) (hx : IsSelfAdjoint x)
    (h : ∀ a, 0 ≤ star (ρ a)*f x.val*ρ a) : 0≤(q) x := by
  let j := f.comp (relativeCommutantInclusion f ρ S)
  have hN (a : A) : (j x)⁻ * ρ a=0 :=
    negPart_mul_eq_zero_of_compression_nonneg (j x) (ρ a) (hx.map j)
      (relativeCommute f ρ S hρ x a).symm (h a)
  have hxN : x⁻∈(J).ideal := by
    apply (mem_relativeCompactIdeal f ρ S hρ _).mpr
    intro a
    change j (x⁻)*ρ a=0
    rw [CFC.negPart_def,NonUnitalStarAlgHomClass.map_cfcₙ j (negPart : ℝ → ℝ) x
      (hf := continuous_negPart.continuousOn) (hf₀ := by simp)
      (hφ := AddMonoidHomClass.continuous_of_bound j 1
        (fun u => (NonUnitalStarAlgHom.norm_apply_le j u).trans_eq (one_mul _).symm)) (ha := hx) (hφa := hx.map j)]
    exact hN a
  have hqN : (q) (x⁻)=0 := (J).quotientStarHom_eq_zero.mpr hxN
  have he : (q) (x⁺)=(q) x := by
    have hq := congrArg (q) (CFC.posPart_sub_negPart x hx)
    simpa only [map_sub,hqN,sub_zero] using hq
  rw [← he]
  exact (J).quotientStarHom_nonneg (CFC.posPart_nonneg x)

end Bost.KK.Graded
