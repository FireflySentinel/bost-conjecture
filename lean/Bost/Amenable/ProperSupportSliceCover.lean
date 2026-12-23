module

public import Bost.Amenable.ProperOpenRestriction
public import Bost.Amenable.ProperSliceFiberInductionIso
public import Bost.LieQuotient.ProperSlice.Main
public import Bost.KK.Proper.Division

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement Bost.KK.Proper Bost.LieQuotient
open MeyerNest.Loop MeyerNest.KKCone Factorization unitInterval

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (P : ProperSupportedObject.{max u v,v} G)

local notation "X" => P.space

structure SlicePatch where
  origin : X
  slice : ProperSliceAt (G:=G) origin
  value : C(X,ℝ)
  bounded : ∀ y, value y∈Icc (0:ℝ) 1
  invariant : ∀ (g : G) y, value (g • y)=value y
  supported : ∀ y, y ∉ slice.neighborhood → value y=0

local notation "Q" => Quotient (MulAction.orbitRel G X)
local notation "π" => Quotient.mk (MulAction.orbitRel G X)

theorem slicePatch_at (x : X) : ∃ p : P.SlicePatch, p.value x=1 := by
  obtain ⟨s⟩ := nonempty_properSlice (G:=G) x
  let : LocallyCompactSpace Q := MulAction.isOpenQuotientMap_quotientMk.locallyCompactSpace
  have ho : IsOpen (π '' s.neighborhood) := MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ s.open_neighborhood
  have hx : π x ∈ π '' s.neighborhood := ⟨x,s.mem_neighborhood,rfl⟩
  obtain ⟨f,hf,_,hs,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x:=π x)) ho (singleton_subset_iff.mpr hx)
  refine ⟨⟨x,s,⟨fun z => f (π z),f.continuous.comp continuous_quotient_mk'⟩,fun z => hb (π z),?_,?_⟩,
    hf (mem_singleton _)⟩
  · intro g y
    exact congrArg f (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit y g)))
  · intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    obtain ⟨z,hz,he⟩ := hs (tsupport_comp_subset_preimage (⇑f) continuous_quotient_mk' hm)
    obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he.symm)
    exact hy (hg ▸ s.invariant g z hz)

namespace SlicePatch

variable {P} (p : P.SlicePatch) (R : SubMulAction G P.space)

def above : SubMulAction G X where
  carrier := {x | x∈R ∧ 0<p.value x}
  smul_mem' g _ h := ⟨R.smul_mem' g h.1,by rw [p.invariant]; exact h.2⟩

def below : SubMulAction G X where
  carrier := {x | x∈R ∧ p.value x<1/2}
  smul_mem' g _ h := ⟨R.smul_mem' g h.1,by rw [p.invariant]; exact h.2⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem above_open (hR : IsOpen (R : Set X)) : IsOpen (p.above R : Set X) :=
  hR.inter (isOpen_lt continuous_const p.value.continuous)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem below_open (hR : IsOpen (R : Set X)) : IsOpen (p.below R : Set X) :=
  hR.inter (isOpen_lt p.value.continuous continuous_const)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem above_subset : (p.above R : Set X) ⊆ p.slice.neighborhood := by
  rintro y hy
  exact by_contra fun hn => (show 0<p.value y from hy.2).ne' (p.supported y hn)

def division : Division R (p.above R) (p.below R) where
  left _ h := h.1
  right _ h := h.1
  time := ⟨fun y => cut (2*p.value y),by fun_prop⟩
  invariant g y := by change cut (2*p.value (g • y))=_; rw [p.invariant]; rfl
  lo y hy ha := by
    change cut (2*p.value y)=0
    apply Set.projIcc_of_le_left
    have hn : ¬0<p.value y := fun h => ha ⟨hy,h⟩
    linarith
  hi y hy hb := by
    change cut (2*p.value y)=1
    apply Set.projIcc_of_right_le
    have hn : ¬p.value y<1/2 := fun h => hb ⟨hy,h⟩
    linarith

end SlicePatch

theorem support_isInduced_of_slice {x : X} (s : ProperSliceAt (G:=G) x)
    (R : SubMulAction G X) (hR : IsOpen (R : Set X)) (h : (R : Set X) ⊆ s.neighborhood) :
    ∃ (K : Subgroup G) (hK : IsCompact (K : Set G)) (B : Obj.{max u v} ℂ K),
      Nonempty (letI : IsClosed (K : Set G) := hK.isClosed; P.supportObject R ≅ B.ind K) := by
  let E := P.restrictOpen R hR
  let f : E.space → G ⧸ s.subgroup := fun z => s.map ⟨z.val,h z.prop⟩
  have hf : Continuous f := s.continuous_map.comp (continuous_subtype_val.subtype_mk _)
  have he (g : G) (z : E.space) : f (g • z)=g • f z := s.equivariant g z.val (h z.prop)
  obtain ⟨B,hB⟩ := exists_fiberInductionIso E s.subgroup s.compact f hf he
  exact ⟨s.subgroup,s.compact,B,hB⟩

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
