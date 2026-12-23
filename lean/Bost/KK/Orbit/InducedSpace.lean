module

public import Bost.KK.Orbit.Cosets
public import Bost.Analytic.CompactInduction
public import Bost.Analytic.C0DiscreteProduct
public import Bost.TopSide.Cocompact
public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated

@[expose] public noncomputable section

open scoped Classical Pointwise ZeroAtInfty Topology

namespace Bost.KK.Orbit

open Analytic Statement Set Topology

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] (U : OpenSubgroup G)

def inducedSpaceStabilizerEquiv : MulAction.stabilizer G (origin U) ≃* U where
  toFun g := ⟨g, by
    have h : (g : G) • origin U = origin U := g.property
    have e := congrArg (coordinates U) h
    have eo : coordinates U (origin U) = (QuotientGroup.mk 1 : G ⧸ U.toSubgroup) :=
      (coordinates U).apply_symm_apply _
    rw [coordinates_smul, eo] at e
    change (QuotientGroup.mk (g.val * 1) : G ⧸ U.toSubgroup) = QuotientGroup.mk 1 at e
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul] at e
    exact e⟩
  invFun g := ⟨g, fixes_origin U g g.property⟩
  left_inv g := Subtype.ext rfl
  right_inv g := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

variable (s : Cosets U → G) (hs : ∀ t, s t • origin U = t)

def InducedSpace (_s : Cosets U → G) (_hs : ∀ t, _s t • origin U = t) (Y : Type u) := Cosets U × Y

variable {Y : Type u} [TopologicalSpace Y] [MulAction U Y]

instance : TopologicalSpace (InducedSpace U s hs Y) := inferInstanceAs (TopologicalSpace (Cosets U × Y))
instance [T2Space Y] : T2Space (InducedSpace U s hs Y) := inferInstanceAs (T2Space (Cosets U × Y))
instance [LocallyCompactSpace Y] : LocallyCompactSpace (InducedSpace U s hs Y) :=
  inferInstanceAs (LocallyCompactSpace (Cosets U × Y))
instance [SecondCountableTopology Y] : SecondCountableTopology (InducedSpace U s hs Y) :=
  inferInstanceAs (SecondCountableTopology (Cosets U × Y))

def spaceCocycle (g : G) (t : Cosets U) : U :=
  inducedSpaceStabilizerEquiv U (inducedCocycle (origin U) s hs g (g • t))

theorem spaceCocycle_val (g : G) (t : Cosets U) :
    (spaceCocycle U s hs g t).val = (s (g • t))⁻¹ * g * s t := by
  change (inducedCocycle (origin U) s hs g (g • t)).val = _
  rw [inducedCocycle_val,inv_smul_smul]

theorem spaceCocycle_one (t : Cosets U) : spaceCocycle U s hs 1 t = 1 := by
  apply Subtype.ext
  simp [spaceCocycle_val]

theorem spaceCocycle_mul (g h : G) (t : Cosets U) :
    spaceCocycle U s hs (g*h) t = spaceCocycle U s hs g (h • t) * spaceCocycle U s hs h t := by
  apply Subtype.ext
  change (spaceCocycle U s hs (g*h) t).val =
    (spaceCocycle U s hs g (h • t)).val * (spaceCocycle U s hs h t).val
  simp only [spaceCocycle_val, mul_smul]
  group

instance inducedSpaceAction : MulAction G (InducedSpace U s hs Y) where
  smul g p := (g • p.1, spaceCocycle U s hs g p.1 • p.2)
  one_smul p := by
    change (((1 : G) • p.1), spaceCocycle U s hs 1 p.1 • p.2) = p
    rw [one_smul,spaceCocycle_one,one_smul]
    rfl
  mul_smul g h p := by
    change ((g*h) • p.1,spaceCocycle U s hs (g*h) p.1 • p.2) =
      (g • (h • p.1),spaceCocycle U s hs g (h • p.1) • (spaceCocycle U s hs h p.1 • p.2))
    rw [mul_smul,spaceCocycle_mul,mul_smul]

omit [TopologicalSpace Y] in
theorem inducedSpace_smul (g : G) (p : InducedSpace U s hs Y) :
    g • p = (g • p.1, spaceCocycle U s hs g p.1 • p.2) := rfl

variable [ContinuousSMul U Y]

theorem continuous_spaceCocycle (t : Cosets U) : Continuous (fun g : G => spaceCocycle U s hs g t) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  have h : Continuous (fun g : G => s (g • t)) :=
    continuous_of_discreteTopology.comp (continuous_id.smul continuous_const)
  change Continuous (fun g : G => (spaceCocycle U s hs g t).val)
  simp_rw [spaceCocycle_val]
  exact (h.inv.mul continuous_id).mul (continuous_const (y := s t))

instance : ContinuousSMul G (InducedSpace U s hs Y) := by
  constructor
  let F : Cosets U × (G × Y) → InducedSpace U s hs Y := fun p =>
    (p.2.1 • p.1, spaceCocycle U s hs p.2.1 p.1 • p.2.2)
  have hF : Continuous F := by
    apply continuous_prod_of_discrete_left.mpr
    intro t
    change Continuous (fun p : G × Y => (p.1 • t, spaceCocycle U s hs p.1 t • p.2))
    exact (continuous_fst.smul continuous_const).prodMk
      (((continuous_spaceCocycle U s hs t).comp continuous_fst).smul continuous_snd)
  exact hF.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

omit [ContinuousSMul U Y] in
theorem spaceCocycle_recover (g : G) (t : Cosets U) :
    g = s (g • t) * (spaceCocycle U s hs g t).val * (s t)⁻¹ := by
  rw [spaceCocycle_val]
  group

variable [T2Space Y] [LocallyCompactSpace Y] [ProperSMul U Y]

theorem inducedSpace_proper : ProperSMul G (InducedSpace U s hs Y) := by
  apply MulAction.properSMul_iff_isCompact_setOfPred_inter_nonempty.mpr
  intro K L hK hL
  let I := Prod.fst '' K
  let J := Prod.fst '' L
  let D := {h : U | (h • (Prod.snd '' K) ∩ (Prod.snd '' L)).Nonempty}
  have hi : I.Finite := (hK.image continuous_fst).finite_of_discrete
  have hj : J.Finite := (hL.image continuous_fst).finite_of_discrete
  have hd : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty
    (hK.image continuous_snd) (hL.image continuous_snd)
  let : CompactSpace I := isCompact_iff_compactSpace.mp hi.isCompact
  let : CompactSpace J := isCompact_iff_compactSpace.mp hj.isCompact
  let : CompactSpace D := isCompact_iff_compactSpace.mp hd
  let F : J × D × I → G := fun p => s p.1.val * p.2.1.val.val * (s p.2.2.val)⁻¹
  have hF : Continuous F := by
    have h₁ : Continuous (fun p : J × D × I => s p.1.val) :=
      continuous_of_discreteTopology.comp (continuous_subtype_val.comp continuous_fst)
    have h₂ : Continuous (fun p : J × D × I => p.2.1.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd.fst)
    have h₃ : Continuous (fun p : J × D × I => s p.2.2.val) :=
      continuous_of_discreteTopology.comp (continuous_subtype_val.comp continuous_snd.snd)
    exact (h₁.mul h₂).mul h₃.inv
  have hclosed : IsClosed {g : G | (g • K ∩ L).Nonempty} := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let T := {p : G × K | p.1 • p.2.val ∈ L}
    have hT : IsClosed T := hL.isClosed.preimage
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
    have he : Prod.fst '' T = {g : G | (g • K ∩ L).Nonempty} := by
      ext g
      constructor
      · rintro ⟨⟨g,p⟩,hp,rfl⟩
        exact ⟨g • p.val,smul_mem_smul_set p.property,hp⟩
      · rintro ⟨z,hz,hl⟩
        obtain ⟨p,hp,rfl⟩ := mem_smul_set.mp hz
        exact ⟨(g,⟨p,hp⟩),hl,rfl⟩
    rw [← he]
    exact isClosedMap_fst_of_compactSpace _ hT
  apply (isCompact_range hF).of_isClosed_subset hclosed
  intro g hg
  obtain ⟨z, hz, hzL⟩ := hg
  obtain ⟨p, hp, rfl⟩ := mem_smul_set.mp hz
  let h := spaceCocycle U s hs g p.1
  have hh : h ∈ D := ⟨h • p.2, smul_mem_smul_set ⟨p,hp,rfl⟩, ⟨g • p,hzL,rfl⟩⟩
  exact ⟨(⟨g • p.1,g • p,hzL,rfl⟩,⟨h,hh⟩,⟨p.1,p,hp,rfl⟩), (spaceCocycle_recover U s hs g p.1).symm⟩

variable (h0 : s (origin U) = 1)

omit [TopologicalSpace Y] [ContinuousSMul U Y] [T2Space Y]
  [LocallyCompactSpace Y] [ProperSMul U Y] in
include h0 in
theorem inducedSpace_reach (t : Cosets U) (h : U) (y : Y) :
    @SMul.smul G (InducedSpace U s hs Y) (inducedSpaceAction U s hs).toSMul
      (s t * h.val) (origin U,y) = ((t,h • y) : InducedSpace U s hs Y) := by
  have he : (s t * h.val) • origin U = t := by
    rw [mul_smul,fixes_origin U h h.property,hs]
  change ((s t * h.val) • origin U, spaceCocycle U s hs (s t*h.val) (origin U) • y) = (t,h • y)
  apply Prod.ext he
  have hk : spaceCocycle U s hs (s t*h.val) (origin U) = h := by
    apply Subtype.ext
    rw [spaceCocycle_val,he,h0]
    group
  exact congrArg (fun k : U => k • y) hk

omit [ContinuousSMul U Y] [T2Space Y] [LocallyCompactSpace Y] [ProperSMul U Y] in
include h0 in
theorem inducedSpace_cocompact (K : Set Y) (hK : IsCompact K)
    (hcover : univ ⊆ (univ : Set U) • K) :
    ∃ L : Set (InducedSpace U s hs Y), IsCompact L ∧ univ ⊆ (univ : Set G) • L := by
  refine ⟨(fun y : Y => ((origin U,y) : InducedSpace U s hs Y)) '' K,
    hK.image (continuous_const.prodMk continuous_id), ?_⟩
  intro p _
  obtain ⟨h, _, y, hy, eh⟩ := hcover (mem_univ p.2)
  exact ⟨s p.1*h.val,mem_univ _, (origin U,y),⟨y,hy,rfl⟩,
    (inducedSpace_reach U s hs h0 p.1 h y).trans (Prod.ext rfl eh)⟩

section Classifying

variable {𝕜 : Type} [RCLike 𝕜]

def inducedSpaceCurry : C₀(InducedSpace U s hs Y, 𝕜) →⋆ₙₐ[𝕜] C₀(Cosets U, C₀(Y, 𝕜)) where
  toFun := curryC0Discrete
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [MulAction U Y] [ContinuousSMul U Y] [T2Space Y]
  [LocallyCompactSpace Y] [ProperSMul U Y] in
theorem inducedSpaceCurry_norm (f : C₀(InducedSpace U s hs Y, 𝕜)) :
    ‖inducedSpaceCurry U s hs f‖ ≤ ‖f‖ := norm_curryC0Discrete_le f

omit [T2Space Y] [LocallyCompactSpace Y] [ProperSMul U Y] in
theorem inducedSpaceCurry_equivariant (g : G) (f : C₀(InducedSpace U s hs Y, 𝕜)) :
    inducedSpaceCurry U s hs (zeroAtInftyAction (𝕜 := 𝕜) g f) =
      inducedAction (origin U) s hs
        ((zeroAtInftyAction (𝕜 := 𝕜) (G := U) (X := Y) (A := 𝕜)).restrict
          (inducedSpaceStabilizerEquiv U).toMonoidHom) g (inducedSpaceCurry U s hs f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro t
  apply ZeroAtInftyContinuousMap.ext
  intro y
  change f ((g⁻¹ • t, spaceCocycle U s hs g⁻¹ t • y) : InducedSpace U s hs Y) =
    f ((g⁻¹ • t, ((inducedSpaceStabilizerEquiv U) (inducedCocycle (origin U) s hs g t))⁻¹ • y) : InducedSpace U s hs Y)
  have e : spaceCocycle U s hs g⁻¹ t = ((inducedSpaceStabilizerEquiv U) (inducedCocycle (origin U) s hs g t))⁻¹ := by
    apply Subtype.ext
    change (spaceCocycle U s hs g⁻¹ t).val = ((inducedCocycle (origin U) s hs g t).val)⁻¹
    rw [spaceCocycle_val,inducedCocycle_val]
    group
  rw [e]

end Classifying

section ProperMap

variable {H S T : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace S]
  [MulAction H S] [ContinuousSMul H S] [TopologicalSpace T] [T2Space T]
  [LocallyCompactSpace T] [MulAction H T] [ProperSMul H T]

theorem isProperMap_of_cocompact_equivariant (f : S → T) (hf : Continuous f)
    (he : ∀ (g : H) x, f (g • x) = g • f x)
    (hc : ∃ K : Set S, IsCompact K ∧ univ ⊆ (univ : Set H) • K) : IsProperMap f := by
  obtain ⟨C,hC,hcover⟩ := hc
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf,?_⟩
  intro K hK
  let D := {g : H | (g • (f '' C) ∩ K).Nonempty}
  have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty (hC.image hf) hK
  apply (hD.smul_set hC).of_isClosed_subset (hK.isClosed.preimage hf)
  intro x hx
  obtain ⟨g,_,y,hy,rfl⟩ := hcover (mem_univ x)
  have hg : g ∈ D := ⟨g • f y,smul_mem_smul_set ⟨y,hy,rfl⟩, by rwa [← he]⟩
  exact ⟨g,hg,y,hy,rfl⟩

end ProperMap

end Bost.KK.Orbit
