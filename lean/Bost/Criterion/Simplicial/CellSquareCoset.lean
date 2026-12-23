module

public import Bost.Criterion.Simplicial.CellSquareEq
public import Bost.KK.Coproduct.Object

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise ENNReal

namespace Bost.Simplicial

universe u' v'

theorem coproduct_insert_self {Γ : Type v'} [Group Γ] [TopologicalSpace Γ] {ι : Type}
    [Countable ι] (X : ι → KK.Obj.{u'} ℂ Γ) (i : ι) (f : (X i).alg.carrier) :
    ((KK.Coproduct.ιHom X i).toHom f).val i = f := by
  change lp.single (E := fun k => (X k).alg.carrier) ⊤ i f i = f
  exact lp.single_apply_self _ _ _

theorem coproduct_insert_ne {Γ : Type v'} [Group Γ] [TopologicalSpace Γ] {ι : Type}
    [Countable ι] (X : ι → KK.Obj.{u'} ℂ Γ) (i k : ι) (h : k ≠ i) (f : (X i).alg.carrier) :
    ((KK.Coproduct.ιHom X i).toHom f).val k = 0 := by
  change lp.single (E := fun k => (X k).alg.carrier) ⊤ i f k = 0
  exact lp.single_apply_ne _ _ _ h

open KK KK.Orbit Analytic Statement MeyerNest MeyerNest.ClosedInduction Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H] {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s)

local instance cellFinalVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellFinalSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellFinalLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellFinalSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellFinalProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellFinalOpenLocallyCompact :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellFinalOpenSpace : ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellFinalOpenSpace' : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellFinalSubLocallyCompact :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellFinalSubSpace : ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellFinalStabilizerLocallyCompact (k : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) k) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) k).locallyCompactSpace

local instance cellFinalStabilizerSpace :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

variable (L : CellIndexSet (G := H) S (s := orbitFace H s i))
  (M : CellIndexSet (G := G) S (s := s))
  (Xt : Total (G := H) (E.restrict H) (S := S)) (Y : Total (G := G) E (S := S))
  (hY : ∀ (g : G), ∀ y ∈ stageSet E H Xt, g • y ∈ Y)
  (hcell : ∀ z : piece E Y (coreType (G := G) (faceOrbit G s)), z.val.val ∈ E.cellSet s M)
  (hX : ∀ w : CellSpace (E.restrict H) L, w.val ∈ Xt)
  (hk : ∀ w : CellSpace (E.restrict H) L,
    support (E.restrict H) w.val.2 ∈
      (coreType (G := H) (faceOrbit H (orbitFace H s i))).set)

variable (hM : ∀ (c : (faceStabilizer G s).toSubgroup) (x : shiftedSpace H i L),
  c • (x : S) ∈ M)

def blockValue (k : orbitIndex H s)
    (y : (doubleCosetBlock H (faceStabilizer G s) (cellTarget H i L) k).alg.carrier)
    (c : (faceStabilizer G s).toSubgroup) (j : Cosets (faceStabilizer H (orbitFace H s i)))
    (t : openCube ((orbitFace H s i).card - 1)) (l : L) : ℂ :=
  (((show C₀(Cosets (faceStabilizer H (orbitFace H s i)),
    C₀(openCube ((orbitFace H s i).card - 1),C₀(L,ℂ))) from y.val c) j) t) l

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH hc in
theorem doubleCoset_mem_iff (k : orbitIndex H s) (c : (faceStabilizer G s).toSubgroup)
    (j : Cosets (faceStabilizer H (orbitFace H s i))) :
    (c : G) * doubleCosetRep H (faceStabilizer G s) k *
        ((representatives (faceStabilizer H (orbitFace H s i)) j : H) : G) *
        (doubleCosetRep H (faceStabilizer G s) i)⁻¹ ∈ faceStabilizer G s ↔
      k = i ∧ j = origin (faceStabilizer H (orbitFace H s i)) := by
  have hr : representatives (faceStabilizer H (orbitFace H s i)) j ∈
      faceStabilizer H (orbitFace H s i) ↔ j = origin (faceStabilizer H (orbitFace H s i)) := by
    rw [← stabilizer_origin_iff,MulAction.mem_stabilizer_iff,representatives_smul]
  constructor
  · intro h
    let r : H := representatives (faceStabilizer H (orbitFace H s i)) j
    let a := doubleCosetRep H (faceStabilizer G s) i
    let b := doubleCosetRep H (faceStabilizer G s) k
    let d : (faceStabilizer G s).toSubgroup := ⟨(c : G) * b * (r : G) * a⁻¹,h⟩
    have e : doubleCosetClass H (faceStabilizer G s) (QuotientGroup.mk b) =
        doubleCosetClass H (faceStabilizer G s) (QuotientGroup.mk a) := by
      have l : ((c⁻¹ * d : (faceStabilizer G s).toSubgroup) : G) * a =
          b * (r : G) := by
        change (c : G)⁻¹ * ((c : G) * b * (r : G) * a⁻¹) * a = b * (r : G)
        group
      have m : (c⁻¹ * d) • (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b := by
        change QuotientGroup.mk (((c⁻¹ * d : (faceStabilizer G s).toSubgroup) : G) * a) = _
        rw [l,QuotientGroup.mk_mul_of_mem _ r.prop]
      exact (Quotient.sound ⟨c⁻¹ * d,m⟩ :
        doubleCosetClass H (faceStabilizer G s) (QuotientGroup.mk b) =
          doubleCosetClass H (faceStabilizer G s) (QuotientGroup.mk a))
    have q (t : orbitIndex H s) : doubleCosetClass H (faceStabilizer G s)
        (QuotientGroup.mk (doubleCosetRep H (faceStabilizer G s) t)) =
        doubleCosetEquiv H (faceStabilizer G s) t := by
      rw [mk_doubleCosetRep]
      exact Quotient.out_eq _
    have ki : k = i := (doubleCosetEquiv H (faceStabilizer G s)).injective
      ((q k).symm.trans (e.trans (q i)))
    refine ⟨ki,hr.mp ((mem_orbitStabilizer H s i _).mpr ?_)⟩
    have m : (c : G) * a ∈ Set.univ := Set.mem_univ _
    have l : a * (r : G) * a⁻¹ = (c : G)⁻¹ * ((c : G) * b * (r : G) * a⁻¹) := by
      have bk : b = a := by
        dsimp only [b,a]
        rw [ki]
      rw [bk]
      group
    change a * (r : G) * a⁻¹ ∈ faceStabilizer G s
    rw [l]
    exact mul_mem (inv_mem c.prop) h
  · rintro ⟨rfl,rfl⟩
    rw [representatives_origin]
    change (c : G) * _ * 1 * _ ∈ faceStabilizer G s
    rw [mul_one,mul_inv_cancel_right]
    exact c.prop

end Bost.Simplicial
