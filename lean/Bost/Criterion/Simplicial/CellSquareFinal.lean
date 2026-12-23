module

public import Bost.Criterion.Simplicial.CellSquareCoset

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise ENNReal

namespace Bost.Simplicial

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

local instance cellStarEqVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellStarEqSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellStarEqLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellStarEqSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellStarEqProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellStarEqOpenLocallyCompact :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellStarEqOpenSpace : ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellStarEqOpenSpace' : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellStarEqSubLocallyCompact :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellStarEqSubSpace : ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellStarEqStabilizerLocallyCompact (k : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) k) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) k).locallyCompactSpace

local instance cellStarEqStabilizerSpace :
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

variable [MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i)]
  [BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i)]
  (ν : Measure (doubleCosetStabilizer H (faceStabilizer G s) i)) [IsHaarMeasure ν]

omit [Countable V] in
theorem coordinate_swap_value
    (φ : ((c0Obj ℂ (H := faceStabilizer G s) M).suspN (s.card - 1)).alg.carrier)
    (c : (faceStabilizer G s).toSubgroup)
    (j : Cosets (faceStabilizer H (orbitFace H s i)))
    (t : openCube ((orbitFace H s i).card - 1)) (l : L) :
    (((show C₀(Cosets (faceStabilizer H (orbitFace H s i)),
        C₀(openCube ((orbitFace H s i).card - 1),C₀(L,ℂ))) from
      (((ClosedInduction.indHom (doubleCosetStabilizer H (faceStabilizer G s) i)
          (coordinateHom H i L)).toHom ((swapHom H E hs i L M hM ν).toHom φ)).val c)) j) t) l =
      if j = origin (faceStabilizer H (orbitFace H s i)) then
        ((show C₀(openCube (s.card - 1),C₀(M,ℂ)) from φ) (orbitCube H E s i hs t))
          ⟨c • (doubleCosetRep H (faceStabilizer G s) i • (l : S)),
            hM c ⟨_,mem_shiftedSpace H i L l⟩⟩
      else 0 := by
  refine (coordinateHom_value H i L (((swapHom H E hs i L M hM ν).toHom φ).val c) j t l).trans ?_
  by_cases hj : j = origin (faceStabilizer H (orbitFace H s i))
  · rw [ite_eq_left hj,ite_eq_left hj]
    refine (swapHom_value H E hs i L M hM ν φ c t _).trans (congrArg _ (Subtype.ext ?_))
    exact congrArg (fun y : S => c • y)
      (show (doubleCosetRep H (faceStabilizer G s) i)⁻¹⁻¹ • (l : S) =
        doubleCosetRep H (faceStabilizer G s) i • (l : S) by rw [inv_inv])
  · rw [ite_eq_right hj,ite_eq_right hj]

omit [Countable V] hc [ProperSMul G S]
  [MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i)]
  [BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i)] in
theorem insert_value
    (φ : ((c0Obj ℂ (H := faceStabilizer G s) M).suspN (s.card - 1)).alg.carrier)
    (f : (doubleCosetBlock H (faceStabilizer G s) (cellTarget H i L) i).alg.carrier)
    (hv : ∀ c j t l, blockValue H i L i f c j t l =
      if j = origin (faceStabilizer H (orbitFace H s i)) then
        ((show C₀(openCube (s.card - 1),C₀(M,ℂ)) from φ) (orbitCube H E s i hs t))
          ⟨c • (doubleCosetRep H (faceStabilizer G s) i • (l : S)),
            hM c ⟨_,mem_shiftedSpace H i L l⟩⟩
      else 0)
    (k : orbitIndex H s) (c : (faceStabilizer G s).toSubgroup)
    (j : Cosets (faceStabilizer H (orbitFace H s i)))
    (t : openCube ((orbitFace H s i).card - 1)) (l : L) :
    blockValue H i L k
        (((Coproduct.ιHom (doubleCosetBlock H (faceStabilizer G s) (cellTarget H i L)) i).toHom
          f).val k) c j t l =
      if h : (c : G) * doubleCosetRep H (faceStabilizer G s) k *
          ((representatives (faceStabilizer H (orbitFace H s i)) j : H) : G) *
          (doubleCosetRep H (faceStabilizer G s) i)⁻¹ ∈ faceStabilizer G s then
        ((show C₀(openCube (s.card - 1),C₀(M,ℂ)) from φ) (orbitCube H E s i hs t))
          ⟨(⟨_,h⟩ : (faceStabilizer G s).toSubgroup) •
            (doubleCosetRep H (faceStabilizer G s) i • (l : S)),
            hM ⟨_,h⟩ ⟨_,mem_shiftedSpace H i L l⟩⟩
      else 0 := by
  by_cases h : k = i
  · subst k
    rw [coproduct_insert_self]
    refine (hv c j t l).trans ?_
    by_cases hj : j = origin (faceStabilizer H (orbitFace H s i))
    · have m := (doubleCoset_mem_iff H i i c j).mpr ⟨rfl,hj⟩
      rw [dite_eq_left m,ite_eq_left hj]
      refine congrArg _ (Subtype.ext ?_)
      change (c : G) • doubleCosetRep H (faceStabilizer G s) i • (l : S) =
        ((c : G) * doubleCosetRep H (faceStabilizer G s) i *
          ((representatives (faceStabilizer H (orbitFace H s i)) j : H) : G) *
          (doubleCosetRep H (faceStabilizer G s) i)⁻¹) •
          doubleCosetRep H (faceStabilizer G s) i • (l : S)
      refine congrArg (fun g : G => g • doubleCosetRep H (faceStabilizer G s) i • (l : S)) ?_
      rw [hj,representatives_origin,OneMemClass.coe_one,mul_one,mul_inv_cancel_right]
    · have m : ¬(c : G) * doubleCosetRep H (faceStabilizer G s) i *
          ((representatives (faceStabilizer H (orbitFace H s i)) j : H) : G) *
          (doubleCosetRep H (faceStabilizer G s) i)⁻¹ ∈ faceStabilizer G s :=
        fun m => hj ((doubleCoset_mem_iff H i i c j).mp m).2
      rw [dite_eq_right m,ite_eq_right hj]
  · have m : ¬(c : G) * doubleCosetRep H (faceStabilizer G s) k *
        ((representatives (faceStabilizer H (orbitFace H s i)) j : H) : G) *
        (doubleCosetRep H (faceStabilizer G s) i)⁻¹ ∈ faceStabilizer G s :=
      fun m => h ((doubleCoset_mem_iff H i k c j).mp m).1
    rw [coproduct_insert_ne _ i k h,dite_eq_right m]
    rfl

end Bost.Simplicial
