module

public import Bost.Criterion.Simplicial.CellSquareFinal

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

local instance cellSquareEqVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareEqSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareEqLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellSquareEqSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellSquareEqProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellSquareEqOpenLocallyCompact :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellSquareEqOpenSpace : ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareEqOpenSpace' : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareEqSubLocallyCompact :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellSquareEqSubSpace : ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellSquareEqStabilizerLocallyCompact (k : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) k) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) k).locallyCompactSpace

local instance cellSquareEqStabilizerSpace :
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

theorem equivHom_comp_value {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {X Y Z : KK.Obj.{max u v} ℂ Γ} (f : EquivHom X Y) (g : EquivHom Y Z) (a : X.alg.carrier) :
    (f.comp g).toHom a = g.toHom (f.toHom a) := rfl

theorem equivHom_pullback_value {Γ Δ : Type v} [Group Γ] [TopologicalSpace Γ] [Group Δ]
    [TopologicalSpace Δ] (q : Γ →* Δ) (hq : Continuous q) {X Y : KK.Obj.{max u v} ℂ Δ}
    (f : EquivHom X Y) (a : X.alg.carrier) :
    (f.pullback q hq).toHom a = f.toHom a := rfl

theorem equivHom_chain {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {A B C D X Y : KK.Obj.{max u v} ℂ Γ} (f : EquivHom A B) (g : EquivHom B C)
    (h : EquivHom C D) (p : EquivHom A X) (q : EquivHom X Y) (r : EquivHom Y D)
    (k : ∀ a, h.toHom (g.toHom (f.toHom a)) = r.toHom (q.toHom (p.toHom a))) :
    f.comp (g.comp h) = p.comp (q.comp r) :=
  EquivHom.ext k

theorem indHom_val {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ] (K : Subgroup Γ)
    [IsClosed (K : Set Γ)] {X Y : KK.Obj.{max u v} ℂ K} (f : EquivHom X Y)
    (a : (X.ind K).alg.carrier) (c : Γ) :
    ((ClosedInduction.indHom K f).toHom a).val c = f.toHom (a.val c) := rfl

def blockMap :
    EquivHom (((spaceObj (G := doubleCosetStabilizer H (faceStabilizer G s) i) ℂ
        (shiftedSpace H i L)).suspN ((orbitFace H s i).card - 1)).ind
          (doubleCosetStabilizer H (faceStabilizer G s) i))
      (doubleCosetBlock H (faceStabilizer G s) (cellTarget H i L) i) :=
  ClosedInduction.indHom (doubleCosetStabilizer H (faceStabilizer G s) i) (coordinateHom H i L)

theorem doubleCosetHom_value {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
    (K : Subgroup Γ) [IsClosed (K : Set Γ)] (C : OpenSubgroup Γ) (B : KK.Obj.{max u v} ℂ K)
    {W : KK.Obj.{max u v} ℂ Γ} (β : EquivHom W (B.ind K))
    (z : (W.res C.toSubgroup).alg.carrier) (k : DoubleCosetIndex K C) (c : C.toSubgroup) :
    (((doubleCosetHom K C B).toHom
        ((β.pullback C.toSubgroup.subtype continuous_subtype_val).toHom z)).val k).val c =
      (β.toHom z).val ((c : Γ) * doubleCosetRep K C k) := rfl

theorem cellSquare_star :
    (cellNuHom E hs M).comp
        (((cellBetaHom H E hs i L M Xt Y hY hcell hX hk).pullback
            (faceStabilizer G s).toSubgroup.subtype continuous_subtype_val).comp
          (doubleCosetHom H (faceStabilizer G s) (cellTarget H i L))) =
      (swapHom H E hs i L M hM ν).comp
        ((ClosedInduction.indHom (doubleCosetStabilizer H (faceStabilizer G s) i)
            (coordinateHom H i L)).comp
          (Coproduct.ιHom (doubleCosetBlock H (faceStabilizer G s) (cellTarget H i L)) i)) := by
  have key : (cellNuHom E hs M).comp
        (((cellBetaHom H E hs i L M Xt Y hY hcell hX hk).pullback
            (faceStabilizer G s).toSubgroup.subtype continuous_subtype_val).comp
          (doubleCosetHom H (faceStabilizer G s) (cellTarget H i L))) =
      (swapHom H E hs i L M hM ν).comp
        ((blockMap H i L).comp
          (Coproduct.ιHom (doubleCosetBlock H (faceStabilizer G s) (cellTarget H i L)) i)) := by
    refine equivHom_chain _ _ _ _ _ _ fun φ => ?_
    have v (c : (faceStabilizer G s).toSubgroup)
        (j : Cosets (faceStabilizer H (orbitFace H s i)))
        (t : openCube ((orbitFace H s i).card - 1)) (l : L) :
        blockValue H i L i ((blockMap H i L).toHom ((swapHom H E hs i L M hM ν).toHom φ)) c j t l =
          if j = origin (faceStabilizer H (orbitFace H s i)) then
            ((show C₀(openCube (s.card - 1),C₀(M,ℂ)) from φ) (orbitCube H E s i hs t))
              ⟨c • (doubleCosetRep H (faceStabilizer G s) i • (l : S)),
                hM c ⟨_,mem_shiftedSpace H i L l⟩⟩
          else 0 := by
      have d : ((blockMap H i L).toHom ((swapHom H E hs i L M hM ν).toHom φ)).val c =
          (coordinateHom H i L).toHom (((swapHom H E hs i L M hM ν).toHom φ).val c) :=
        indHom_val _ _ _ _
      refine (congrArg (fun z : C₀(Cosets (faceStabilizer H (orbitFace H s i)),
        C₀(openCube ((orbitFace H s i).card - 1),C₀(L,ℂ))) => ((z j) t) l) d).trans ?_
      refine (coordinateHom_value H i L (((swapHom H E hs i L M hM ν).toHom φ).val c) j t l).trans ?_
      by_cases hj : j = origin (faceStabilizer H (orbitFace H s i))
      · rw [ite_eq_left hj,ite_eq_left hj]
        refine (swapHom_value H E hs i L M hM ν φ c t _).trans (congrArg _ (Subtype.ext ?_))
        exact congrArg (fun y : S => c • y)
          (show (doubleCosetRep H (faceStabilizer G s) i)⁻¹⁻¹ • (l : S) =
            doubleCosetRep H (faceStabilizer G s) i • (l : S) by rw [inv_inv])
      · rw [ite_eq_right hj,ite_eq_right hj]
    have r := insert_value H E hs i L M hM φ
      ((blockMap H i L).toHom ((swapHom H E hs i L M hM ν).toHom φ)) v
    have q := cellBeta_value H E hs i L M Xt Y hY hcell hX hk hM φ
    generalize (blockMap H i L).toHom ((swapHom H E hs i L M hM ν).toHom φ) = f at r ⊢
    refine Subtype.ext (lp.ext (funext fun k => ?_))
    refine Subtype.ext (BoundedContinuousFunction.ext fun c => ?_)
    refine ZeroAtInftyContinuousMap.ext fun j => ?_
    refine ZeroAtInftyContinuousMap.ext
      (β := C₀(L,ℂ)) (α := openCube ((orbitFace H s i).card - 1)) fun t => ?_
    refine ZeroAtInftyContinuousMap.ext fun l => ?_
    have d := doubleCosetHom_value H (faceStabilizer G s) (cellTarget H i L)
      (cellBetaHom H E hs i L M Xt Y hY hcell hX hk) ((cellNuHom E hs M).toHom φ) k c
    exact (congrArg (fun z : C₀(Cosets (faceStabilizer H (orbitFace H s i)),
        C₀(openCube ((orbitFace H s i).card - 1),C₀(L,ℂ))) => ((z j) t) l) d).trans
      ((q ((c : G) * doubleCosetRep H (faceStabilizer G s) k) j t l).trans (r k c j t l).symm)
  exact key

end Bost.Simplicial
