module

public import Bost.Criterion.Simplicial.CellBijectiveComponent
public import Bost.Criterion.Simplicial.CellBijectiveColimitDefs
public import Bost.Criterion.Simplicial.CellBijectiveColimit

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise DirectSum

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction
  Criterion.Haar

universe u v w

attribute [local instance] Top.group

theorem suspensionN_preserves_discrete {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
    (n : ℕ) (I : Type) :
    PreservesColimitsOfShape (Discrete I) (suspensionN.{u,v} (𝕜 := ℂ) (G := Γ) n) := by
  let : (KK.suspension : Obj.{u} ℂ Γ ⥤ Obj.{u} ℂ Γ).IsEquivalence := {}
  have h : ∀ m : ℕ, PreservesColimitsOfShape (Discrete I)
      (functorIterate (KK.suspension : Obj.{u} ℂ Γ ⥤ _) m) := by
    intro m
    induction m with
    | zero => rw [functorIterate]; infer_instance
    | succ m ih =>
      have : (KK.suspension : Obj.{u} ℂ Γ ⥤ _).IsEquivalence := {}
      rw [functorIterate]
      infer_instance
  exact preservesColimitsOfShape_of_natIso (suspensionIterateIso n).symm

theorem bijective_of_coproduct_squares {D : Type*} [Category D]
    (F : D ⥤ AddCommGrpCat.{w}) {I : Type} {Z : I → D} {Y : D}
    (ι : ∀ i, Z i ⟶ Y) (hc : IsColimit (Cofan.mk Y ι))
    (hp : PreservesColimit (Discrete.functor Z) F) {M : I → Type*} [∀ i, AddCommGroup (M i)]
    {N K : Type*} [AddCommGroup N] [AddCommGroup K] (σ : (⨁ i, M i) →+ K)
    (hσ : Function.Bijective σ) (θ : K →+ N) (eG : N ≃+ F.obj Y) (m : ∀ i, M i →+ F.obj (Z i))
    (mb : ∀ i, Function.Bijective (m i)) (κ : ∀ i, M i →+ K)
    (hκ : ∀ i x, σ (DirectSum.of M i x) = κ i x)
    (sq : ∀ i x, eG (θ (κ i x)) = F.map (ι i) (m i x)) :
    Function.Bijective θ := by
  have := hp
  let mm := DFinsupp.mapRange.addEquiv fun i => AddEquiv.ofBijective (m i) (mb i)
  have htop := directSum_bijective_of_preserves F ι hc
  have sq' : eG.toAddMonoidHom.comp (θ.comp σ) =
      (DirectSum.toAddMonoid fun i => (F.map (ι i)).hom).comp mm.toAddMonoidHom :=
    DirectSum.addHom_ext fun i x => by
      have r : mm (DirectSum.of M i x) = DirectSum.of (fun k => F.obj (Z k)) i (m i x) :=
        DFinsupp.mapRange_single (hf := fun k => map_zero (m k))
      change eG (θ (σ (DirectSum.of M i x))) =
        (DirectSum.toAddMonoid fun i => (F.map (ι i)).hom) (mm (DirectSum.of M i x))
      rw [r, DirectSum.toAddMonoid_of]
      exact (congrArg (fun z => eG (θ z)) (hκ i x)).trans (sq i x)
  have he : ⇑θ ∘ ⇑σ =
      eG.symm ∘ ⇑(DirectSum.toAddMonoid fun i => (F.map (ι i)).hom) ∘ mm :=
    funext fun z => eG.eq_symm_apply.mpr (DFunLike.congr_fun sq' z)
  refine (Function.Bijective.of_comp_iff θ hσ).mp ?_
  rw [he]
  exact eG.symm.bijective.comp (htop.comp mm.bijective)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance cellBijectiveVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

omit [ProperSMul G S] hc in
theorem subgroup_cells_subsingleton (B : Obj.{max u v} ℂ H) {s : Finset V} (hs : s ∉ E.faces)
    (j : ℤ) : Subsingleton ((system (E.restrict H) (S := S)
      (coreType (G := H) (faceOrbit G s))).Colim (coefficient B j)) := by
  have z (X : Total (E.restrict H) (S := S))
      (a : (system (E.restrict H) (S := S) (coreType (G := H) (faceOrbit G s))).obj X ⟶
        coefficient B j) : a = 0 := by
    have e : IsEmpty (piece (E.restrict H) X (coreType (G := H) (faceOrbit G s))) := by
      refine ⟨fun y => hs ?_⟩
      obtain ⟨g,hg⟩ := y.prop.1 1
      rw [image_one_smul] at hg
      have h : support (E.restrict H) y.val.val.2 ∈ E.faces :=
        support_mem_faces (E.restrict H) y.val.val.2
      have hg' : support (E.restrict H) y.val.val.2 = s.image (g • ·) := hg.symm
      rw [hg'] at h
      have k := E.smul_face g⁻¹ _ h
      rwa [image_inv_smul_smul] at k
    have k : 𝟙 (obj (E.restrict H) X (coreType (G := H) (faceOrbit G s))) = 0 := by
      have l : EquivHom.id (obj (E.restrict H) X (coreType (G := H) (faceOrbit G s))) =
          EquivHom.zero _ _ :=
        EquivHom.ext fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun y => e.elim y)
      rw [← ofHom_id,l,ofHom_zero]
    have m : 𝟙 ((system (E.restrict H) (S := S) (coreType (G := H) (faceOrbit G s))).obj X) =
        0 := by
      change 𝟙 (stab.obj (obj (E.restrict H) X (coreType (G := H) (faceOrbit G s)))) = 0
      exact (stab.map_id _).symm.trans ((congrArg stab.map k).trans (stab.map_zero _ _))
    rw [← Category.id_comp a,m,zero_comp]
  have w (x : (system (E.restrict H) (S := S) (coreType (G := H) (faceOrbit G s))).Colim
      (coefficient B j)) : x = 0 := by
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih X a => rw [z X a,map_zero]
  exact ⟨fun a b => (w a).trans (w b).symm⟩

theorem cellInduction_bijective_of_components [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [IsHaarMeasure μ] (B : Obj.{max u v} ℂ H) {s : Finset V} (hs : s ∈ E.faces) (j : ℤ)
    (h65 : ∀ (I : Type) [Countable I] (X : I → Obj.{max u v} ℂ (faceStabilizer G s)),
      PreservesColimit (Discrete.functor X) (Top.functor (G := faceStabilizer G s) S))
    (m : ∀ i : orbitIndex H s,
      (system (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient B j) →+
        Top.space (G := (faceStabilizer G s).toSubgroup) S
          (((doubleCosetInduction.{u,v} H (faceStabilizer G s) i).obj
            (sourceObject H B j)).suspN (7*(s.card - 1))))
    (mb : ∀ i, Function.Bijective (m i))
    (sq : ∀ i x, orbitTopEquiv E (S := S) hs (targetIso H μ B j)
        (cellInduction.{u,v} H E (S := S) μ B (faceOrbit G s) j
          (orbitInclusion H E s hs B i j x)) =
      (Top.functor (G := (faceStabilizer G s).toSubgroup) S).map
        ((suspensionN (7*(s.card - 1))).map
          (doubleCosetInclusion H (faceStabilizer G s) (sourceObject H B j) i)) (m i x)) :
    Function.Bijective (cellInduction.{u,v} H E (S := S) μ B (faceOrbit G s) j) := by
  let n := 7*(s.card - 1)
  let A := sourceObject H B j
  have hc0 : IsColimit (Cofan.mk ((A.ind H).res (faceStabilizer G s).toSubgroup)
      (fun i => doubleCosetInclusion H (faceStabilizer G s) A i)) :=
    IsColimit.ofIsoColimit (KK.Coproduct.isColimit
      (doubleCosetBlock H (faceStabilizer G s) A))
      (Cofan.ext (doubleCosetIso H (faceStabilizer G s) A).symm fun _ => rfl)
  have : PreservesColimitsOfShape (Discrete (orbitIndex H s))
      (suspensionN.{max u v,v} (𝕜 := ℂ) (G := (faceStabilizer G s).toSubgroup) n) :=
    suspensionN_preserves_discrete n _
  have hc1 : IsColimit (Cofan.mk
      (((A.ind H).res (faceStabilizer G s).toSubgroup).suspN n)
      (fun i => (suspensionN n).map (doubleCosetInclusion H (faceStabilizer G s) A i))) :=
    (isColimitMapCoconeCofanMkEquiv (suspensionN n)
      (fun i => (doubleCosetInduction.{u,v} H (faceStabilizer G s) i).obj A)
      (fun i => doubleCosetInclusion H (faceStabilizer G s) A i))
      (isColimitOfPreserves (suspensionN n) hc0)
  exact bijective_of_coproduct_squares (Top.functor (G := (faceStabilizer G s).toSubgroup) S)
    (fun i => (suspensionN n).map (doubleCosetInclusion H (faceStabilizer G s) A i)) hc1
    (h65 (orbitIndex H s) _) (faceOrbitSum H E (S := S) s hs B j)
    (faceOrbitSum_bijective H E (S := S) s hs B j)
    (cellInduction.{u,v} H E (S := S) μ B (faceOrbit G s) j)
    (orbitTopEquiv E (S := S) hs (targetIso H μ B j)) m mb
    (fun i => orbitInclusion H E s hs B i j) (fun i x => DirectSum.toAddMonoid_of _ _ _) sq

theorem cellInduction_bijective [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [IsHaarMeasure μ] (B : Obj.{max u v} ℂ H)
    (h62 : ∀ s ∈ E.faces, ∀ (i : orbitIndex H s)
      (D : Obj.{max u v} ℂ (doubleCosetStabilizer H (faceStabilizer G s) i)),
      Function.Bijective (inducedTop (G := (faceStabilizer G s).toSubgroup)
        (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar D (S := S)))
    (h65 : ∀ s ∈ E.faces, ∀ (I : Type) [Countable I]
      (X : I → Obj.{max u v} ℂ (faceStabilizer G s)),
      PreservesColimit (Discrete.functor X) (Top.functor (G := faceStabilizer G s) S))
    (s : Finset V) (j : ℤ) :
    Function.Bijective (cellInduction.{u,v} H E (S := S) μ B (faceOrbit G s) j) := by
  by_cases hs : s ∈ E.faces
  swap
  · have a := subgroup_cells_subsingleton H E (S := S) B hs j
    have b : Subsingleton ((system E (S := S) (coreType (G := G) (faceOrbit G s))).Colim
        (coefficient (B.ind H) j)) := cells_subsingleton E (S := S) (B.ind H) hs j
    exact ⟨fun x y _ => a.elim x y,fun y => ⟨0,b.elim _ y⟩⟩
  refine cellInduction_bijective_of_components.{u,v} H E (S := S) μ B hs j (h65 s hs)
    (fun i => orbitComponent.{u,v} H E (S := S) hs i (sourceObject.{u,v} H B j)
      (sourceIso.{u,v} H B j))
    (fun i => orbitComponent_bijective.{u,v} H E (S := S) hs i (sourceObject.{u,v} H B j)
      (sourceIso.{u,v} H B j) (h62 s hs i)) (fun i x =>
      (orbit_square.{u,v} H E (S := S) μ B hs i j x).trans
        (orbitComponent_inclusion.{u,v} H E (S := S) hs i (sourceObject.{u,v} H B j)
          (sourceIso.{u,v} H B j) x).symm)

end Bost.Simplicial
