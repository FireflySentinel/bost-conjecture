module

public import Bost.Criterion.Universal
public import Bost.KK.External
public import Bost.KK.Descent.Factorization.SplitExactGeneral
public import Bost.KK.InductionTensorFlipCore
public import Bost.Criterion.Gamma.TensorInduction

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Gamma

open KK KK.External OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] (D : Obj.{u} ℂ G) {I E Q : Obj.{u} ℂ G}
  (i : EquivHom I E) (p : EquivHom E Q) (s : EquivHom Q E)

theorem tensorRightHom_injective (hi : Function.Injective i.toHom) :
    Function.Injective (Obj.tensorRightHom D i).toHom := by
  intro a b h
  apply sub_eq_zero.mp
  apply shrinkEquiv.injective
  refine Eq.trans ?_ (map_zero shrinkDown).symm
  apply minimalMapBoth_jointly_injective_left (fun _ : Unit => i.toHom)
    (fun a M _ h => (NonUnitalStarAlgHom.norm_map i.toHom hi a).symm.le.trans (h ()))
  intro _
  have he : (Obj.tensorRightHom D i).toHom (a-b) = 0 := by rw [map_sub, h, sub_self]
  change minimalMapBoth i.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier) (shrinkEquiv (a-b)) = 0
  apply (shrinkEquiv.{u} (X := MinimalTensor E.alg.carrier D.alg.carrier)).symm.injective
  exact he.trans (map_zero shrinkUp.{u}).symm

theorem tensorRightHom_split (hs : ∀ q, p.toHom (s.toHom q) = q)
    (q : (Q.tensor D).alg.carrier) :
    (Obj.tensorRightHom D p).toHom ((Obj.tensorRightHom D s).toHom q) = q := by
  have h : p.toHom.comp s.toHom = NonUnitalStarAlgHom.id ℂ Q.alg.carrier :=
    NonUnitalStarAlgHom.ext hs
  change ((External.tensorMap p.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier)).comp
    (External.tensorMap s.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier))) q = q
  rw [← External.tensorMap_comp, h, NonUnitalStarAlgHom.comp_id, External.tensorMap_id]
  rfl

theorem tensorRightHom_exact (hi : Function.Injective i.toHom)
    (hker : ∀ e, p.toHom e = 0 ↔ ∃ a, i.toHom a = e) (hs : ∀ q, p.toHom (s.toHom q) = q)
    (z : (E.tensor D).alg.carrier) :
    (Obj.tensorRightHom D p).toHom z = 0 ↔ ∃ a, (Obj.tensorRightHom D i).toHom a = z := by
  let Ti : External.Tensor I.alg.carrier D.alg.carrier →⋆ₙₐ[ℂ]
      External.Tensor E.alg.carrier D.alg.carrier :=
    External.tensorMap i.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier)
  let Tp : External.Tensor E.alg.carrier D.alg.carrier →⋆ₙₐ[ℂ]
      External.Tensor Q.alg.carrier D.alg.carrier :=
    External.tensorMap p.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier)
  let Ts : External.Tensor Q.alg.carrier D.alg.carrier →⋆ₙₐ[ℂ]
      External.Tensor E.alg.carrier D.alg.carrier :=
    External.tensorMap s.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier)
  have hTp : Continuous Tp := AddMonoidHomClass.continuous_of_bound Tp 1 fun x => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le Tp x
  have hTs : Continuous Ts := AddMonoidHomClass.continuous_of_bound Ts 1 fun x => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le Ts x
  have hcl : IsClosed (Set.range Ti) :=
    (AddMonoidHomClass.isometry_of_norm Ti (NonUnitalStarAlgHom.norm_map Ti
      (tensorRightHom_injective D i hi))).isClosedEmbedding.isClosed_range
  let z' : External.Tensor E.alg.carrier D.alg.carrier := z
  change Tp z' = 0 ↔ ∃ a, Ti a = z'
  constructor
  · intro hz
    have h : ∀ w, w - Ts (Tp w) ∈ Set.range Ti := by
      intro w
      refine Regular.tensor_closed_induction (A := E.alg.carrier) (B := D.alg.carrier)
        (p := fun w => w - Ts (Tp w) ∈ Set.range Ti)
        (hcl.preimage (continuous_id.sub (hTs.comp hTp))) ?_ ?_ ?_ (fun e d => ?_) w
      · exact ⟨0, by rw [map_zero, map_zero, map_zero, sub_zero]⟩
      · rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        refine ⟨x + y, ?_⟩
        rw [map_add, hx, hy, map_add, map_add]
        abel
      · rintro c a ⟨x, hx⟩
        exact ⟨c • x, by rw [map_smul, hx, map_smul, map_smul, smul_sub]⟩
      · obtain ⟨a, ha⟩ := (hker (e - s.toHom (p.toHom e))).mp (by
          rw [map_sub, hs, sub_self])
        refine ⟨External.shrinkUp (minimalElementary a d), ?_⟩
        rw [External.tensorMap_elem, External.tensorMap_elem, External.tensorMap_elem, ha]
        refine eq_sub_of_add_eq ((map_add External.shrinkUp _ _).symm.trans
          (congrArg External.shrinkUp (Subtype.ext ?_)))
        change spatialElementary (e - s.toHom (p.toHom e)) d +
          spatialElementary (s.toHom (p.toHom e)) d = spatialElementary e d
        rw [← spatialElementary_add_left, sub_add_cancel]
    have h' := h z'
    rwa [hz, map_zero, sub_zero] at h'
  · rintro ⟨a, rfl⟩
    have h : p.toHom.comp i.toHom = (EquivHom.zero I Q).toHom :=
      NonUnitalStarAlgHom.ext fun x => (hker _).mpr ⟨x, rfl⟩
    change ((External.tensorMap p.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier)).comp
      (External.tensorMap i.toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier))) a = 0
    rw [← External.tensorMap_comp, h]
    refine Regular.tensor_closed_induction (A := I.alg.carrier) (B := D.alg.carrier)
      (p := fun a => External.tensorMap (EquivHom.zero I Q).toHom
        ((NonUnitalStarAlgHom.id ℂ D.alg.carrier).comp
          (NonUnitalStarAlgHom.id ℂ D.alg.carrier)) a = 0)
      (isClosed_eq (AddMonoidHomClass.continuous_of_bound _ 1 fun x => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le _ x) continuous_const)
      (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x hx => by rw [map_smul, hx, smul_zero]) (fun x d => ?_) a
    rw [External.tensorMap_elem]
    refine (congrArg External.shrinkUp (Subtype.ext ?_)).trans (map_zero External.shrinkUp)
    change spatialElementary (0 : Q.alg.carrier) d = 0
    have h₀ := spatialElementary_smul_left (0 : ℂ) (0 : Q.alg.carrier) d
    rwa [zero_smul, zero_smul] at h₀

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem tensorRight_splitExact :
    Criterion.SplitExact (𝕜 := ℂ) (G := G)
      (tensorRightStar (D : StarObj.{u} ℂ G) ⋙ KK.toKK) := by
  intro I E Q i p s hi hker hs
  exact KK.Factorization.splitExact _ _ (Obj.tensorRightHom (D : Obj.{u} ℂ G) s)
    (tensorRightHom_injective D i hi) (tensorRightHom_exact D i p s hi hker hs)
    (tensorRightHom_split D p s hs)

end Bost.Criterion.Gamma
