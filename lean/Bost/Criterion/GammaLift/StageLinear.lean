module

public import Bost.Criterion.GammaLift.StageSupported
public import Bost.Criterion.GammaLift.Push
public import Bost.Criterion.GammaLift.CentralRoof

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Criterion.Haar.Top Criterion.Gamma
  Bost.Amenable.HigsonKasparov

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  (P : ProperSupportedObject.{u,v} G) (c : (Obj.unit : Obj.{u} ℂ G).Cycle P.obj)
  (κ : Weight (Y := Z) μ) (hess : Essential c) (hsa : star c.operator = c.operator)
  (hn : ‖c.operator‖ ≤ 1) (W : CocompactSubspace G (Z × P.space))
  (hW : ∀ (y : Z) (h : C₀(P.space, ℂ)), FiberVanishes P W y h →
    (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) * central P c.E.hilbert h = 0)
  {L : CocompactSubspace G S} (f : StageMap W L)

local instance : ProperSMul G (Z × P.space) := Bost.Simplicial.properSMul_prod

omit [T2Space G] in
theorem idealCycle_linear (g : C₀(L, ℂ)) (a : (spaceObj ℂ W).alg.carrier)
    (x : (idealCycle μ P c κ hess hsa hn W hW).E.hilbert.V) :
    (idealCycle μ P c κ hess hsa hn W hW).representation
        (((pullbackCentral (G := G) f).hom g).fst a) x =
      (moduleCentral (supportedCentral P W f)
          (idealCycle μ P c κ hess hsa hn W hW).E.hilbert g).val
        ((idealCycle μ P c κ hess hsa hn W hW).representation a x) := by
  let N := idealSubmodule P W c.E
  let K : C₀(Z × P.space, ℂ) := liftedFunction P W f g
  have hm : ∀ v : N.module.V, (multiplier P c.E.hilbert K).val v.1 ∈ N.vectors := fun v =>
    multiplier_mem P W c.E K v.1 v.2
  have h1 : (moduleCentral (supportedCentral P W f) N.module g).val =
      N.restrictCLM (multiplier P c.E.hilbert K).val fun v hv => hm ⟨v, hv⟩ := by
    refine adjointable_ext_right N.module fun d z => ?_
    rw [moduleCentral_right]
    refine Subtype.ext (ZeroAtInftyContinuousMap.ext fun y => ?_)
    change c.E.hilbert.right (secVal P W d y * P.centerHom (slice y K)) (z.1 y) =
      c.E.hilbert.right (P.centerHom (slice y K)) (c.E.hilbert.right (secVal P W d y) (z.1 y))
    exact c.E.hilbert.right_mul _ _ _
  refine Eq.trans ?_ (DFunLike.congr_fun h1.symm _)
  refine Subtype.ext ?_
  change (representation P c W N rfl (stagePull (G := G) f g * show C₀(W, ℂ) from a) x).1 =
    (multiplier P c.E.hilbert K).val (representation P c W N rfl a x).1
  refine (action_eq P c W N rfl (stagePull (G := G) f g * show C₀(W, ℂ) from a)
    (extension P W (show C₀(W, ℂ) from a) * K) (fun z => ?_) x).trans
    (ZeroAtInftyContinuousMap.ext fun y => ?_)
  · change extension P W (show C₀(W, ℂ) from a) z * liftedFunction P W f g z =
      g (f.map z) * (show C₀(W, ℂ) from a) z
    rw [extension_apply, liftedFunction_apply, mul_comm]
  · change c.E.hilbert.right (P.centerHom (slice y (extension P W (show C₀(W, ℂ) from a) * K)))
        (x.1 y) =
      c.E.hilbert.right (P.centerHom (slice y K))
        (c.E.hilbert.right (P.centerHom (slice y (extension P W (show C₀(W, ℂ) from a))))
          (x.1 y))
    rw [map_mul, map_mul, c.E.hilbert.right_mul]

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem pull_linear (g : C₀(L, ℂ)) (a : (spaceObj ℂ L).alg.carrier) :
    (StageMap.pull (G := G) (𝕜 := ℂ) f).toHom
        (((pullbackCentral (G := G) (StageMap.inclusion le_rfl : StageMap L L)).hom g).fst a) =
      ((pullbackCentral (G := G) f).hom g).fst
        ((StageMap.pull (G := G) (𝕜 := ℂ) f).toHom a) := by
  change stagePull (G := G) f
      (stagePull (G := G) (StageMap.inclusion le_rfl : StageMap L L) g *
        show C₀(L, ℂ) from a) =
    stagePull (G := G) f g * stagePull (G := G) f (show C₀(L, ℂ) from a)
  rw [map_mul]
  rfl

theorem natural_pull_idealCycle
    (F : Obj.{u} ℂ G ⥤ AddCommGrpCat.{w}) [F.Additive] {C : Obj.{u} ℂ G}
    (α : ∀ A : Obj.{u} ℂ G, CentralAction A L → (F.obj A →+ (C ⟶ A)))
    (hα : ∀ (A B : Obj.{u} ℂ G) (θ : CentralAction A L) (θ' : CentralAction B L)
      (e : EquivHom A B),
      (∀ (h : C₀(L, ℂ)) (a : A.alg.carrier),
        e.toHom ((θ.hom h).fst a) = (θ'.hom h).fst (e.toHom a)) →
      ∀ z : F.obj A, α B θ' (F.map (ofHom e) z) = α A θ z ≫ ofHom e) :
    Natural F α (pullbackCentral (G := G) (StageMap.inclusion le_rfl : StageMap L L))
      (supportedCentral P W f)
      (ofHom f.pull ≫ cls (idealCycle μ P c κ hess hsa hn W hW)) := by
  refine natural_comp (natural_hom F α hα _ (pullbackCentral (G := G) f) f.pull
    fun g a => pull_linear P W f g a) ?_
  exact natural_cls F α hα (pullbackCentral (G := G) f) (supportedCentral P W f)
    (idealCycle μ P c κ hess hsa hn W hW)
    fun g a x => idealCycle_linear μ P c κ hess hsa hn W hW f g a x

end Bost.Criterion.GammaLift
