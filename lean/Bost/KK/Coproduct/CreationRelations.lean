module

public import Bost.KK.Coproduct.Creation

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (z : (obj X).Cycle Y)


local notation "R" => GAlgebra.carrier (Obj.alg (obj X))

local notation "M" => carriers (pieces z)
local notation "H" => moduleSum M
local notation "P" => pre M (Fact.out : IsCStar 𝕜 Y.alg.carrier)
local notation "N" => EquivariantHilbertModule.hilbert
    (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle z))

local notation "W" => equivariant (modules (pieces z))

theorem creation_inner (a b : R) (x y : (H).V) :
    (N).inner (creation z a x) (creation z b y) =
      (H).inner x (representation (pieces z) (star a*b) y) := by
  have hd := (P).denseRange_embed.prodMap (P).denseRange_embed
  refine isClosed_property hd (isClosed_eq
    ((N).continuous_pairing.comp ((creation z a).continuous.prodMap (creation z b).continuous))
    ((H).continuous_pairing.comp
      (continuous_id.prodMap (representation (pieces z) (star a*b)).continuous))) ?_ (x,y)
  rintro ⟨s,t⟩
  change (N).inner (creationAt z a ((P).embed s)) (creationAt z b ((P).embed t)) =
    (H).inner ((P).embed s) (representation (pieces z) (star a*b) ((P).embed t))
  rw [creationAt_embed, creationAt_embed]
  exact finiteCreation_inner z a b s t

theorem creation_rep (a b : R) (x : (H).V) :
    z.representation a (creation z b x) = creation z (a*b) x := by
  suffices (z.representation a).comp (creation z b) = creation z (a*b) from
    DFunLike.congr_fun this x
  apply ext M
  intro i y
  erw [ContinuousLinearMap.comp_apply, creation_inj, creation_inj, ← components_mul, map_mul]
  rfl

theorem creation_grade (a : R) (x : (H).V) :
    z.grading.val (creation z a x) = creation z a ((grade (pieces z)).val x) := by
  suffices z.grading.val.comp (creation z a) = (creation z a).comp (grade (pieces z)).val from
    DFunLike.congr_fun this x
  apply ext M
  intro i y
  change z.grading.val (creation z a (inj M i y)) =
    creation z a ((grade (pieces z)).val (inj M i y))
  erw [grade_inj, creation_inj, creation_inj]
  exact DFunLike.congr_fun (z.representation_even _) y

theorem creation_act (g : G) (a : R) (x : (H).V) :
    z.E.act g (creation z a x) = creation z ((obj X).alg.action g a) ((W).act g x) := by
  suffices (z.E.act g).toContinuousLinearEquiv.toContinuousLinearMap.comp (creation z a) =
      (creation z ((obj X).alg.action g a)).comp ((W).act g).toContinuousLinearEquiv.toContinuousLinearMap from
    DFunLike.congr_fun this x
  apply ext M
  intro i y
  change z.E.act g (creation z a (inj M i y)) =
    creation z ((obj X).alg.action g a) ((W).act g (inj M i y))
  erw [creation_inj, act_inj, creation_inj, (component X i).equivariant,
    ← z.representation_equivariant, EquivariantHilbertModule.translateMap_apply]
  change _ = z.E.act g (z.representation _ (z.E.act g⁻¹ (z.E.act g y)))
  erw [← EquivariantHilbertModule.act_mul, inv_mul_cancel, EquivariantHilbertModule.act_one]

end Bost.KK.Coproduct
