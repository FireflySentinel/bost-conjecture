module

public import Bost.KK.Descent.Factorization.SplitCycle
public import Bost.KK.Descent.Factorization.QuasihomHomotopy
public import Bost.KK.Descent.Factorization.PushProduct
public import Bost.KK.Zero

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap

namespace Bost.KK.Factorization.Kernel

open Analytic Statement _root_.Bost.KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A X Y : Obj.{u} 𝕜 G} (p : EquivHom X Y) (f g : EquivHom A X)
  (hfg : ∀ a : A.alg.carrier, f.toHom a - g.toHom a ∈ sub p)

set_option backward.isDefEq.respectTransparency false

local instance : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance : Fact (IsCStar 𝕜 (sub p)) := ⟨kernelIsCStar p⟩

local notation "M" => selfModule p
local notation "N" => ambientModule p
local notation "S" => sumModule (selfModule p) (selfModule p)
local notation "TT" => sumModule (ambientModule p) (ambientModule p)

def sumInclusion : (S).V →L[𝕜] (TT).V :=
  (prodToSum N N).comp (sumToProd M M)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem sumInclusion_surjective : Function.Surjective (sumInclusion p) :=
  fun z => ⟨sumMk M M z.1 z.2,SumSpace.ext rfl rfl⟩

def kernelPushWitness : KasparovCycle.PushWitness (kernelSelfCycle p f g hfg).toKasparovCycle
    (incl p).toHom (kernelCycle p f g hfg).toKasparovCycle where
  T := (TT).right.flip.comp (sumInclusion p)
  inner e e' b b' := by
    change (TT).inner ((TT).right b (sumInclusion p e)) ((TT).right b' (sumInclusion p e')) = _
    rw [(TT).inner_right_left,(TT).inner_right]
    rfl
  right e b b' := (TT).right_mul b b' (sumInclusion p e)
  dense := by
    let S₀ := Submodule.span 𝕜 (Set.range fun q : (S).V × X.alg.carrier => (TT).right q.2 (sumInclusion p q.1))
    obtain ⟨x,hx⟩ := (kernelCycle p f g hfg).countablyGenerated
    refine hx.mono ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨n,b,rfl⟩
    obtain ⟨e,he⟩ := sumInclusion_surjective p (x n)
    exact Submodule.subset_span ⟨(e,b),congrArg ((TT).right b) he⟩
  rep a e b := by
    apply SumSpace.ext <;> apply Subtype.ext
    · exact (mul_assoc (f.toHom a) e.1.val b).symm
    · exact (mul_assoc (g.toHom a) e.2.val b).symm
  grading e b := by
    apply SumSpace.ext
    · rfl
    · apply Subtype.ext
      exact (neg_mul _ _).symm
  act t e b := by
    apply SumSpace.ext <;> apply Subtype.ext <;> exact map_mul (X.alg.action t) _ _
  operator e b := SumSpace.ext rfl rfl

theorem kernelSelf_push : cls (kernelSelfCycle p f g hfg) ≫ ofHom (incl p) = cls (kernelCycle p f g hfg) := by
  rw [ofHom_eq_cls_selfCycle]
  exact comp_eq_of_isKasparovProduct _ _ _
    (pushWitnessProduct _ (incl p).toHom (incl p).norm_le (incl p).equivariant
      (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1) _
      (swapAdj_star M) (swapAdj_star N) (kernelPushWitness p f g hfg))

theorem cls_kernel_eq_full : cls (kernelCycle p f g hfg) = cls (fullCycle f g) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨kernelHomotopy p f g hfg⟩)

theorem cls_fullCycle : cls (fullCycle f g) = ofHom f - ofHom g := by
  let := fullStarRing X
  let E := selfEquivariantModule X.alg.action
  let : E.StronglyContinuous := ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) x⟩
  let φ := (fullLeftHom X).comp f.toHom
  let ψ := (fullLeftHom X).comp g.toHom
  have hcg := self_countablyGenerated (𝕜 := 𝕜)
    (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1)
  have hn (h : EquivHom A X) (a : A.alg.carrier) :
      ‖((fullLeftHom X).comp h.toHom) a‖ ≤ ‖a‖ :=
    (fullLeft_norm (h.toHom a)).trans (h.norm_le a)
  have he (h : EquivHom A X) (t : G) (a : A.alg.carrier) :
      E.translate t (((fullLeftHom X).comp h.toHom) a) = ((fullLeftHom X).comp h.toHom) (A.alg.action t a) := by
    change (selfEquivariantModule X.alg.action).translate t (fullLeftHom X (h.toHom a)) = _
    rw [fullLeft_equivariant,← h.equivariant]
    rfl
  have hφ (a : A.alg.carrier) : (φ a).val ∈ E.hilbert.compactOperators := fullLeft_compact (f.toHom a)
  have hψ (a : A.alg.carrier) : (ψ a).val ∈ E.hilbert.compactOperators := fullLeft_compact (g.toHom a)
  let c : A.Cycle X := compactRepContinuous E hcg φ (hn f) (he f) hφ
  let d : A.Cycle X := compactRepContinuous E hcg ψ (hn g) (he g) hψ
  have h₁ : ofHom f = cls c := ofHom_eq_of_isHomomorphismCycle f c
    ⟨ContinuousLinearMap.id 𝕜 X.alg.carrier,Function.surjective_id,fun _ _=>rfl,
      fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  have h₂ : ofHom g = cls d := ofHom_eq_of_isHomomorphismCycle g d
    ⟨ContinuousLinearMap.id 𝕜 X.alg.carrier,Function.surjective_id,fun _ _=>rfl,
      fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  rw [h₁,h₂,sub_eq_add_neg,show -cls d = cls d.opposite from rfl,cls_add_cls]
  exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨compactQuasihomHomotopy E hcg φ ψ (hn f) (hn g)
    (he f) (he g) (fun a => E.hilbert.compactOperators.sub_mem (hφ a) (hψ a)) hφ hψ⟩)).symm

theorem cls_kernelSelf_push : cls (kernelSelfCycle p f g hfg) ≫ ofHom (incl p) = ofHom f - ofHom g := by
  rw [kernelSelf_push,cls_kernel_eq_full,cls_fullCycle]

section Retraction

variable (s : EquivHom Y X) (hs : ∀ b, p.toHom (s.toHom b) = b)

include hs in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem split_diff (a : X.alg.carrier) :
    (EquivHom.id X).toHom a - (p.comp s).toHom a ∈ sub p := by
  rw [mem_sub,map_sub]
  exact sub_eq_zero.mpr (hs _).symm

def splitRetract : X ⟶ Kernel.obj p := cls (kernelSelfCycle p (EquivHom.id X) (p.comp s) (split_diff p s hs))

theorem splitRetract_incl : splitRetract p s hs ≫ ofHom (incl p) = 𝟙 X - ofHom p ≫ ofHom s := by
  rw [splitRetract,cls_kernelSelf_push,ofHom_id,ofHom_comp]

theorem incl_splitRetract : ofHom (incl p) ≫ splitRetract p s hs = 𝟙 (Kernel.obj p) := by
  let c := kernelSelfCycle p (EquivHom.id X) (p.comp s) (split_diff p s hs)
  have hsa : star c.operator = c.operator := swapAdj_star (selfModule p)
  obtain ⟨d,hd,hD⟩ := exists_isKasparovProduct_homCycle X.admissible.2.1 (kernelIsCStar p)
    (kernelIsCStar p) (incl p).toHom (incl p).norm_le (incl p).equivariant c hsa
  have he : ofHom (incl p) = cls (homCycle X.admissible.2.1 (incl p).toHom (incl p).norm_le (incl p).equivariant) :=
    ofHom_eq_of_isHomomorphismCycle (incl p) _ (isHomomorphismCycle_homCycle X.admissible.2.1 _ _ _)
  change ofHom (incl p) ≫ cls c = _
  rw [he,comp_eq_of_isKasparovProduct _ _ _ hd]
  change cls d = _
  rw [show cls d = cls (c.homPullback (incl p).toHom (incl p).norm_le (incl p).equivariant) from hD]
  let I := Kernel.obj p
  have e : cls (c.homPullback (incl p).toHom (incl p).norm_le (incl p).equivariant) =
      cls (fullCycle (EquivHom.id I) (EquivHom.zero I I)) := by
    let U := ContinuousLinearEquiv.refl 𝕜 ((sumModule (selfModule p) (selfModule p)).V)
    refine CycleEquiv.mk_eq ⟨U,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl,?_,fun _=>rfl⟩
    intro a z
    apply SumSpace.ext
    · rfl
    · apply Subtype.ext
      change (s.toHom (p.toHom a.val)) * z.2.val = 0 * z.2.val
      rw [(mem_sub p _).mp a.property,map_zero]
  rw [e,cls_fullCycle,ofHom_id,ofHom_zero,sub_zero]

include hs in
theorem splitExact_kernel : ∃ r : X ⟶ Kernel.obj p,
    ofHom (incl p) ≫ r = 𝟙 _ ∧ ofHom s ≫ r = 0 ∧
      ofHom (incl p) ≫ ofHom p = 0 ∧ r ≫ ofHom (incl p) + ofHom p ≫ ofHom s = 𝟙 _ := by
  let r := splitRetract p s hs
  have hir := incl_splitRetract p s hs
  have hri := splitRetract_incl p s hs
  have hsp : ofHom s ≫ ofHom p = 𝟙 Y := by
    rw [← ofHom_comp,← ofHom_id]
    exact congrArg ofHom (EquivHom.ext hs)
  refine ⟨r,hir,?_,?_,?_⟩
  · have h : (ofHom s ≫ r) ≫ ofHom (incl p) = 0 := by
      rw [Category.assoc,hri,Preadditive.comp_sub,Category.comp_id,← Category.assoc,hsp,Category.id_comp,sub_self]
    have h' : (ofHom s ≫ r) ≫ ofHom (incl p) ≫ r = 0 := by
      rw [← Category.assoc,h,Limits.zero_comp]
    rwa [hir,Category.comp_id] at h'
  · rw [← ofHom_comp,← ofHom_zero (Kernel.obj p) Y]
    exact congrArg ofHom (EquivHom.ext fun a => (mem_sub p _).mp a.property)
  · rw [hri,sub_add_cancel]

end Retraction

end Bost.KK.Factorization.Kernel
