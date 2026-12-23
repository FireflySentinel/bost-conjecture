module

public import Bost.Criterion.GammaLift.CentralKernel

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK KK.Factorization Analytic Statement Criterion.Gamma Criterion.Universal

universe u v w w'

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y]
  (F : Obj.{u} ℂ G ⥤ AddCommGrpCat.{w'}) [F.Additive] {C : Obj.{u} ℂ G}
  (α : ∀ A : Obj.{u} ℂ G, CentralAction A Y → (F.obj A →+ (C ⟶ A)))
  (hα : ∀ (A B : Obj.{u} ℂ G) (θ : CentralAction A Y) (θ' : CentralAction B Y)
    (f : EquivHom A B),
    (∀ (h : C₀(Y, ℂ)) (a : A.alg.carrier),
      f.toHom ((θ.hom h).fst a) = (θ'.hom h).fst (f.toHom a)) →
    ∀ z : F.obj A, α B θ' (F.map (ofHom f) z) = α A θ z ≫ ofHom f)

def Natural {A B : Obj.{u} ℂ G} (θ : CentralAction A Y) (θ' : CentralAction B Y)
    (a : A ⟶ B) : Prop :=
  ∀ z : F.obj A, α B θ' (F.map a z) = α A θ z ≫ a

section Closure

variable {F α} {A B D : Obj.{u} ℂ G} {θ : CentralAction A Y} {θ' : CentralAction B Y}
  {θ'' : CentralAction D Y}

omit [F.Additive] in
theorem natural_id : Natural F α θ θ (𝟙 A) := fun z => by
  rw [F.map_id, Category.comp_id]
  rfl

omit [F.Additive] in
theorem natural_comp {a : A ⟶ B} {b : B ⟶ D} (ha : Natural F α θ θ' a)
    (hb : Natural F α θ' θ'' b) : Natural F α θ θ'' (a ≫ b) := fun z => by
  rw [F.map_comp, ConcreteCategory.comp_apply, hb, ha, Category.assoc]

omit [F.Additive] in
theorem natural_inv {a : A ⟶ B} [IsIso a] (ha : Natural F α θ θ' a) :
    Natural F α θ' θ (inv a) := fun z => by
  have h : F.map a (F.map (inv a) z) = z := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, IsIso.inv_hom_id, F.map_id]
    rfl
  have h' := ha (F.map (inv a) z)
  rw [h] at h'
  rw [h', Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem natural_sub {a b : A ⟶ B} (ha : Natural F α θ θ' a) (hb : Natural F α θ θ' b) :
    Natural F α θ θ' (a - b) := fun z => by
  have h : F.map (a - b) z = F.map a z - F.map b z := by
    rw [F.map_sub]
    rfl
  rw [h, map_sub, ha, hb, Preadditive.comp_sub]

end Closure

include hα

omit [F.Additive] in
theorem natural_hom {A B : Obj.{u} ℂ G} (θ : CentralAction A Y) (θ' : CentralAction B Y)
    (f : EquivHom A B)
    (h : ∀ (h : C₀(Y, ℂ)) (a : A.alg.carrier),
      f.toHom ((θ.hom h).fst a) = (θ'.hom h).fst (f.toHom a)) :
    Natural F α θ θ' (ofHom f) := hα A B θ θ' f h

variable {X D : Obj.{u} ℂ G} (θX : CentralAction X Y) (θ : CentralAction D Y)

local instance centralRoofCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩

theorem natural_of_even_standard (c : X.Cycle D) (hc : Uniqueness.IsSA c) (s : EvenStandard c)
    (hC : ∀ (f : C₀(Y, ℂ)) (a : X.alg.carrier) (x : c.E.hilbert.V),
      c.representation ((θX.hom f).fst a) x =
        (moduleCentral θ c.E.hilbert f).val (c.representation a x)) :
    Natural F α θX θ (cls c) := by
  let : c.E.StronglyContinuous := c.continuous_module
  let : SeparableSpace c.E.hilbert.V := moduleSeparable c
  let θZ := cycleCentral θX θ c hc hC
  let θP := cornerCentral θX θ c hc hC
  let θK := kernelCentral θX θ c hc hC
  let θM := compactCentral θ c.E
  let p := cycleCornerQuotient c hc
  let σ := cycleCornerSplit c hc
  let j := CornerMultiplier.cornerInclusion (cycleCorner c hc)
  let i := Kernel.incl p
  let k := cycleKernelCompact c hc s
  let m := s.cornerData.corner
  let ell := cls (comparisonCycle c hc)
  have : IsIso (ofHom j) := (cycleCorner c hc).cornerInclusion_isIso (cycleCorner_full c hc s)
  have : IsIso (ofHom m) := s.cornerData.corner_isIso
  have hm : cls s.cornerData.moritaCycle = inv (ofHom m) :=
    (cancel_epi (ofHom m)).mp
      (s.cornerData.morita_left_inverse.trans (IsIso.hom_inv_id _).symm)
  have h₀ : ofHom σ ≫ ofHom j ≫ ell = 0 := by
    calc
      _ = ofHom (σ.comp j) ≫ ell :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ ell) (ofHom_comp σ j).symm)
      _ = ofHom (cycleDiag c hc 0) ≫ ell :=
        congrArg (fun z => ofHom z ≫ ell) (cycleDiag_zero c hc).symm
      _ = _ := comparisonZero_class c hc
  have h₁ : ofHom i ≫ ofHom j ≫ ell = ofHom k ≫ inv (ofHom m) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ ell) (ofHom_comp i j).symm).trans
      ((comparisonKernel_class c hc s).trans (congrArg (fun z => ofHom k ≫ z) hm)))
  have hs : ∀ x, p.toHom (σ.toHom x) = x := cycleCornerQuotient_split c hc
  let r := Kernel.splitRetract p σ hs
  have hir : ofHom i ≫ r = 𝟙 _ := Kernel.incl_splitRetract p σ hs
  have hri : r ≫ ofHom i = 𝟙 _ - ofHom p ≫ ofHom σ := Kernel.splitRetract_incl p σ hs
  have hsum : r ≫ ofHom i + ofHom p ≫ ofHom σ = 𝟙 _ := by rw [hri, sub_add_cancel]
  have hjell : ofHom j ≫ ell = r ≫ ofHom k ≫ inv (ofHom m) := by
    calc
      _ = (r ≫ ofHom i + ofHom p ≫ ofHom σ) ≫ ofHom j ≫ ell := by rw [hsum, Category.id_comp]
      _ = _ := by rw [Preadditive.add_comp, Category.assoc, Category.assoc, h₀, comp_zero,
        add_zero, h₁]
  have np : Natural F α θP θX (ofHom p) :=
    natural_hom F α hα θP θX p (quotient_central θX θ c hc hC)
  have nσ : Natural F α θX θP (ofHom σ) :=
    natural_hom F α hα θX θP σ (split_central θX θ c hc hC)
  have nj : Natural F α θP θZ (ofHom j) :=
    natural_hom F α hα θP θZ j (cornerCentral_val θX θ c hc hC)
  have ni : Natural F α θK θP (ofHom i) :=
    natural_hom F α hα θK θP i (kernelCentral_val θX θ c hc hC)
  have nk : Natural F α θK θM (ofHom k) :=
    natural_hom F α hα θK θM k (compact_central θX θ c hc hC s)
  have nm : Natural F α θ θM (ofHom m) :=
    natural_hom F α hα θ θM m (corner_central θ c s)
  have nri : Natural F α θP θP (r ≫ ofHom i) := by
    rw [hri]
    exact natural_sub natural_id (natural_comp np nσ)
  have nr : Natural F α θP θK r := fun z => by
    have h := nri z
    rw [F.map_comp, ConcreteCategory.comp_apply, ni] at h
    have e1 : (α _ θK (F.map r z) ≫ ofHom i) ≫ r = α _ θK (F.map r z) := by
      rw [Category.assoc]
      exact (congrArg (α _ θK (F.map r z) ≫ ·) hir).trans (Category.comp_id _)
    have e2 : (α _ θP z ≫ r ≫ ofHom i) ≫ r = α _ θP z ≫ r := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (α _ θP z ≫ ·)
        ((congrArg (r ≫ ·) hir).trans (Category.comp_id _))
    exact e1.symm.trans ((congrArg (fun t => t ≫ r) h).trans e2)
  have nell : Natural F α θZ θ ell := by
    have h : ell = inv (ofHom j) ≫ r ≫ ofHom k ≫ inv (ofHom m) := by
      rw [← hjell, IsIso.inv_hom_id_assoc]
    rw [h]
    exact natural_comp (natural_inv nj)
      (natural_comp nr (natural_comp nk (natural_inv nm)))
  have hcls : (ofHom (cycleDiag c hc 0) - ofHom (cycleDiag c hc 1)) ≫ ell = cls c := by
    rw [Preadditive.sub_comp, comparisonZero_class c hc, comparisonOne_class c hc, zero_sub,
      neg_neg]
  rw [← hcls]
  refine natural_comp (natural_sub (natural_hom F α hα θX θZ (cycleDiag c hc 0)
    (diag_central θX θ c hc hC 0)) (natural_hom F α hα θX θZ (cycleDiag c hc 1)
    (diag_central θX θ c hc hC 1))) nell

omit hα [F.Additive] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] in
theorem moduleCentral_sum (N M : EquivariantHilbertModule.{u} D.alg.action) (f : C₀(Y, ℂ))
    (z : (Bost.KK.Group.sumEquivariant N M).hilbert.V) :
    ((moduleCentral θ (Bost.KK.Group.sumEquivariant N M).hilbert f).val z).1 =
        (moduleCentral θ N.hilbert f).val z.1 ∧
      ((moduleCentral θ (Bost.KK.Group.sumEquivariant N M).hilbert f).val z).2 =
        (moduleCentral θ M.hilbert f).val z.2 := by
  let e := Bost.KK.Group.sumCoordL N.hilbert M.hilbert
  let L : Bost.KK.Group.SumSpace N.hilbert M.hilbert →L[ℂ] Bost.KK.Group.SumSpace N.hilbert M.hilbert :=
    (moduleCentral θ (Bost.KK.Group.sumEquivariant N M).hilbert f).val
  have h1 (x : Bost.KK.Group.SumSpace N.hilbert M.hilbert) : e (L x) =
      ((moduleCentral θ N.hilbert f).val (e x).1, (moduleCentral θ M.hilbert f).val (e x).2) := by
    refine (dense_right_range (Bost.KK.Group.sumEquivariant N M).hilbert).induction_on
      (p := fun x : Bost.KK.Group.SumSpace N.hilbert M.hilbert => e (L x) =
        ((moduleCentral θ N.hilbert f).val (e x).1, (moduleCentral θ M.hilbert f).val (e x).2)) x
      (isClosed_eq (e.continuous.comp L.continuous)
        (((moduleCentral θ N.hilbert f).val.continuous.comp
          (continuous_fst.comp e.continuous)).prodMk
          ((moduleCentral θ M.hilbert f).val.continuous.comp
            (continuous_snd.comp e.continuous))))
      fun q => ?_
    have h : L ((Bost.KK.Group.sumEquivariant N M).hilbert.right q.1 q.2) =
        (Bost.KK.Group.sumEquivariant N M).hilbert.right ((θ.hom f).fst q.1) q.2 :=
      moduleCentral_right θ _ f _ _
    refine (congrArg e h).trans ?_
    exact Prod.ext (moduleCentral_right θ N.hilbert f q.1 q.2.1).symm
      (moduleCentral_right θ M.hilbert f q.1 q.2.2).symm
  exact ⟨congrArg Prod.fst (h1 z), congrArg Prod.snd (h1 z)⟩

theorem natural_cls (c : X.Cycle D)
    (hC : ∀ (f : C₀(Y, ℂ)) (a : X.alg.carrier) (x : c.E.hilbert.V),
      c.representation ((θX.hom f).fst a) x =
        (moduleCentral θ c.E.hilbert f).val (c.representation a x)) :
    Natural F α θX θ (cls c) := by
  let d := Uniqueness.saCycle c
  have hd : Uniqueness.IsSA d := Uniqueness.saCycle_isSA c
  have he : cls c = cls (addEvenStandard d) := by
    rw [addEvenStandard_class]
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨Uniqueness.saOperatorHomotopy c⟩)
  rw [he]
  refine natural_of_even_standard F α hα θX θ (addEvenStandard d) (addEvenStandard_SA d hd)
    (addedEvenStandard d) fun f a x => ?_
  have h := moduleCentral_sum θ d.E (selfCycle (EquivHom.zero X D)).E f
    ((addEvenStandard d).representation a x)
  refine Bost.KK.Group.SumSpace.ext ?_ ?_
  · exact (hC f a x.1).trans h.1.symm
  · have h0 (b : X.alg.carrier) (y : D.alg.carrier) :
        (selfCycle (EquivHom.zero X D)).representation b y = 0 := zero_mul y
    refine (h0 _ _).trans (Eq.trans ?_ h.2.symm)
    exact ((congrArg (moduleCentral θ (selfCycle (EquivHom.zero X D)).E.hilbert f).val
      (h0 a x.2)).trans (map_zero _)).symm

end Bost.Criterion.GammaLift
