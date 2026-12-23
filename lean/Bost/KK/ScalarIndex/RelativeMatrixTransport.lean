module

public import Bost.Criterion.Universal.Morita
public import Bost.KK.Group.DirectSum
public import Bost.KK.RealCStar.IsometricHom
public import Bost.KK.Homomorphism
public import Bost.KK.HomomorphismHomotopy
public import Bost.KK.Descent.Factorization.PushProduct
public import Bost.KK.Descent.Factorization.SplitExact

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace

namespace Bost.KK.ScalarIndex

open Analytic Statement Criterion.Universal _root_.Bost.KK.Group

universe u v

set_option allowUnsafeReducibility true
attribute [local semireducible] compactObj

def transportConjugate {𝕜 : Type} [RCLike 𝕜] {V K J : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [NormedAddCommGroup J] [NormedSpace 𝕜 J]
    (E : K ≃L[𝕜] J) (T : V →L[𝕜] K →L[𝕜] K) : V →L[𝕜] J →L[𝕜] J :=
  ((compL 𝕜 J K J E.toContinuousLinearMap).comp ((compL 𝕜 J K K).flip E.symm.toContinuousLinearMap)).comp T

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Z : Obj.{u} 𝕜 G} (D : CornerData X) (f : EquivHom (compactObj (X := X) D.E) Z)
  (hf : Function.Bijective f.toHom)

local instance transportBaseCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance transportTargetCStar : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩

local notation "H" => D.E.hilbert
local notation "K" => GAlgebra.carrier (Obj.alg (compactObj (X := X) D.E))
local notation "J" => Z.alg.carrier
local notation "S" => sumModule H H
local notation "N" => selfHilbertModule (𝕜 := 𝕜) (B := Z.alg.carrier)
local notation "W" => sumModule N N

set_option backward.isDefEq.respectTransparency false

def transportMorita : (H).V →L[𝕜] K →L[𝕜] K := CornerData.moritaTensor D

theorem transportMorita_dense : Dense
    (Submodule.span 𝕜 (Set.range fun p : (H).V × K => transportMorita D p.1 p.2) : Set K) :=
  CornerData.moritaTensor_dense D

theorem transportMorita_inner (x y : (H).V) (L R : K) :
    star (transportMorita D x L)*transportMorita D y R = star L * (D.corner.toHom ((H).inner x y)*R) :=
  Subtype.ext ((show star (CornerData.vectorAdjointable D x * L.val) * (CornerData.vectorAdjointable D y * R.val) =
      star L.val * (star (CornerData.vectorAdjointable D x) * CornerData.vectorAdjointable D y * R.val) by
    rw [star_mul]
    simp only [mul_assoc]).trans (congrArg (fun z => star L.val * (z * R.val)) (CornerData.vector_mul D x y)))

theorem transportMorita_right (x : (H).V) (a b : K) :
    transportMorita D x (a*b)=transportMorita D x a*b :=
  Subtype.ext (mul_assoc (CornerData.vectorAdjointable D x) a.val b.val).symm

theorem transportMorita_left (T : (H).adjointable) (x : (H).V) (L : K) :
    T * (transportMorita D x L).val = (transportMorita D (T.val x) L).val := by
  have h : T * CornerData.vectorAdjointable D x = CornerData.vectorAdjointable D (T.val x) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    exact (((H).isAdjoint_star T).rightLinear x (D.annihilate z)).symm ▸ rfl
  exact (mul_assoc _ _ _).symm.trans (congrArg (fun Q => Q * L.val) h)

def transportEquiv : K ≃⋆ₐ[𝕜] J := StarAlgEquiv.ofBijective f.toHom hf

def transportIso : K ≃ₗᵢ[𝕜] J where
  toLinearEquiv :=
    { toFun := f.toHom
      invFun := (transportEquiv D f hf).symm
      left_inv := (transportEquiv D f hf).symm_apply_apply
      right_inv := (transportEquiv D f hf).apply_symm_apply
      map_add' := map_add f.toHom
      map_smul' := map_smul f.toHom }
  norm_map' x := RealCStar.norm_map_eq_of_injective (compactObj (X := X) D.E).admissible.2.1
    Z.admissible.2.1 f.toHom hf.1 x

def transportTensor : (H).V →L[𝕜] J →L[𝕜] J :=
  transportConjugate (transportIso D f hf).toContinuousLinearEquiv (transportMorita D)

theorem transportTensor_apply (x : (H).V) (a : J) :
    transportTensor D f hf x a =
      transportEquiv D f hf (transportMorita D x ((transportEquiv D f hf).symm a)) := rfl

def transportPair : (S).V →L[𝕜] J →L[𝕜] (W).V :=
  let t := transportTensor D f hf
  let d := (ContinuousLinearMap.id 𝕜 J).prod (ContinuousLinearMap.id 𝕜 J)
  ((compL 𝕜 J (J × J) (W).V (prodToSum N N)).comp
    ((compL 𝕜 J (J × J) (J × J)).flip d)).comp
      ((prodMapL 𝕜 J J J J).comp ((t.prodMap t).comp (sumToProd H H)))

theorem transportPair_dense :
    Dense (Submodule.span 𝕜 (Set.range fun p : (S).V × J => transportPair D f hf p.1 p.2) : Set (W).V) := by
  let e := transportEquiv D f hf
  let E := (transportIso D f hf).toContinuousLinearEquiv
  let L : J →L[𝕜] (W).V := (prodToSum N N).comp (inl 𝕜 J J)
  let R : J →L[𝕜] (W).V := (prodToSum N N).comp (inr 𝕜 J J)
  let W₀ := (Submodule.span 𝕜 (Set.range fun p : (S).V × J => transportPair D f hf p.1 p.2)).topologicalClosure
  have h (F : K →L[𝕜] (W).V) (hF : ∀ x a, F (transportMorita D x a) ∈ W₀) (a : K) : F a ∈ W₀ := by
    have hspan : Submodule.span 𝕜 (Set.range fun p : (H).V × K => transportMorita D p.1 p.2) ≤
        W₀.comap F.toLinearMap := Submodule.span_le.mpr (by rintro _ ⟨⟨x,b⟩,rfl⟩; exact hF x b)
    exact closure_minimal (fun z hz => hspan hz)
      ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) (transportMorita_dense D a)
  have hL (x : (H).V) (a : K) : (L.comp E.toContinuousLinearMap) (transportMorita D x a) ∈ W₀ := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨(sumMk H H x 0,e a),?_⟩
    apply SumSpace.ext
    · change transportTensor D f hf x (e a) = e (transportMorita D x a)
      exact (transportTensor_apply D f hf x (e a)).trans
        (congrArg (fun z => e (transportMorita D x z)) (e.symm_apply_apply a))
    · change transportTensor D f hf 0 (e a)=0
      rw [map_zero,zero_apply]
  have hR (x : (H).V) (a : K) : (R.comp E.toContinuousLinearMap) (transportMorita D x a) ∈ W₀ := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨(sumMk H H 0 x,e a),?_⟩
    apply SumSpace.ext
    · change transportTensor D f hf 0 (e a)=0
      rw [map_zero,zero_apply]
    · change transportTensor D f hf x (e a) = e (transportMorita D x a)
      exact (transportTensor_apply D f hf x (e a)).trans
        (congrArg (fun z => e (transportMorita D x z)) (e.symm_apply_apply a))
  intro z
  change z ∈ W₀
  rw [show z=(L.comp E.toContinuousLinearMap) (e.symm z.1)+(R.comp E.toContinuousLinearMap) (e.symm z.2) by
    apply SumSpace.ext
    · change z.1=e (e.symm z.1)+0
      rw [StarAlgEquiv.apply_symm_apply,add_zero]
    · change z.2=0+e (e.symm z.2)
      rw [StarAlgEquiv.apply_symm_apply,zero_add]]
  exact W₀.add_mem (h _ hL _) (h _ hR _)

theorem transportTensor_inner (x y : (H).V) (a b : J) :
    star (transportTensor D f hf x a)*transportTensor D f hf y b =
      star a * ((D.corner.comp f).toHom ((H).inner x y)*b) := by
  let e := transportEquiv D f hf
  have he : e (star (e.symm a) * (D.corner.toHom ((H).inner x y)*e.symm b)) =
      star a * ((D.corner.comp f).toHom ((H).inner x y)*b) := by
    have hc : e (D.corner.toHom ((H).inner x y)) = (D.corner.comp f).toHom ((H).inner x y) := rfl
    exact (map_mul e _ _).trans (congrArg₂ (· * ·)
      ((map_star e _).trans (congrArg star (e.apply_symm_apply a)))
      ((map_mul e _ _).trans (congrArg₂ (· * ·) hc (e.apply_symm_apply b))))
  rw [transportTensor_apply,transportTensor_apply,← map_star,← map_mul]
  exact (congrArg e (transportMorita_inner D x y (e.symm a) (e.symm b))).trans he

theorem transportTensor_right (x : (H).V) (a b : J) :
    transportTensor D f hf x (a*b)=transportTensor D f hf x a*b := by
  let e := transportEquiv D f hf
  have h : e.symm (a*b) = e.symm a * e.symm b := map_mul e.symm a b
  refine (transportTensor_apply D f hf x (a*b)).trans ((congrArg (fun z => e (transportMorita D x z)) h).trans
    ((congrArg e (transportMorita_right D x (e.symm a) (e.symm b))).trans ?_))
  rw [map_mul,StarAlgEquiv.apply_symm_apply,transportTensor_apply]

theorem transportPair_inner (x y : (S).V) (a b : J) :
    (W).inner (transportPair D f hf x a) (transportPair D f hf y b) =
      star a * ((D.corner.comp f).toHom ((S).inner x y)*b) := by
  change star (transportTensor D f hf x.1 a)*transportTensor D f hf y.1 b +
      star (transportTensor D f hf x.2 a)*transportTensor D f hf y.2 b =
    star a * ((D.corner.comp f).toHom ((H).inner x.1 y.1 + (H).inner x.2 y.2)*b)
  rw [map_add,add_mul,mul_add]
  exact congrArg₂ (· + ·) (transportTensor_inner D f hf x.1 y.1 a b)
    (transportTensor_inner D f hf x.2 y.2 a b)

theorem transportPair_right (x : (S).V) (a b : J) :
    transportPair D f hf x (a*b) = (W).right b (transportPair D f hf x a) :=
  SumSpace.ext (transportTensor_right D f hf x.1 a b) (transportTensor_right D f hf x.2 a b)

theorem transportPair_rep (P Q : (H).adjointable) (P' Q' : (N).adjointable)
    (hP : ∀ y b, P'.val (transportTensor D f hf y b) = transportTensor D f hf (P.val y) b)
    (hQ : ∀ y b, Q'.val (transportTensor D f hf y b) = transportTensor D f hf (Q.val y) b)
    (x : (S).V) (b : J) :
    sumMk N N (P'.val (transportTensor D f hf x.1 b)) (Q'.val (transportTensor D f hf x.2 b)) =
      transportPair D f hf (sumMk H H (P.val x.1) (Q.val x.2)) b :=
  SumSpace.ext (hP x.1 b) (hQ x.2 b)

theorem transportPair_grading (x : (S).V) (b : J) :
    sumMk N N (transportTensor D f hf x.1 b) (-transportTensor D f hf x.2 b) =
      transportPair D f hf (sumMk H H x.1 (-x.2)) b :=
  SumSpace.ext rfl ((congrArg (fun L : J →L[𝕜] J => L b) (map_neg (transportTensor D f hf) x.2)).symm)

theorem transportPair_act (σ : J → J) (hσ : ∀ w, σ w = w) (x : (S).V) (b : J) :
    sumMk N N (σ (transportTensor D f hf x.1 b)) (σ (transportTensor D f hf x.2 b)) =
      transportPair D f hf x (σ b) := by
  rw [hσ,hσ,hσ]
  exact SumSpace.ext rfl rfl

theorem transportPair_swap (x : (S).V) (b : J) :
    sumMk N N (transportTensor D f hf x.2 b) (transportTensor D f hf x.1 b) =
      transportPair D f hf (sumMk H H x.2 x.1) b :=
  SumSpace.ext rfl rfl

theorem transportTensor_smul_rep (P C : (N).adjointable) (T : (H).adjointable) (r : 𝕜) (hP : P = r • C)
    (y : (H).V) (b : J) (h : C.val (transportTensor D f hf y b) = transportTensor D f hf (T.val y) b) :
    P.val (transportTensor D f hf y b) = transportTensor D f hf ((r • T).val y) b := by
  rw [hP]
  change r • C.val (transportTensor D f hf y b) = transportTensor D f hf (r • T.val y) b
  rw [h,map_smul,smul_apply]

theorem cls_comp_ofHom_of_push [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] {A Y₀ Z₀ : Obj.{u} 𝕜 G} (c : A.Cycle Y₀) (d : A.Cycle Z₀) (j : EquivHom Y₀ Z₀)
    (hc : star c.operator = c.operator) (hd : star d.operator = d.operator)
    (h : KasparovCycle.PushWitness c.toKasparovCycle j.toHom d.toKasparovCycle) :
    cls c ≫ ofHom j = cls d := by
  let : Fact (IsCStar 𝕜 Z₀.alg.carrier) := ⟨Z₀.admissible.2.1⟩
  let : SeparableSpace Z₀.alg.carrier := Z₀.admissible.2.2
  have hprod := Factorization.pushWitnessProduct c.toKasparovCycle j.toHom j.norm_le j.equivariant
    (RealCStar.mem_closure_span_mul_star_rclike Z₀.admissible.2.1) d.toKasparovCycle hc hd h
  rw [ofHom_eq_cls_selfCycle]
  exact comp_eq_of_isKasparovProduct _ _ _ hprod

theorem cls_comp_of_push_kernelSelf [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] {A Y₀ Y₁ Y₂ : Obj.{u} 𝕜 G} (q : EquivHom Y₁ Y₂) (f g : EquivHom A Y₁)
    (hfg : ∀ a : A.alg.carrier, f.toHom a - g.toHom a ∈ Factorization.Kernel.sub q)
    (c : A.Cycle Y₀) (j : EquivHom Y₀ (Factorization.Kernel.obj q)) (k : EquivHom Y₀ Y₁)
    (hk : j.comp (Factorization.Kernel.incl q) = k) (hc : star c.operator = c.operator)
    (h : KasparovCycle.PushWitness c.toKasparovCycle j.toHom
      (Factorization.Kernel.kernelSelfCycle q f g hfg).toKasparovCycle) :
    cls c ≫ ofHom k = ofHom f - ofHom g := by
  let : Fact (IsCStar 𝕜 (Factorization.Kernel.sub q)) := ⟨Factorization.Kernel.kernelIsCStar q⟩
  have hcls := cls_comp_ofHom_of_push c (Factorization.Kernel.kernelSelfCycle q f g hfg) j hc
    (swapAdj_star (Factorization.Kernel.selfModule q)) h
  rw [← hk,ofHom_comp,← Category.assoc,hcls]
  exact Factorization.Kernel.cls_kernelSelf_push q f g hfg

end Bost.KK.ScalarIndex
