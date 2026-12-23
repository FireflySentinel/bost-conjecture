module

public import Bost.Analytic.C0OpenClosed
public import Bost.KK.Proper.Ideal
public import Bost.KK.Suspension
public import Bost.KK.Descent.Factorization.Product
public import Bost.MeyerNest.KKCone

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

section Functions

variable (Y : Type u) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y]
  {Y' : Type u} [TopologicalSpace Y'] [T2Space Y'] [LocallyCompactSpace Y']
  [SecondCountableTopology Y'] [MulAction G Y'] [ContinuousSMul G Y']

abbrev fn : Obj.{u} ℂ G := Proper.ideal ℂ (⊤ : SubMulAction G Y)

variable {Y}

def value (f : (fn (G := G) Y).alg.carrier) : C₀(Y,ℂ) := Subtype.val f

def ofValue (f : C₀(Y,ℂ)) : (fn (G := G) Y).alg.carrier := ⟨f,fun _ h => (h trivial).elim⟩

omit [T2Space G] [SecondCountableTopology G] in
theorem value_injective : Function.Injective (value (G := G) (Y := Y)) := fun _ _ h => Subtype.ext h

omit [T2Space G] [SecondCountableTopology G] in
theorem value_action (g : G) (f : (fn (G := G) Y).alg.carrier) (y : Y) :
    value ((fn (G := G) Y).alg.action g f) y = value f (g⁻¹ • y) := rfl

def fnHom (φ : C₀(Y,ℂ) → C₀(Y',ℂ)) (h0 : φ 0 = 0) (ha : ∀ a b, φ (a + b) = φ a + φ b)
    (hm : ∀ a b, φ (a * b) = φ a * φ b) (hs : ∀ (c : ℂ) a, φ (c • a) = c • φ a)
    (ht : ∀ a, φ (star a) = star (φ a))
    (he : ∀ (g : G) (a : (fn (G := G) Y).alg.carrier),
      φ (value ((fn (G := G) Y).alg.action g a)) =
        value ((fn (G := G) Y').alg.action g (ofValue (φ (value a))))) :
    EquivHom (fn (G := G) Y) (fn (G := G) Y') where
  toHom := {
    toFun := fun f => ofValue (φ (value f))
    map_zero' := value_injective h0
    map_add' := fun a b => value_injective (ha (value a) (value b))
    map_mul' := fun a b => value_injective (hm (value a) (value b))
    map_smul' := fun c a => value_injective (hs c (value a))
    map_star' := fun a => value_injective (ht (value a)) }
  equivariant g a := value_injective (he g a)

variable (e : C(Y',Y)) (he : ∀ (g : G) (y : Y'), e (g • y) = g • e y)

def closedRestrict (hc : IsClosedEmbedding e) : EquivHom (fn (G := G) Y) (fn (G := G) Y') :=
  fnHom (restrictClosedC0Hom hc) (map_zero _) (map_add _) (map_mul _) (map_smul _)
    (fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl) (fun g a =>
      ZeroAtInftyContinuousMap.ext fun y => by
        change value a (g⁻¹ • e y) = value a (e (g⁻¹ • y))
        rw [he])

omit [T2Space G] [SecondCountableTopology G] in
theorem closedRestrict_value (hc : IsClosedEmbedding e) (f : (fn (G := G) Y).alg.carrier)
    (y : Y') : value ((closedRestrict e he hc).toHom f) y = value f (e y) := rfl

def extendFunction (ho : IsOpenEmbedding e) (f : C₀(Y',ℂ)) : C₀(Y,ℂ) :=
  extendZeroC0 ho.isOpen_range
    (restrictClosedC0Hom (ho.isEmbedding.toHomeomorph.symm.isClosedEmbedding) f)

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y']
  [SecondCountableTopology Y'] [T2Space Y'] in
theorem extendFunction_apply (ho : IsOpenEmbedding e) (f : C₀(Y',ℂ)) (y : Y') :
    extendFunction e ho f (e y) = f y := by
  refine (extendZeroC0_apply_of_mem _ _ _ (mem_range_self y)).trans ?_
  change f (ho.isEmbedding.toHomeomorph.symm ⟨e y,mem_range_self y⟩) = f y
  exact congrArg f (ho.isEmbedding.toHomeomorph.symm_apply_apply y)

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y']
  [SecondCountableTopology Y'] [T2Space Y'] in
theorem extendFunction_notMem (ho : IsOpenEmbedding e) (f : C₀(Y',ℂ)) (y : Y)
    (hy : y ∉ range e) : extendFunction e ho f y = 0 :=
  extendZeroC0_apply_of_notMem _ _ _ hy

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y']
  [SecondCountableTopology Y'] [T2Space Y] [T2Space Y'] in
theorem extendFunction_ext {a b : C₀(Y,ℂ)}
    (h : ∀ y, a (e y) = b (e y)) (k : ∀ y ∉ range e, a y = b y) : a = b := by
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  by_cases hy : y ∈ range e
  · obtain ⟨z,rfl⟩ := hy
    exact h z
  · exact k y hy

def openExtend (ho : IsOpenEmbedding e) : EquivHom (fn (G := G) Y') (fn (G := G) Y) := by
  have hn (f) (y : Y) (hy : y ∉ range e) := extendFunction_notMem e ho f y hy
  have hv (f) (y : Y') := extendFunction_apply e ho f y
  have hr (g : G) (y : Y) (hy : y ∉ range e) : g⁻¹ • y ∉ range e := by
    rintro ⟨z,hz⟩
    exact hy ⟨g • z,by rw [he,hz,smul_inv_smul]⟩
  refine fnHom (extendFunction e ho) ?_ ?_ ?_ ?_ ?_ ?_
  · refine extendFunction_ext e (fun y => (hv _ y).trans rfl) fun y hy => ?_
    rw [hn _ y hy]
    rfl
  · intro a b
    refine extendFunction_ext e (fun y => ?_) fun y hy => ?_
    · change _ = extendFunction e ho a (e y) + extendFunction e ho b (e y)
      rw [hv,hv,hv]
      rfl
    · change _ = extendFunction e ho a y + extendFunction e ho b y
      rw [hn _ y hy,hn _ y hy,hn _ y hy,add_zero]
  · intro a b
    refine extendFunction_ext e (fun y => ?_) fun y hy => ?_
    · change _ = extendFunction e ho a (e y) * extendFunction e ho b (e y)
      rw [hv,hv,hv]
      rfl
    · change _ = extendFunction e ho a y * extendFunction e ho b y
      rw [hn _ y hy,hn _ y hy,hn _ y hy,mul_zero]
  · intro c a
    refine extendFunction_ext e (fun y => ?_) fun y hy => ?_
    · change _ = c • extendFunction e ho a (e y)
      rw [hv,hv]
      rfl
    · change _ = c • extendFunction e ho a y
      rw [hn _ y hy,hn _ y hy,smul_zero]
  · intro a
    refine extendFunction_ext e (fun y => ?_) fun y hy => ?_
    · change _ = star (extendFunction e ho a (e y))
      rw [hv,hv]
      rfl
    · change _ = star (extendFunction e ho a y)
      rw [hn _ y hy,hn _ y hy,star_zero]
  · intro g a
    refine extendFunction_ext e (fun y => ?_) fun y hy => ?_
    · change _ = extendFunction e ho (value a) (g⁻¹ • e y)
      rw [hv,← he,hv]
      rfl
    · change _ = extendFunction e ho (value a) (g⁻¹ • y)
      rw [hn _ y hy,hn _ _ (hr g y hy)]

omit [T2Space G] [SecondCountableTopology G] in
theorem openExtend_value (ho : IsOpenEmbedding e) (f : (fn (G := G) Y').alg.carrier) (y : Y') :
    value ((openExtend e he ho).toHom f) (e y) = value f y :=
  extendFunction_apply e ho (value f) y

omit [T2Space G] [SecondCountableTopology G] in
theorem openExtend_value_notMem (ho : IsOpenEmbedding e) (f : (fn (G := G) Y').alg.carrier)
    (y : Y) (hy : y ∉ range e) : value ((openExtend e he ho).toHom f) y = 0 :=
  extendFunction_notMem e ho (value f) y hy

end Functions

section Cone

variable {I A Q : Obj.{u} ℂ G}

def coneInclusion (i : EquivHom I A) (q : EquivHom A Q) (h : ∀ a, q.toHom (i.toHom a) = 0) :
    EquivHom I (KKCone.obj q) where
  toHom := {
    toFun := fun a => ⟨(i.toHom a,0),rfl,(h a).symm⟩
    map_zero' := Subtype.ext (Prod.ext (map_zero i.toHom) rfl)
    map_add' := fun a b => Subtype.ext (Prod.ext (map_add i.toHom a b) (add_zero 0).symm)
    map_mul' := fun a b => Subtype.ext (Prod.ext (map_mul i.toHom a b) (mul_zero 0).symm)
    map_smul' := fun c a => Subtype.ext (Prod.ext (map_smul i.toHom c a) (smul_zero c).symm)
    map_star' := fun a => Subtype.ext (Prod.ext (map_star i.toHom a) (star_zero _).symm) }
  equivariant g a := Subtype.ext (Prod.ext (i.equivariant g a)
    (ContinuousMap.ext fun _ => (map_zero (Q.alg.action g)).symm))

end Cone

variable (G) in
def PairExcision : Prop :=
  ∀ (Y Y₀ Y₁ : Type u) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
    [TopologicalSpace Y₀] [T2Space Y₀] [LocallyCompactSpace Y₀] [SecondCountableTopology Y₀]
    [MulAction G Y₀] [ContinuousSMul G Y₀] [TopologicalSpace Y₁] [T2Space Y₁]
    [LocallyCompactSpace Y₁] [SecondCountableTopology Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
    (j : C(Y₀,Y)) (hj : ∀ (g : G) (y : Y₀), j (g • y) = g • j y) (ho : IsOpenEmbedding j)
    (i : C(Y₁,Y)) (hi : ∀ (g : G) (y : Y₁), i (g • y) = g • i y) (hc : IsClosedEmbedding i),
    range i = (range j)ᶜ →
    ∀ h : ∀ a, (closedRestrict i hi hc).toHom ((openExtend j hj ho).toHom a) = 0,
      IsIso (ofHom (coneInclusion (openExtend j hj ho) (closedRestrict i hi hc) h))

section Stable

local notation "Σ₀" => KK.suspension (𝕜 := ℂ) (G := G)

abbrev Stabilized := Stable.Stab (KK.suspension : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G)

instance stabilizedPretriangulated : Pretriangulated (Stabilized.{u,v} (G := G)) :=
  (KKCone.coneClass (𝕜 := ℂ) (G := G)).pretriangulated

abbrev stab : Obj.{u} ℂ G ⥤ Stabilized.{u,v} (G := G) := Stable.incl Σ₀ 0

def suspensionShift (Q : Obj.{u} ℂ G) :
    (stab.obj Q : Stabilized (G := G)) ≅ (stab.obj (Σ₀.obj Q))⟦(1 : ℤ)⟧ :=
  Stable.suspIso Σ₀ Q 0 (0-1) (by simp)

theorem suspensionShift_natural {Q Q' : Obj.{u} ℂ G} (b : Q ⟶ Q') :
    stab.map b ≫ (suspensionShift Q').hom =
      (suspensionShift Q).hom ≫ (stab.map (Σ₀.map b))⟦(1 : ℤ)⟧' := by
  have h : (stab.map (Σ₀.map b) : stab.obj (Σ₀.obj Q) ⟶ stab.obj (Σ₀.obj Q'))⟦(1 : ℤ)⟧' =
      (Stable.incl Σ₀ (0-1)).map (Σ₀.map b) :=
    Stable.shift_homOf₀ Σ₀ (Σ₀.map b) (by simp) 1
  rw [h]
  change Stable.homOf (A := Q) (B := Q') (n := 0) (m := 0) Σ₀ (0,0) b (by simp) ≫
      Stable.homOf (A := Q') (B := Σ₀.obj Q') (n := 0) (m := 0-1) Σ₀ (1,0) (𝟙 (Σ₀.obj Q'))
        (by simp) =
    Stable.homOf (A := Q) (B := Σ₀.obj Q) (n := 0) (m := 0-1) Σ₀ (1,0) (𝟙 (Σ₀.obj Q))
        (by simp) ≫
      Stable.homOf (A := Σ₀.obj Q) (B := Σ₀.obj Q') (n := 0-1) (m := 0-1) Σ₀ (0,0) (Σ₀.map b)
        (by simp)
  rw [Stable.homOf₀_comp_homOf₁,Stable.homOf₁_comp_homOf₀]
  refine Stable.homOf_congr Σ₀ rfl (heq_of_eq ?_) _ _
  exact (Category.comp_id _).trans (Category.id_comp _).symm

def coneBoundary {A Q : Obj.{u} ℂ G} (q : EquivHom A Q) :
    (stab.obj Q : Stabilized (G := G)) ⟶ (stab.obj (KKCone.obj q))⟦(1 : ℤ)⟧ :=
  (suspensionShift Q).hom ≫ (-(stab.map (ofHom (KKCone.incl q))))⟦(1 : ℤ)⟧'

theorem cone_distinguished {A Q : Obj.{u} ℂ G} (q : EquivHom A Q) :
    Triangle.mk (stab.map (ofHom (KKCone.proj q))) (stab.map (ofHom q)) (coneBoundary q) ∈
      distTriang (Stabilized.{u,v} (G := G)) := by
  have h : Stable.basicTri Σ₀ (KKCone.tri q) 0 ∈ distTriang (Stabilized.{u,v} (G := G)) :=
    (KKCone.coneClass (𝕜 := ℂ) (G := G)).mem_distTriang (KKCone.tri q)
      ⟨_,⟨A,Q,q,rfl⟩,⟨Stable.CTri.Iso.refl (KKCone.tri q)⟩⟩ 0
  refine isomorphic_distinguished _ (rot_of_distTriang _ h) _ ?_
  have c₁ : stab.map (ofHom (KKCone.proj q)) ≫ 𝟙 (stab.obj A : Stabilized (G := G)) =
      𝟙 (stab.obj (KKCone.obj q)) ≫ stab.map (ofHom (KKCone.proj q)) :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have c₂ : stab.map (ofHom q) ≫ (suspensionShift Q).hom =
      𝟙 (stab.obj A : Stabilized (G := G)) ≫ Stable.homOf (A := A) (B := Σ₀.obj Q) (n := 0)
        (m := 0-1) Σ₀ (1,0) (Σ₀.map (ofHom q)) (by simp) := by
    refine Eq.trans ?_ (Category.id_comp _).symm
    change Stable.homOf (A := A) (B := Q) (n := 0) (m := 0) Σ₀ (0,0) (ofHom q) (by simp) ≫
      Stable.homOf (A := Q) (B := Σ₀.obj Q) (n := 0) (m := 0-1) Σ₀ (1,0) (𝟙 (Σ₀.obj Q))
        (by simp) = _
    refine (Stable.homOf₀_comp_homOf₁ Σ₀ (n := 0) (m := 0) (l := 0-1) (ofHom q)
      (𝟙 (Σ₀.obj Q)) (by simp) (by simp)).trans ?_
    refine Stable.homOf_congr Σ₀ rfl (heq_of_eq ?_) _ _
    exact Category.comp_id _
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (suspensionShift Q) c₁ c₂ ?_
  change coneBoundary q ≫ (𝟙 (stab.obj (KKCone.obj q) : Stabilized (G := G)))⟦(1 : ℤ)⟧' =
    (suspensionShift Q).hom ≫ (-((stab.map (ofHom (KKCone.incl q)) :
      stab.obj (Σ₀.obj Q) ⟶ (stab.obj (KKCone.obj q) : Stabilized (G := G)))⟦(1 : ℤ)⟧'))
  refine (congrArg (coneBoundary q ≫ ·) ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_id _)).trans ?_
  refine (Category.comp_id _).trans ?_
  exact congrArg ((suspensionShift Q).hom ≫ ·)
    ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_neg)

def coneMap {A Q A' Q' : Obj.{u} ℂ G} (q : EquivHom A Q) (q' : EquivHom A' Q')
    (a : EquivHom A' A) (b : EquivHom Q' Q) (h : ∀ x, b.toHom (q'.toHom x) = q.toHom (a.toHom x)) :
    EquivHom (KKCone.obj q') (KKCone.obj q) := by
  let bc : C(Q'.alg.carrier,Q.alg.carrier) :=
    ⟨b.toHom,(LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
      exact b.norm_le _ : LipschitzWith 1 b.toHom).continuous⟩
  exact {
    toHom := {
      toFun := fun p => ⟨(a.toHom p.val.1,bc.comp p.val.2),
        (congrArg b.toHom p.property.1).trans (map_zero b.toHom),
        (congrArg b.toHom p.property.2).trans (h _)⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero a.toHom)
        (ContinuousMap.ext fun _ => map_zero b.toHom))
      map_add' := fun x y => Subtype.ext (Prod.ext (map_add a.toHom _ _)
        (ContinuousMap.ext fun _ => map_add b.toHom _ _))
      map_mul' := fun x y => Subtype.ext (Prod.ext (map_mul a.toHom _ _)
        (ContinuousMap.ext fun _ => map_mul b.toHom _ _))
      map_smul' := fun c x => Subtype.ext (Prod.ext (map_smul a.toHom c _)
        (ContinuousMap.ext fun _ => map_smul b.toHom c _))
      map_star' := fun x => Subtype.ext (Prod.ext (map_star a.toHom _)
        (ContinuousMap.ext fun _ => map_star b.toHom _)) }
    equivariant := fun g x => Subtype.ext (Prod.ext (a.equivariant g _)
      (ContinuousMap.ext fun _ => b.equivariant g _)) }

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem coneMap_proj {A Q A' Q' : Obj.{u} ℂ G} (q : EquivHom A Q) (q' : EquivHom A' Q')
    (a : EquivHom A' A) (b : EquivHom Q' Q) (h : ∀ x, b.toHom (q'.toHom x) = q.toHom (a.toHom x)) :
    (coneMap q q' a b h).comp (KKCone.proj q) = (KKCone.proj q').comp a :=
  EquivHom.ext fun _ => rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem coneMap_incl {A Q A' Q' : Obj.{u} ℂ G} (q : EquivHom A Q) (q' : EquivHom A' Q')
    (a : EquivHom A' A) (b : EquivHom Q' Q) (h : ∀ x, b.toHom (q'.toHom x) = q.toHom (a.toHom x)) :
    (KKCone.incl q').comp (coneMap q q' a b h) = b.susp.comp (KKCone.incl q) := by
  refine EquivHom.ext fun x => Subtype.ext (Prod.ext (map_zero a.toHom)
    (ContinuousMap.ext fun t => ?_))
  change Susp 1 Q'.alg.carrier at x
  change b.toHom (if h : Cone.diag t ∈ openCube 1 then x ⟨Cone.diag t,h⟩ else 0) =
    if h : Cone.diag t ∈ openCube 1 then b.toHom (x ⟨Cone.diag t,h⟩) else 0
  split
  · rfl
  · exact map_zero b.toHom

theorem coneBoundary_natural {A Q A' Q' : Obj.{u} ℂ G} (q : EquivHom A Q) (q' : EquivHom A' Q')
    (a : EquivHom A' A) (b : EquivHom Q' Q) (h : ∀ x, b.toHom (q'.toHom x) = q.toHom (a.toHom x)) :
    stab.map (ofHom b) ≫ coneBoundary q =
      coneBoundary q' ≫ (stab.map (ofHom (coneMap q q' a b h)))⟦(1 : ℤ)⟧' := by
  have k : Σ₀.map (ofHom b) ≫ ofHom (KKCone.incl q) =
      ofHom (KKCone.incl q') ≫ ofHom (coneMap q q' a b h) := by
    rw [KK.suspension_map_ofHom,← ofHom_comp (KKCone.incl q'),coneMap_incl]
    exact (ofHom_comp _ _).symm
  have m : stab.map (Σ₀.map (ofHom b)) ≫ (-(stab.map (ofHom (KKCone.incl q)))) =
      (-(stab.map (ofHom (KKCone.incl q')))) ≫
        (stab.map (ofHom (coneMap q q' a b h)) : _ ⟶ (stab.obj (KKCone.obj q) :
          Stabilized (G := G))) := by
    exact (Preadditive.comp_neg _ _).trans ((congrArg Neg.neg
      ((stab.map_comp _ _).symm.trans ((congrArg stab.map k).trans (stab.map_comp _ _)))).trans
        (Preadditive.neg_comp _ _).symm)
  unfold coneBoundary
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (suspensionShift_natural (ofHom b))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg ((suspensionShift Q').hom ≫ ·) ?_
  exact ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _).symm.trans
    ((congrArg (shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map m).trans
      ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _))

end Stable

end Bost.Simplicial
