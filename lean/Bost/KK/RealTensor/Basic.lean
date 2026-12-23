module

public import Bost.KK.RealCStar
public import Bost.KK.Induction
public import Bost.MeyerNest.Cone
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public noncomputable section

open TopologicalSpace
open scoped TensorProduct ENNReal

namespace Bost.KK.RealTensor

universe u

variable (D A : Type u)
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℝ D] [StarModule ℝ D]
  [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [CompleteSpace D]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

structure Pair where
  C : Type u
  [cstar : NonUnitalCStarAlgebra C]
  left : D →⋆ₙₐ[ℝ] C
  right : A →⋆ₙₐ[ℝ] C
  commute (d : D) (a : A) : left d * right a = right a * left d

attribute [instance] Pair.cstar

variable {D A}

theorem norm_hom_le {B C : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace ℝ B] [StarModule ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [CompleteSpace B] [NonUnitalCStarAlgebra C] (f : B →⋆ₙₐ[ℝ] C) (b : B) : ‖f b‖ ≤ ‖b‖ :=
  RealCStar.norm_map_le (𝕜 := ℝ)
    (RealCStar.isCStar_real (𝕜 := ℂ) (B := C) (Statement.isCStar_of_nonUnitalCStarAlgebra C)) f b

namespace Pair

def eval (p : Pair D A) : D ⊗[ℝ] A →ₗ[ℝ] p.C :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun d a => p.left d * p.right a)
    (fun d e a => by rw [map_add, add_mul]) (fun r d a => by rw [map_smul, smul_mul_assoc])
    (fun d a b => by rw [map_add, mul_add]) (fun r d a => by rw [map_smul, mul_smul_comm]))

omit [CStarRing D] [StarModule ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [CompleteSpace D]
  [CStarRing A] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
@[simp] theorem eval_tmul (p : Pair D A) (d : D) (a : A) :
    p.eval (d ⊗ₜ a) = p.left d * p.right a := rfl

theorem norm_elementary_le (p : Pair D A) (d : D) (a : A) : ‖p.left d * p.right a‖ ≤ ‖d‖ * ‖a‖ :=
  (norm_mul_le _ _).trans (mul_le_mul (norm_hom_le p.left d) (norm_hom_le p.right a)
    (norm_nonneg _) (norm_nonneg _))

end Pair

variable (D A)

def Index : Type u := {n : D ⊗[ℝ] A → ℝ // ∃ p : Pair D A, ∀ t, n t = ‖p.eval t‖}

variable {D A}

def choice (i : Index D A) : Pair D A := i.2.choose

variable (D A)

abbrev Ambient : Type u := lp (fun i : Index D A => (choice i).C) ∞

variable {D A}

def elementary (d : D) (a : A) : Ambient D A :=
  ⟨fun i => (choice i).left d * (choice i).right a,
    memℓp_infty ⟨‖d‖ * ‖a‖, by
      rintro _ ⟨i, rfl⟩
      exact (choice i).norm_elementary_le d a⟩⟩

theorem elementary_apply (d : D) (a : A) (i : Index D A) :
    elementary d a i = (choice i).left d * (choice i).right a := rfl

theorem elementary_mul (d e : D) (a b : A) :
    elementary d a * elementary e b = elementary (d * e) (a * b) := by
  refine lp.ext (funext fun i => ?_)
  change (choice i).left d * (choice i).right a * ((choice i).left e * (choice i).right b) =
    (choice i).left (d * e) * (choice i).right (a * b)
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc ((choice i).right a), ← (choice i).commute e a,
    mul_assoc, mul_assoc]

theorem star_elementary (d : D) (a : A) : star (elementary d a) = elementary (star d) (star a) := by
  refine lp.ext (funext fun i => ?_)
  change star ((choice i).left d * (choice i).right a) =
    (choice i).left (star d) * (choice i).right (star a)
  rw [star_mul, ← map_star, ← map_star]
  exact ((choice i).commute _ _).symm

variable (D A)

def elementaryLinear : D ⊗[ℝ] A →ₗ[ℝ] Ambient D A :=
  TensorProduct.lift (LinearMap.mk₂ ℝ elementary
    (fun d e a => lp.ext (funext fun i => by
      change (choice i).left (d + e) * (choice i).right a =
        (choice i).left d * (choice i).right a + (choice i).left e * (choice i).right a
      rw [map_add, add_mul]))
    (fun r d a => lp.ext (funext fun i => by
      change (choice i).left (r • d) * (choice i).right a =
        r • ((choice i).left d * (choice i).right a)
      rw [map_smul, smul_mul_assoc]))
    (fun d a b => lp.ext (funext fun i => by
      change (choice i).left d * (choice i).right (a + b) =
        (choice i).left d * (choice i).right a + (choice i).left d * (choice i).right b
      rw [map_add, mul_add]))
    (fun r d a => lp.ext (funext fun i => by
      change (choice i).left d * (choice i).right (r • a) =
        r • ((choice i).left d * (choice i).right a)
      rw [map_smul, mul_smul_comm])))

variable {D A}

@[simp] theorem elementaryLinear_tmul (d : D) (a : A) :
    elementaryLinear D A (d ⊗ₜ a) = elementary d a := rfl

theorem elementaryLinear_apply (t : D ⊗[ℝ] A) (i : Index D A) :
    elementaryLinear D A t i = (choice i).eval t := by
  induction t with
  | tmul d a => rfl
  | add x y hx hy =>
    rw [map_add, map_add, ← hx, ← hy]
    rfl

theorem elementaryLinear_mem_mul {x y : Ambient D A}
    (hx : x ∈ LinearMap.range (elementaryLinear D A))
    (hy : y ∈ LinearMap.range (elementaryLinear D A)) :
    x * y ∈ LinearMap.range (elementaryLinear D A) := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  induction t with
  | add x y hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | tmul d a =>
    induction s with
    | add x y hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | tmul e b => exact ⟨(d * e) ⊗ₜ (a * b), (elementary_mul d e a b).symm⟩

theorem elementaryLinear_mem_star {x : Ambient D A}
    (hx : x ∈ LinearMap.range (elementaryLinear D A)) :
    star x ∈ LinearMap.range (elementaryLinear D A) := by
  obtain ⟨t, rfl⟩ := hx
  induction t with
  | add x y hx hy => rw [map_add, star_add]; exact add_mem hx hy
  | tmul d a => exact ⟨star d ⊗ₜ star a, (star_elementary d a).symm⟩

variable (D A)

def algebraicSubalgebra : NonUnitalStarSubalgebra ℝ (Ambient D A) where
  carrier := LinearMap.range (elementaryLinear D A)
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' r _ h := Submodule.smul_mem _ r h
  mul_mem' := elementaryLinear_mem_mul
  star_mem' := elementaryLinear_mem_star

def subalgebra : NonUnitalStarSubalgebra ℝ (Ambient D A) :=
  (algebraicSubalgebra D A).topologicalClosure

abbrev Carrier : Type u := subalgebra D A

instance : CompleteSpace (Carrier D A) :=
  (algebraicSubalgebra D A).isClosed_topologicalClosure.completeSpace_coe

instance : IsScalarTower ℝ (Carrier D A) (Carrier D A) :=
  ⟨fun r x y => Subtype.ext (smul_mul_assoc r (x : Ambient D A) (y : Ambient D A))⟩

instance : SMulCommClass ℝ (Carrier D A) (Carrier D A) :=
  ⟨fun r x y => Subtype.ext (mul_smul_comm r (x : Ambient D A) (y : Ambient D A)).symm⟩

instance : NormedStarGroup (Carrier D A) :=
  ⟨fun x => (norm_star (x : Ambient D A)).le⟩

instance : CStarRing (Carrier D A) :=
  ⟨fun x => CStarRing.norm_mul_self_le (x : Ambient D A)⟩

instance : StarModule ℝ (Carrier D A) :=
  ⟨fun r x => Subtype.ext (star_smul r (x : Ambient D A))⟩

def tens : D ⊗[ℝ] A →ₗ[ℝ] Carrier D A :=
  (elementaryLinear D A).codRestrict (subalgebra D A).toSubmodule fun t =>
    (algebraicSubalgebra D A).le_topologicalClosure ⟨t, rfl⟩

variable {D A}

def tmul (d : D) (a : A) : Carrier D A := tens D A (d ⊗ₜ a)

theorem tens_tmul (d : D) (a : A) : tens D A (d ⊗ₜ a) = tmul d a := rfl

theorem tmul_val (d : D) (a : A) : (tmul d a : Ambient D A) = elementary d a := rfl

theorem tmul_mul (d e : D) (a b : A) : tmul d a * tmul e b = tmul (d * e) (a * b) :=
  Subtype.ext (elementary_mul d e a b)

theorem star_tmul (d : D) (a : A) : star (tmul d a) = tmul (star d) (star a) :=
  Subtype.ext (star_elementary d a)

theorem denseRange_tens : DenseRange (tens D A) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  exact x.2

theorem hom_ext {C : Type*} [NonUnitalNonAssocSemiring C] [Module ℝ C] [Star C]
    [TopologicalSpace C] [T2Space C] {f g : Carrier D A →⋆ₙₐ[ℝ] C} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ d a, f (tmul d a) = g (tmul d a)) : f = g := by
  refine DFunLike.coe_injective (denseRange_tens.equalizer hf hg (funext fun t => ?_))
  change f (tens D A t) = g (tens D A t)
  induction t with
  | tmul d a => exact h d a
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem norm_eval_le (p : Pair D A) (t : D ⊗[ℝ] A) : ‖p.eval t‖ ≤ ‖tens D A t‖ := by
  let i : Index D A := ⟨fun t => ‖p.eval t‖, p, fun _ => rfl⟩
  have h : ‖p.eval t‖ = ‖(choice i).eval t‖ := i.2.choose_spec t
  rw [h, ← elementaryLinear_apply]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (elementaryLinear D A t) i

def ofCLM {B : Type*} [NonUnitalNormedRing B] [StarRing B] [ContinuousStar B] [NormedSpace ℝ B]
    (f : Carrier D A →L[ℝ] B)
    (hm : ∀ d e a b, f (tmul (d * e) (a * b)) = f (tmul d a) * f (tmul e b))
    (hs : ∀ d a, f (tmul (star d) (star a)) = star (f (tmul d a))) :
    Carrier D A →⋆ₙₐ[ℝ] B where
  toFun := f
  map_smul' r x := map_smul f r x
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' x y := by
    refine denseRange_tens.induction_on₂ (isClosed_eq
      (f.continuous.comp (continuous_fst.mul continuous_snd))
      ((f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)))
      (fun t s => ?_) x y
    induction t with
    | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add, add_mul]
    | tmul d a =>
      induction s with
      | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, map_add, mul_add]
      | tmul e b => rw [tens_tmul, tens_tmul, tmul_mul, hm]
  map_star' x := by
    refine denseRange_tens.induction_on x (isClosed_eq (f.continuous.comp continuous_star)
      f.continuous.star) fun t => ?_
    induction t with
    | add x y hx hy => rw [map_add, star_add, map_add, hx, hy, map_add, star_add]
    | tmul d a => rw [tens_tmul, star_tmul, hs]

def liftCLM (p : Pair D A) : Carrier D A →L[ℝ] p.C := p.eval.extendOfNorm (tens D A)

theorem liftCLM_tmul (p : Pair D A) (d : D) (a : A) :
    liftCLM p (tmul d a) = p.left d * p.right a :=
  LinearMap.extendOfNorm_eq denseRange_tens
    ⟨1, fun t => (one_mul ‖tens D A t‖).symm ▸ norm_eval_le p t⟩ (d ⊗ₜ a)

def lift (p : Pair D A) : Carrier D A →⋆ₙₐ[ℝ] p.C :=
  ofCLM (liftCLM p)
    (fun d e a b => by
      rw [liftCLM_tmul, liftCLM_tmul, liftCLM_tmul, map_mul, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (p.left e), p.commute e a, mul_assoc])
    (fun d a => by
      rw [liftCLM_tmul, liftCLM_tmul, star_mul]
      simpa only [map_star] using p.commute (star d) (star a))

theorem lift_tmul (p : Pair D A) (d : D) (a : A) : lift p (tmul d a) = p.left d * p.right a :=
  liftCLM_tmul p d a

theorem continuous_lift (p : Pair D A) : Continuous (lift p) := (liftCLM p).continuous

section Map

variable {D' A' : Type u}
  [NonUnitalNormedRing D'] [StarRing D'] [CStarRing D'] [NormedSpace ℝ D'] [StarModule ℝ D']
  [IsScalarTower ℝ D' D'] [SMulCommClass ℝ D' D'] [CompleteSpace D']
  [NonUnitalNormedRing A'] [StarRing A'] [CStarRing A'] [NormedSpace ℝ A'] [StarModule ℝ A']
  [IsScalarTower ℝ A' A'] [SMulCommClass ℝ A' A'] [CompleteSpace A']

variable (f : D →⋆ₙₐ[ℝ] D') (g : A →⋆ₙₐ[ℝ] A')

def mapLinear : D ⊗[ℝ] A →ₗ[ℝ] Carrier D' A' :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun d a => tmul (f d) (g a))
    (fun d e a => by
      rw [map_add]
      exact congrArg (tens D' A') (TensorProduct.add_tmul _ _ _) |>.trans (map_add _ _ _))
    (fun r d a => by
      rw [map_smul]
      exact congrArg (tens D' A') (TensorProduct.smul_tmul' _ _ _).symm |>.trans (map_smul _ _ _))
    (fun d a b => by
      rw [map_add]
      exact congrArg (tens D' A') (TensorProduct.tmul_add _ _ _) |>.trans (map_add _ _ _))
    (fun r d a => by
      rw [map_smul]
      exact congrArg (tens D' A') (TensorProduct.tmul_smul _ _ _) |>.trans (map_smul _ _ _)))

omit [CStarRing D] [StarModule ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [CompleteSpace D]
  [CStarRing A] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem mapLinear_tmul (d : D) (a : A) : mapLinear f g (d ⊗ₜ a) = tmul (f d) (g a) := rfl

theorem norm_mapLinear_le (t : D ⊗[ℝ] A) : ‖mapLinear f g t‖ ≤ ‖tens D A t‖ := by
  change ‖(mapLinear f g t : Ambient D' A')‖ ≤ ‖tens D A t‖
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun i => ?_
  let q : Pair D A :=
    { C := (choice i).C
      left := (choice i).left.comp f
      right := (choice i).right.comp g
      commute := fun d a => (choice i).commute (f d) (g a) }
  have h : (mapLinear f g t : Ambient D' A') i = q.eval t := by
    induction t with
    | tmul d a => rfl
    | add x y hx hy =>
      rw [map_add, map_add, ← hx, ← hy]
      rfl
  rw [h]
  exact norm_eval_le q t

def mapCLM : Carrier D A →L[ℝ] Carrier D' A' := (mapLinear f g).extendOfNorm (tens D A)

theorem mapCLM_tmul (d : D) (a : A) : mapCLM f g (tmul d a) = tmul (f d) (g a) :=
  LinearMap.extendOfNorm_eq denseRange_tens
    ⟨1, fun t => (one_mul ‖tens D A t‖).symm ▸ norm_mapLinear_le f g t⟩ (d ⊗ₜ a)

def map : Carrier D A →⋆ₙₐ[ℝ] Carrier D' A' :=
  ofCLM (mapCLM f g)
    (fun d e a b => by
      rw [mapCLM_tmul, mapCLM_tmul, mapCLM_tmul, tmul_mul, map_mul, map_mul])
    (fun d a => by rw [mapCLM_tmul, mapCLM_tmul, star_tmul, map_star, map_star])

theorem map_tmul (d : D) (a : A) : map f g (tmul d a) = tmul (f d) (g a) := mapCLM_tmul f g d a

theorem continuous_map : Continuous (map f g) := (mapCLM f g).continuous

end Map

theorem map_id_id :
    map (NonUnitalStarAlgHom.id ℝ D) (NonUnitalStarAlgHom.id ℝ A) =
      NonUnitalStarAlgHom.id ℝ (Carrier D A) :=
  hom_ext (continuous_map _ _) continuous_id fun d a => map_tmul _ _ d a

theorem map_comp_map {D' A' D'' A'' : Type u}
    [NonUnitalNormedRing D'] [StarRing D'] [CStarRing D'] [NormedSpace ℝ D'] [StarModule ℝ D']
    [IsScalarTower ℝ D' D'] [SMulCommClass ℝ D' D'] [CompleteSpace D']
    [NonUnitalNormedRing A'] [StarRing A'] [CStarRing A'] [NormedSpace ℝ A'] [StarModule ℝ A']
    [IsScalarTower ℝ A' A'] [SMulCommClass ℝ A' A'] [CompleteSpace A']
    [NonUnitalNormedRing D''] [StarRing D''] [CStarRing D''] [NormedSpace ℝ D'']
    [StarModule ℝ D''] [IsScalarTower ℝ D'' D''] [SMulCommClass ℝ D'' D''] [CompleteSpace D'']
    [NonUnitalNormedRing A''] [StarRing A''] [CStarRing A''] [NormedSpace ℝ A'']
    [StarModule ℝ A''] [IsScalarTower ℝ A'' A''] [SMulCommClass ℝ A'' A''] [CompleteSpace A'']
    (f : D →⋆ₙₐ[ℝ] D') (g : A →⋆ₙₐ[ℝ] A') (f' : D' →⋆ₙₐ[ℝ] D'') (g' : A' →⋆ₙₐ[ℝ] A'') :
    (map f' g').comp (map f g) = map (f'.comp f) (g'.comp g) :=
  hom_ext ((continuous_map f' g').comp (continuous_map f g)) (continuous_map _ _) fun d a => by
    rw [NonUnitalStarAlgHom.comp_apply, map_tmul, map_tmul, map_tmul]
    rfl

theorem isCStar_of_le_complex {E : Type*} [NonUnitalCStarAlgebra E]
    (S : NonUnitalStarSubalgebra ℝ E) (hS : IsClosed (S : Set E)) (x : E) (hx : x ∈ S) :
    ∃ d ∈ S, star x * x + d + star x * x * d = 0 ∧ d + star x * x + d * (star x * x) = 0 := by
  let : PartialOrder E := CStarAlgebra.spectralOrder _
  have : StarOrderedRing E := CStarAlgebra.spectralOrderedRing _
  have hb : 0 ≤ star x * x := star_mul_self_nonneg x
  have hbS : star x * x ∈ S := mul_mem (star_mem hx) hx
  generalize star x * x = b at hb hbS ⊢
  let g : ℝ → ℝ := fun t => -t / (1 + t)
  have hn : ∀ t ∈ quasispectrum ℝ b, 1 + t ≠ 0 := fun t ht => by
    have := quasispectrum_nonneg_of_nonneg b hb t ht
    positivity
  have hg : ContinuousOn g (quasispectrum ℝ b) :=
    continuousOn_id.neg.div (continuousOn_const.add continuousOn_id) hn
  have hg₀ : g 0 = 0 := by simp [g]
  have hsa : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb
  have h₁ : b + cfcₙ g b + b * cfcₙ g b = 0 := by
    have hz : cfcₙ (fun t => t + g t + t * g t) b = 0 := by
      refine (cfcₙ_congr fun t ht => ?_).trans (cfcₙ_const_zero ℝ b)
      have := hn t ht
      simp only [g]
      field_simp
      ring
    have ha : ContinuousOn (fun t => t + g t) (quasispectrum ℝ b) := continuousOn_id.add hg
    have hm : ContinuousOn (fun t => t * g t) (quasispectrum ℝ b) := continuousOn_id.mul hg
    have ha₀ : (0 : ℝ) + g 0 = 0 := by rw [hg₀, add_zero]
    have hm₀ : (0 : ℝ) * g 0 = 0 := zero_mul _
    rwa [cfcₙ_add (a := b) (fun t => t + g t) (fun t => t * g t) ha ha₀ hm hm₀,
      cfcₙ_add (a := b) (fun t => t) g continuousOn_id rfl hg hg₀,
      cfcₙ_mul (a := b) (fun t => t) g continuousOn_id rfl hg hg₀, cfcₙ_id' ℝ b] at hz
  have h₂ : cfcₙ g b + b + cfcₙ g b * b = 0 := by
    have hc : cfcₙ g b * b = b * cfcₙ g b := ((Commute.refl b).cfcₙ_real g).eq
    rw [hc, add_comm (cfcₙ g b)]
    exact h₁
  exact ⟨cfcₙ g b, NonUnitalStarAlgebra.elemental.le_of_mem hS hbS (cfcₙ_mem_elemental g b),
    h₁, h₂⟩

variable (D A)

theorem isCStar : Statement.IsCStar ℝ (Carrier D A) := by
  refine MeyerNest.Cone.isCStar_iff.2 fun x => ?_
  obtain ⟨d, hd, h₁, h₂⟩ := isCStar_of_le_complex (E := Ambient D A) (subalgebra D A)
    (algebraicSubalgebra D A).isClosed_topologicalClosure x x.2
  exact ⟨⟨d, hd⟩, Subtype.ext h₁, Subtype.ext h₂⟩

theorem continuous_tmul : Continuous fun p : D × A => tmul p.1 p.2 := by
  let B : D →L[ℝ] A →L[ℝ] Carrier D A :=
    LinearMap.mkContinuous₂ ((TensorProduct.mk ℝ D A).compr₂ (tens D A)) 1 fun d a => by
      rw [one_mul]
      change ‖elementary d a‖ ≤ ‖d‖ * ‖a‖
      exact lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun i => (choice i).norm_elementary_le d a
  exact B.continuous₂

instance [SeparableSpace D] [SeparableSpace A] : SeparableSpace (Carrier D A) := by
  have : SecondCountableTopology D := UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopology A := UniformSpace.secondCountable_of_separable _
  have h : IsSeparable (Submodule.span ℝ (Set.range fun p : D × A => tmul p.1 p.2) :
      Set (Carrier D A)) := (isSeparable_range (continuous_tmul D A)).span
  have hd : Dense (Submodule.span ℝ (Set.range fun p : D × A => tmul p.1 p.2) :
      Set (Carrier D A)) := by
    refine denseRange_tens.mono ?_
    rintro _ ⟨t, rfl⟩
    induction t with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul d a => exact Submodule.subset_span ⟨(d, a), rfl⟩
  exact hd.isSeparable_iff.1 h

end Bost.KK.RealTensor
