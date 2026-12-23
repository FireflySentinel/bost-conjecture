module

public import Bost.Criterion.Universal.CornerData
public import Bost.KK.Descent.Factorization.SplitCycle
public import Bost.KK.Descent.Factorization.Product

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace

namespace Bost.KK.Factorization.Matrix2

open Analytic Statement KK.Group Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)

local instance : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

local notation "Coeff" => X.alg.carrier
local notation "M" => (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier))
local notation "S" => (sumModule (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)) (selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)))

set_option backward.isDefEq.respectTransparency false

abbrev E : EquivariantHilbertModule X.alg.action :=
  sumEquivariant (selfEquivariantModule X.alg.action) (selfEquivariantModule X.alg.action)

instance : (E X).StronglyContinuous := by
  constructor
  intro z
  exact (prodToSum (M) (M)).continuous.comp
    ((IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) z.1).prodMk
      (IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) z.2))

instance : SeparableSpace (E X).hilbert.V :=
  (sumCoordL (M) (M)).symm.surjective.denseRange.separableSpace (sumCoordL (M) (M)).symm.continuous

abbrev obj : Obj.{u} 𝕜 G := compactObj (E X)

local notation "K" => compact (E X)

def vectorIn (i : Fin 2) : Coeff →L[𝕜] (S).V :=
  (prodToSum (M) (M)).comp (if i=0 then ContinuousLinearMap.inl 𝕜 Coeff Coeff else ContinuousLinearMap.inr 𝕜 Coeff Coeff)

def vectorOut (i : Fin 2) : (S).V →L[𝕜] Coeff :=
  (if i=0 then ContinuousLinearMap.fst 𝕜 Coeff Coeff else ContinuousLinearMap.snd 𝕜 Coeff Coeff).comp (sumToProd (M) (M))

theorem in_apply (i : Fin 2) (b : Coeff) : vectorIn X i b = if i=0 then sumMk (M) (M) b 0 else sumMk (M) (M) 0 b := by
  fin_cases i <;> rfl

theorem out_apply (i : Fin 2) (x : (S).V) : vectorOut X i x = if i=0 then x.1 else x.2 := by
  fin_cases i <;> rfl

theorem out_in (i j : Fin 2) (b : Coeff) : vectorOut X i (vectorIn X j b) = if i=j then b else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem in_out_sum (x : (S).V) : ∑ i : Fin 2, vectorIn X i (vectorOut X i x)=x := by
  rw [Fin.sum_univ_two]
  exact SumSpace.ext (add_zero _ ) (zero_add _)

def entryOp (i j : Fin 2) : ((S).V →L[𝕜] (S).V) →L[𝕜] (Coeff →L[𝕜] Coeff) :=
  (ContinuousLinearMap.compL 𝕜 Coeff (S).V Coeff (vectorOut X i)).comp
    ((ContinuousLinearMap.compL 𝕜 Coeff (S).V (S).V).flip (vectorIn X j))

theorem entryOp_apply (i j : Fin 2) (T : (S).V →L[𝕜] (S).V) (b : Coeff) :
    entryOp X i j T b = vectorOut X i (T (vectorIn X j b)) := rfl

theorem selfLeft_injective : Function.Injective (selfLeft (𝕜 := 𝕜) (B := Coeff)) := by
  intro b c h
  have e := congrArg (fun T : Coeff →L[𝕜] Coeff => T (star (b-c))) h
  change b*star (b-c)=c*star (b-c) at e
  have h0 : (b-c)*star (b-c)=0 := by rw [sub_mul,e,sub_self]
  have hn : ‖b-c‖*‖b-c‖=0 := by rw [← CStarRing.norm_self_mul_star,h0,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))

theorem selfLeft_isometry : Isometry (selfLeft (𝕜 := 𝕜) (B := Coeff)) := by
  have hn (b : Coeff) : ‖selfLeft (𝕜 := 𝕜) b‖ = ‖b‖ := by
    apply le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun x => norm_mul_le b x)
    by_cases hb : b=0
    · rw [hb,norm_zero]; exact norm_nonneg _
    · have hp : 0<‖b‖ := norm_pos_iff.mpr hb
      have h := (selfLeft (𝕜 := 𝕜) b).le_opNorm (star b)
      change ‖b*star b‖ ≤ ‖selfLeft (𝕜 := 𝕜) b‖*‖star b‖ at h
      rw [CStarRing.norm_self_mul_star,norm_star] at h
      exact (mul_le_mul_iff_left₀ hp).mp h
  exact AddMonoidHomClass.isometry_of_norm (selfLeft (𝕜 := 𝕜) (B := Coeff)) hn

theorem entryOp_rankOne (i j : Fin 2) (x y : (S).V) :
    entryOp X i j ((S).rankOne x y) = selfLeft (vectorOut X i x * star (vectorOut X j y)) := by
  apply ContinuousLinearMap.ext
  intro b
  rw [entryOp_apply,(S).rankOne_apply]
  fin_cases i <;> fin_cases j
  · change x.1*(star y.1*b+star y.2*0)=x.1*star y.1*b
    rw [mul_zero,add_zero,mul_assoc]
  · change x.1*(star y.1*0+star y.2*b)=x.1*star y.2*b
    rw [mul_zero,zero_add,mul_assoc]
  · change x.2*(star y.1*b+star y.2*0)=x.2*star y.1*b
    rw [mul_zero,add_zero,mul_assoc]
  · change x.2*(star y.1*0+star y.2*b)=x.2*star y.2*b
    rw [mul_zero,zero_add,mul_assoc]

theorem entryOp_range (i j : Fin 2) (T : K) : ∃ b : Coeff, selfLeft b=entryOp X i j T.val.val := by
  let W : Submodule 𝕜 (Coeff →L[𝕜] Coeff) := (selfLeft (𝕜 := 𝕜) (B := Coeff) : Coeff →ₗ[𝕜] (Coeff →L[𝕜] Coeff)).range
  have hW : IsClosed (W : Set (Coeff →L[𝕜] Coeff)) := (selfLeft_isometry X).isClosedEmbedding.isClosed_range
  have hspan : Submodule.span 𝕜 (Set.range fun p : (S).V × (S).V => (S).rankOne p.1 p.2) ≤ W.comap (entryOp X i j).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change entryOp X i j ((S).rankOne x y) ∈ W
    rw [entryOp_rankOne]
    exact ⟨_,rfl⟩
  exact closure_minimal (fun z hz => hspan hz) (hW.preimage (entryOp X i j).continuous) T.property

def entry (T : K) (i j : Fin 2) : Coeff := Classical.choose (entryOp_range X i j T)

theorem selfLeft_entry (T : K) (i j : Fin 2) : selfLeft (entry X T i j) = entryOp X i j T.val.val :=
  Classical.choose_spec (entryOp_range X i j T)

theorem entry_action (T : K) (x : (S).V) (i : Fin 2) :
    vectorOut X i (T.val.val x) = ∑ j : Fin 2, entry X T i j * vectorOut X j x := by
  nth_rewrite 1 [← in_out_sum X x]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← entryOp_apply,← selfLeft_entry,selfLeft_apply]

theorem entry_ext {T U : K} (h : ∀ i j, entry X T i j=entry X U i j) : T=U := by
  apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
  rw [← in_out_sum X (T.val.val x),← in_out_sum X (U.val.val x)]
  refine Finset.sum_congr rfl fun i _ => congrArg (vectorIn X i) ?_
  rw [entry_action,entry_action]
  exact Finset.sum_congr rfl fun j _ => by rw [h]

def ofEntries (a : Fin 2 → Fin 2 → Coeff) : K :=
  ⟨diagAdj (M) (M) (Kernel.fullLeftHom X (a 0 0),Kernel.fullLeftHom X (a 1 1)) +
    swapAdj (M) * diagAdj (M) (M) (Kernel.fullLeftHom X (a 1 0),Kernel.fullLeftHom X (a 0 1)),
    (S).compactOperators.add_mem
      (diagOp_mem_compact (M) (M) (Kernel.fullLeft_compact (a 0 0)) (Kernel.fullLeft_compact (a 1 1)))
      ((S).adjointable_mul_mem_compact _
        (diagOp_mem_compact (M) (M) (Kernel.fullLeft_compact (a 1 0)) (Kernel.fullLeft_compact (a 0 1))))⟩

theorem ofEntries_apply (a : Fin 2 → Fin 2 → Coeff) (x : (S).V) :
    (ofEntries X a).val.val x = sumMk (M) (M) (a 0 0*x.1+a 0 1*x.2) (a 1 1*x.2+a 1 0*x.1) := rfl

theorem entry_ofEntries (a : Fin 2 → Fin 2 → Coeff) (i j : Fin 2) : entry X (ofEntries X a) i j=a i j := by
  apply selfLeft_injective X
  rw [selfLeft_entry]
  apply ContinuousLinearMap.ext
  intro b
  rw [entryOp_apply,ofEntries_apply]
  fin_cases i <;> fin_cases j
  · change a 0 0*b+a 0 1*0=a 0 0*b; rw [mul_zero,add_zero]
  · change a 0 0*0+a 0 1*b=a 0 1*b; rw [mul_zero,zero_add]
  · change a 1 1*0+a 1 0*b=a 1 0*b; rw [mul_zero,zero_add]
  · change a 1 1*b+a 1 0*0=a 1 1*b; rw [mul_zero,add_zero]

theorem ofEntries_entry (T : K) : ofEntries X (entry X T)=T :=
  entry_ext X (fun i j => entry_ofEntries X (entry X T) i j)

theorem entry_zero (i j : Fin 2) : entry X (0:K) i j=0 := by
  apply selfLeft_injective X
  rw [selfLeft_entry,map_zero]
  exact map_zero (entryOp X i j)

theorem entry_add (T U : K) (i j : Fin 2) : entry X (T+U) i j=entry X T i j+entry X U i j := by
  apply selfLeft_injective X
  rw [selfLeft_entry,map_add,selfLeft_entry,selfLeft_entry]
  exact map_add (entryOp X i j) T.val.val U.val.val

theorem entry_smul (r : 𝕜) (T : K) (i j : Fin 2) : entry X (r • T) i j=r • entry X T i j := by
  apply selfLeft_injective X
  rw [selfLeft_entry,map_smul,selfLeft_entry]
  exact map_smul (entryOp X i j) r T.val.val

def entryCLM (i j : Fin 2) : K →L[𝕜] Coeff := by
  let L : K →ₗ[𝕜] Coeff :=
    { toFun := fun T => entry X T i j
      map_add' a b := entry_add X a b i j
      map_smul' r a := entry_smul X r a i j }
  refine L.mkContinuous ‖entryOp X i j‖ ?_
  intro T
  change ‖entry X T i j‖ ≤ ‖entryOp X i j‖*‖T.val.val‖
  have hn : ‖selfLeft (𝕜 := 𝕜) (entry X T i j)‖=‖entry X T i j‖ :=
    (selfLeft_isometry X).norm_map_of_map_zero (map_zero _) _
  rw [← hn,selfLeft_entry]
  exact (entryOp X i j).le_opNorm T.val.val

theorem entry_mul (T U : K) (i j : Fin 2) : entry X (T*U) i j=∑ k : Fin 2, entry X T i k*entry X U k j := by
  apply selfLeft_injective X
  rw [selfLeft_entry,map_sum]
  apply ContinuousLinearMap.ext
  intro b
  change vectorOut X i (T.val.val (U.val.val (vectorIn X j b))) = _
  rw [entry_action]
  simp only [sum_apply,selfLeft_apply,mul_assoc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [entry_action]
  simp only [out_in]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem ofEntries_adjoint (a : Fin 2 → Fin 2 → Coeff) :
    (S).IsAdjoint (ofEntries X a).val.val (ofEntries X (fun i j => star (a j i))).val.val := by
  intro x y
  rw [ofEntries_apply,ofEntries_apply]
  change star (a 0 0*x.1+a 0 1*x.2)*y.1+star (a 1 1*x.2+a 1 0*x.1)*y.2 =
    star x.1*(star (a 0 0)*y.1+star (a 1 0)*y.2)+star x.2*(star (a 1 1)*y.2+star (a 0 1)*y.1)
  simp only [star_add,star_mul,add_mul,mul_add,mul_assoc]
  abel

theorem entry_star (T : K) (i j : Fin 2) : entry X (star T) i j=star (entry X T j i) := by
  have he : star T = ofEntries X (fun i j => star (entry X T j i)) := by
    apply Subtype.ext; apply Subtype.ext
    have h : (S).IsAdjoint T.val.val (ofEntries X (fun i j => star (entry X T j i))).val.val := by
      nth_rewrite 1 [← ofEntries_entry X T]
      exact ofEntries_adjoint X _
    exact ((S).isAdjoint_star _).unique h
  rw [he,entry_ofEntries]

theorem entry_equivariant (T : K) (g : G) (i j : Fin 2) :
    entry X ((compactAction (E X)) g T) i j = X.alg.action g (entry X T i j) := by
  apply selfLeft_injective X
  rw [selfLeft_entry]
  apply ContinuousLinearMap.ext
  intro b
  change vectorOut X i ((E X).act g (T.val.val ((E X).act g⁻¹ (vectorIn X j b)))) = _
  have h₁ (i : Fin 2) (x : (S).V) (k : G) : vectorOut X i ((E X).act k x) = X.alg.action k (vectorOut X i x) := by
    fin_cases i <;> rfl
  have h₂ (j : Fin 2) (b : Coeff) (k : G) : (E X).act k (vectorIn X j b) = vectorIn X j (X.alg.action k b) := by
    fin_cases j
    · apply SumSpace.ext
      · rfl
      · change X.alg.action k 0=0; exact map_zero _
    · apply SumSpace.ext
      · change X.alg.action k 0=0; exact map_zero _
      · rfl
  rw [h₁,h₂,← entryOp_apply,← selfLeft_entry,selfLeft_apply,map_mul,← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply]
  rfl

def projection : (S).adjointable := diagAdj (M) (M) (1,0)

theorem projection_square : projection X * projection X = projection X := by
  rw [projection,← map_mul]
  simp

theorem projection_star : star (projection X) = projection X := by
  rw [projection,← map_star]
  congr 1
  exact Prod.ext (star_one _) (star_zero _)

theorem projection_norm_le : ‖projection X‖ ≤ 1 :=
  norm_diagAdj_le (M) (M) (1,0) ContinuousLinearMap.norm_id_le (by simp)

theorem projection_equivariant (g : G) : (E X).translate g (projection X) = projection X := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change X.alg.action g (X.alg.action g⁻¹ z.1) = z.1
    rw [← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply]
  · change X.alg.action g 0 = 0
    exact map_zero _

def leftProjection (T : K) : K :=
  ⟨projection X*T.val,(S).adjointable_mul_mem_compact _ T.property⟩

def rightProjection (T : K) : K :=
  ⟨T.val*projection X,(S).mul_adjointable_mem_compact _ T.property⟩

theorem entry_leftProjection (T : K) (i j : Fin 2) :
    entry X (leftProjection X T) i j = if i=0 then entry X T i j else 0 := by
  apply selfLeft_injective X
  rw [selfLeft_entry]
  apply ContinuousLinearMap.ext
  intro b
  change vectorOut X i ((projection X).val (T.val.val (vectorIn X j b))) =
    selfLeft (if i=0 then entry X T i j else 0) b
  fin_cases i
  · change vectorOut X 0 (T.val.val (vectorIn X j b)) = selfLeft (entry X T 0 j) b
    rw [selfLeft_entry,entryOp_apply]
  · change 0 = selfLeft 0 b
    rw [map_zero,zero_apply]

theorem entry_rightProjection (T : K) (i j : Fin 2) :
    entry X (rightProjection X T) i j = if j=0 then entry X T i j else 0 := by
  apply selfLeft_injective X
  rw [selfLeft_entry]
  apply ContinuousLinearMap.ext
  intro b
  change vectorOut X i (T.val.val ((projection X).val (vectorIn X j b))) =
    selfLeft (if j=0 then entry X T i j else 0) b
  fin_cases j
  · change vectorOut X i (T.val.val (vectorIn X 0 b)) = selfLeft (entry X T i 0) b
    rw [selfLeft_entry,entryOp_apply]
  · change vectorOut X i (T.val.val 0) = selfLeft 0 b
    rw [map_zero,map_zero,map_zero,zero_apply]

def cornerData (i : Fin 2) : CornerData X where
  E := E X
  countablyGenerated := sum_countablyGenerated
    (self_countablyGenerated (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1))
    (self_countablyGenerated (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1))
  create := vectorIn X i
  annihilate := vectorOut X i
  adjoint b x := by
    fin_cases i
    · change star b*x.1+star (0:Coeff)*x.2=star b*x.1
      rw [star_zero,zero_mul,add_zero]
    · change star (0:Coeff)*x.1+star b*x.2=star b*x.2
      rw [star_zero,zero_mul,zero_add]
  annihilate_create := fun b => by rw [out_in,ite_eq_left rfl]
  create_equivariant g b := by
    fin_cases i
    · apply SumSpace.ext
      · rfl
      · change X.alg.action g 0=0; exact map_zero _
    · apply SumSpace.ext
      · change X.alg.action g 0=0; exact map_zero _
      · rfl
  annihilate_equivariant g x := by fin_cases i <;> rfl

def corner (i : Fin 2) : EquivHom X (obj X) := (cornerData X i).corner

end Bost.KK.Factorization.Matrix2
