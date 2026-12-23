module

public import Bost.KK.External.Scalar
public import Bost.Analytic.HilbertModuleUnitization

@[expose] public section

noncomputable section
open TensorProduct Bost.Analytic
open scoped CStarAlgebra TensorProduct

namespace Bost.KK.External

universe u v w w'

variable {B : Type u} [NonUnitalCStarAlgebra B] {C : Type v} [NonUnitalCStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C] (M : HilbertModule.{0,u,w} ℂ B) (D : HilbertModule.{0,v,w'} ℂ C)
  (φ : Unitization ℂ B →⋆ₙₐ[ℂ] D.adjointable)

local instance : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _


def coefficientRep : B →⋆ₙₐ[ℂ] D.adjointable := φ.comp (Unitization.inrNonUnitalStarAlgHom ℂ B)

def pairingOn (v : M.V) (a : D.V) : M.V ⊗[ℂ] D.V →ₗ[ℂ] C :=
  TensorProduct.lift
    ({ toFun := fun w => (D.innerLinear a).comp ((coefficientRep D φ (M.inner v w)).val.toLinearMap)
       map_add' := fun w z => LinearMap.ext fun b => by
         change D.inner a ((coefficientRep D φ (M.inner v (w+z))).val b) =
           D.inner a ((coefficientRep D φ (M.inner v w)).val b) + D.inner a ((coefficientRep D φ (M.inner v z)).val b)
         rw [M.inner_add,map_add]
         change D.inner a (((coefficientRep D φ (M.inner v w)).val + (coefficientRep D φ (M.inner v z)).val) b) = _
         rw [add_apply,D.inner_add]
       map_smul' := fun r w => LinearMap.ext fun b => by
         change D.inner a ((coefficientRep D φ (M.inner v (r • w))).val b) = r • D.inner a ((coefficientRep D φ (M.inner v w)).val b)
         rw [M.inner_smul,map_smul]
         change D.inner a (r • ((coefficientRep D φ (M.inner v w)).val b)) = _
         rw [D.inner_smul] } : M.V →ₗ[ℂ] D.V →ₗ[ℂ] C)

omit [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem pairingOn_tmul (v : M.V) (a : D.V) (w : M.V) (b : D.V) :
    pairingOn M D φ v a (w ⊗ₜ b) = D.inner a ((coefficientRep D φ (M.inner v w)).val b) := rfl

def pairingSL : (M.V ⊗[ℂ] D.V) →ₗ⋆[ℂ] ((M.V ⊗[ℂ] D.V) →ₗ[ℂ] C) :=
  TensorProduct.lift (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ) (pairingOn M D φ)
    (fun v w a => TensorProduct.ext' fun z b => by
      simp only [LinearMap.add_apply,pairingOn_tmul,M.inner_add_left,map_add]
      change D.inner a (((coefficientRep D φ (M.inner v z)).val +
        (coefficientRep D φ (M.inner w z)).val) b) = _
      rw [add_apply,D.inner_add])
    (fun r v a => TensorProduct.ext' fun z b => by
      simp only [LinearMap.smul_apply,pairingOn_tmul,M.inner_smul_left,map_smul,starRingEnd_apply]
      change D.inner a (star r • ((coefficientRep D φ (M.inner v z)).val b)) = _
      rw [D.inner_smul])
    (fun v a b => TensorProduct.ext' fun z d => by
      simp only [LinearMap.add_apply,pairingOn_tmul,D.inner_add_left])
    (fun r v a => TensorProduct.ext' fun z d => by
      simp only [LinearMap.smul_apply,pairingOn_tmul,D.inner_smul_left,starRingEnd_apply]))

omit [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem pairingSL_tmul (v : M.V) (a : D.V) (w : M.V) (b : D.V) :
    pairingSL M D φ (v ⊗ₜ a) (w ⊗ₜ b) = D.inner a ((coefficientRep D φ (M.inner v w)).val b) := rfl

omit [PartialOrder C] [StarOrderedRing C] in
theorem pairingSL_add_left (x y z : M.V ⊗[ℂ] D.V) :
    pairingSL M D φ (x+y) z = pairingSL M D φ x z + pairingSL M D φ y z := by rw [map_add,LinearMap.add_apply]

omit [PartialOrder C] [StarOrderedRing C] in
theorem pairingSL_star (x y : M.V ⊗[ℂ] D.V) : star (pairingSL M D φ x y) = pairingSL M D φ y x := by
  induction x with
  | tmul v a =>
    induction y with
    | tmul w b =>
      rw [pairingSL_tmul,pairingSL_tmul,D.inner_star,← M.inner_star,map_star]
      simpa only [star_star] using D.isAdjoint_star (star (coefficientRep D φ (M.inner w v))) b a
    | add y z hy hz => rw [map_add,star_add,hy,hz,pairingSL_add_left]
  | add x z hx hz => rw [pairingSL_add_left,star_add,hx,hz,map_add]

def moduleRight : C →ₗ[ℂ] (M.V ⊗[ℂ] D.V →ₗ[ℂ] M.V ⊗[ℂ] D.V) where
  toFun b := LinearMap.lTensor M.V (D.right b).toLinearMap
  map_add' b d := TensorProduct.ext' fun v a => by
    change v ⊗ₜ (D.right (b+d) a) = v ⊗ₜ (D.right b a) + v ⊗ₜ (D.right d a)
    rw [map_add,add_apply,TensorProduct.tmul_add]
  map_smul' r b := TensorProduct.ext' fun v a => by
    change v ⊗ₜ[ℂ] (D.right (r • b) a) = r • (v ⊗ₜ[ℂ] (D.right b a))
    rw [map_smul,smul_apply,TensorProduct.tmul_smul]

omit [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem moduleRight_tmul (b : C) (v : M.V) (a : D.V) :
    moduleRight M D b (v ⊗ₜ a) = v ⊗ₜ (D.right b a) := rfl

omit [PartialOrder C] [StarOrderedRing C] in
theorem pairingSL_right (x y : M.V ⊗[ℂ] D.V) (b : C) :
    pairingSL M D φ x (moduleRight M D b y) = pairingSL M D φ x y * b := by
  induction x with
  | tmul v a =>
    induction y with
    | tmul w d =>
      rw [moduleRight_tmul,pairingSL_tmul,pairingSL_tmul,
        (D.isAdjoint_star (coefficientRep D φ (M.inner v w))).rightLinear,D.inner_right]
    | add y z hy hz => simp only [map_add,hy,hz,add_mul]
  | add x z hx hz => rw [pairingSL_add_left,pairingSL_add_left,hx,hz,add_mul]

noncomputable def pairSum {k : ℕ} (v : Fin k → M.V) (a : Fin k → D.V) : C :=
  ∑ i, ∑ j, D.inner (a i) ((coefficientRep D φ (M.inner (v i) (v j))).val (a j))

omit [PartialOrder C] [StarOrderedRing C] in
theorem pairingSL_sum {k : ℕ} (v : Fin k → M.V) (a : Fin k → D.V) :
    pairingSL M D φ (∑ i, v i ⊗ₜ a i) (∑ j, v j ⊗ₜ a j) = pairSum M D φ v a := by
  simp only [pairSum,map_sum,LinearMap.sum_apply,pairingSL_tmul]
  exact Finset.sum_comm

omit [PartialOrder C] [StarOrderedRing C] in
theorem exists_sum_module_tmul (x : M.V ⊗[ℂ] D.V) :
    ∃ k : ℕ, ∃ v : Fin k → M.V, ∃ a : Fin k → D.V, x = ∑ i, v i ⊗ₜ a i := by
  induction x with
  | tmul v a => exact ⟨1,fun _ => v,fun _ => a,by rw [Fin.sum_univ_one]⟩
  | add x y hx hy =>
    obtain ⟨k,v,a,rfl⟩ := hx
    obtain ⟨l,u,b,rfl⟩ := hy
    refine ⟨k+l,Fin.addCases v u,Fin.addCases a b,?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right]

omit [PartialOrder C] [StarOrderedRing C] in
theorem inner_sum_right {k : ℕ} (a : D.V) (b : Fin k → D.V) :
    D.inner a (∑ i,b i) = ∑ i,D.inner a (b i) := map_sum (D.innerLinear a) _ _

omit [PartialOrder C] [StarOrderedRing C] in
theorem inner_sum_left {k : ℕ} (a : Fin k → D.V) (b : D.V) :
    D.inner (∑ i,a i) b = ∑ i,D.inner (a i) b := by
  rw [← D.inner_star,inner_sum_right,star_sum]
  exact Finset.sum_congr rfl fun i _ => D.inner_star b (a i)

theorem pairSum_nonneg {k : ℕ} (v : Fin k → M.V) (a : Fin k → D.V) : 0 ≤ pairSum M D φ v a := by
  obtain ⟨S,hS⟩ := M.unitizedHilbertModule.gramMatrix_factor v
  have hentry (i j : Fin k) : (M.inner (v i) (v j) : Unitization ℂ B) = ∑ l, star (S l i) * S l j := by
    have h := congrArg (fun T : CStarMatrix (Fin k) (Fin k) (Unitization ℂ B) => T i j) hS
    rw [CStarMatrix.mul_apply] at h
    simp only [CStarMatrix.star_apply] at h
    exact h
  have hφ (i j : Fin k) : coefficientRep D φ (M.inner (v i) (v j)) = ∑ l, star (φ (S l i)) * φ (S l j) := by
    change φ (M.inner (v i) (v j) : Unitization ℂ B) = _
    rw [hentry,map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul,map_star]
  let u (l : Fin k) := ∑ i, (φ (S l i)).val (a i)
  have he : pairSum M D φ v a = ∑ l, D.inner (u l) (u l) := calc
    _ = ∑ i, ∑ j, ∑ l, D.inner ((φ (S l i)).val (a i)) ((φ (S l j)).val (a j)) := by
      unfold pairSum
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hφ]
      change D.inner (a i) (((D.adjointable.val) (∑ l, star (φ (S l i)) * φ (S l j))) (a j)) = _
      rw [map_sum,sum_apply,inner_sum_right]
      apply Finset.sum_congr rfl
      intro l hl
      exact (D.isAdjoint_star (φ (S l i)) (a i) ((φ (S l j)).val (a j))).symm
    _ = ∑ l, ∑ i, ∑ j, D.inner ((φ (S l i)).val (a i)) ((φ (S l j)).val (a j)) :=
      (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
      unfold u
      simp only [inner_sum_right,inner_sum_left]
      apply Finset.sum_congr rfl
      intro l hl
      exact Finset.sum_comm
  rw [he]
  exact Finset.sum_nonneg fun l _ => by obtain ⟨c,hc⟩ := D.inner_positive (u l); rw [hc]; exact star_mul_self_nonneg c

theorem pairingSL_nonneg (x : M.V ⊗[ℂ] D.V) : 0 ≤ pairingSL M D φ x x := by
  obtain ⟨k,v,a,rfl⟩ := exists_sum_module_tmul M D x
  rw [pairingSL_sum]
  exact pairSum_nonneg M D φ v a

abbrev tensorPreHilbert : PreHilbert C where
  X := M.V ⊗[ℂ] D.V
  pair x := pairingSL M D φ x
  pair_star := pairingSL_star M D φ
  pair_nonneg := pairingSL_nonneg M D φ
  right := moduleRight M D
  pair_right := pairingSL_right M D φ

abbrev tensorModule := (tensorPreHilbert M D φ).toModule

local notation "P" => (tensorPreHilbert M D φ)
local notation "W" => (tensorModule M D φ)

def moduleTmul (x : M.V) (y : D.V) : (W).V := (P).embed (x ⊗ₜ y)

theorem moduleTmul_inner (x x' : M.V) (y y' : D.V) :
    (W).inner (moduleTmul M D φ x y) (moduleTmul M D φ x' y') =
      D.inner y ((coefficientRep D φ (M.inner x x')).val y') := by
  exact (P).inner_embed (x ⊗ₜ y) (x' ⊗ₜ y')

theorem moduleTmul_bound (x : M.V) (y : D.V) : ‖moduleTmul M D φ x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← (W).inner_norm,moduleTmul_inner]
  calc
    _ ≤ ‖y‖ * ‖(coefficientRep D φ (M.inner x x)).val y‖ := D.inner_bound _ _
    _ ≤ ‖y‖ * (‖(coefficientRep D φ (M.inner x x)).val‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖y‖ * (‖M.inner x x‖ * ‖y‖) := by
      gcongr
      exact NonUnitalStarAlgHom.norm_apply_le (coefficientRep D φ) _
    _ = _ := by rw [M.inner_norm]; ring

def moduleCreation (x : M.V) : D.V →L[ℂ] (W).V :=
  ((P).embed.comp (TensorProduct.mk ℂ M.V D.V x)).mkContinuous ‖x‖ (moduleTmul_bound M D φ x)

@[simp] theorem moduleCreation_apply (x : M.V) (y : D.V) :
    moduleCreation M D φ x y = moduleTmul M D φ x y := rfl

theorem moduleTmul_balance (x : M.V) (y : D.V) (b : B) :
    moduleTmul M D φ (M.right b x) y = moduleTmul M D φ x ((coefficientRep D φ b).val y) := by
  apply (W).eq_of_inner_eq
  intro v
  have h : (W).innerCLM (moduleTmul M D φ x ((coefficientRep D φ b).val y)) =
      (W).innerCLM (moduleTmul M D φ (M.right b x) y) := by
    apply (P).ext_embed
    intro z
    change M.V ⊗[ℂ] D.V at z
    induction z with
    | tmul a t =>
      change (W).inner (moduleTmul M D φ x ((coefficientRep D φ b).val y)) (moduleTmul M D φ a t) =
        (W).inner (moduleTmul M D φ (M.right b x) y) (moduleTmul M D φ a t)
      rw [moduleTmul_inner,moduleTmul_inner,M.inner_right_left,map_mul,map_star]
      exact D.isAdjoint_star (coefficientRep D φ b) y ((coefficientRep D φ (M.inner x a)).val t)
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  exact ((W).inner_star _ v).symm.trans ((congrArg star (DFunLike.congr_fun h v).symm).trans ((W).inner_star _ v))

def moduleEndHom : M.adjointable →ₐ[ℂ] Module.End ℂ M.V where
  toFun T := T.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext x
    change (algebraMap ℂ (M.V →L[ℂ] M.V) r) x = r • x
    rw [Algebra.algebraMap_eq_smul_one,smul_apply,one_apply_eq_self]

def moduleAmpAlg : M.adjointable →ₐ[ℂ] Module.End ℂ (M.V ⊗[ℂ] D.V) :=
  (Module.End.rTensorAlgHom ℂ M.V D.V).comp (moduleEndHom M)

omit [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem moduleAmpAlg_tmul (T : M.adjointable) (x : M.V) (y : D.V) :
    moduleAmpAlg M D T (x ⊗ₜ y) = T.val x ⊗ₜ y := rfl

omit [PartialOrder C] [StarOrderedRing C] in
theorem pairing_adjoint_of_tmul (f g : M.V ⊗[ℂ] D.V →ₗ[ℂ] M.V ⊗[ℂ] D.V)
    (h : ∀ v a w b, pairingSL M D φ (f (v ⊗ₜ a)) (w ⊗ₜ b) = pairingSL M D φ (v ⊗ₜ a) (g (w ⊗ₜ b)))
    (x y : M.V ⊗[ℂ] D.V) : pairingSL M D φ (f x) y = pairingSL M D φ x (g y) := by
  induction x with
  | tmul v a =>
    induction y with
    | tmul w b => exact h v a w b
    | add y y' hy hy' => simp only [map_add,hy,hy']
  | add x x' hx hx' => rw [map_add f,pairingSL_add_left,pairingSL_add_left,hx,hx']

theorem moduleAmpAlg_adjoint (T : M.adjointable) (x y : M.V ⊗[ℂ] D.V) :
    (P).pair (moduleAmpAlg M D T x) y = (P).pair x (moduleAmpAlg M D (star T) y) :=
  pairing_adjoint_of_tmul M D φ _ _ (fun v a w b => by
    rw [moduleAmpAlg_tmul,moduleAmpAlg_tmul,pairingSL_tmul,pairingSL_tmul,M.isAdjoint_star T v w]) x y

def moduleAmp : M.adjointable →⋆ₐ[ℂ] (W).adjointable :=
  (P).mapHom (moduleAmpAlg M D) (moduleAmpAlg_adjoint M D φ)

@[simp] theorem moduleAmp_tmul (T : M.adjointable) (x : M.V) (y : D.V) :
    (moduleAmp M D φ T).val (moduleTmul M D φ x y) = moduleTmul M D φ (T.val x) y :=
  (P).mapCLM_embed (moduleAmpAlg M D) (moduleAmpAlg_adjoint M D φ) T (x ⊗ₜ y)

end Bost.KK.External
