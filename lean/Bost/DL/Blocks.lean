import Bost.DL.Components

/-! # Additivity of the orbit coefficients -/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

namespace Diagram
open Classical

variable (D : Diagram G ι)

abbrev Blocks (𝕜 : Type) [RCLike 𝕜] :=
  ∀ a : D.Orbits, Matrix (D.Fiber a) (D.Fiber a) (Ell1 G 𝕜)

def restrict (p : Matrix ι ι (Ell1 G 𝕜)) : D.Blocks 𝕜 :=
  fun _ => p.submatrix Subtype.val Subtype.val

def join (p : D.Blocks 𝕜) : Matrix ι ι (Ell1 G 𝕜) :=
  (Matrix.blockDiagonal' p).submatrix (Equiv.sigmaFiberEquiv D.orb).symm
    (Equiv.sigmaFiberEquiv D.orb).symm

omit [Fintype ι] in
theorem join_apply (p : D.Blocks 𝕜) (a : D.Orbits) (i j : D.Fiber a) :
    D.join p i.1 j.1 = p a i j := by
  have he : ∀ i : D.Fiber a, (Equiv.sigmaFiberEquiv D.orb).symm i.1 = ⟨a,i⟩ :=
    fun i => (Equiv.sigmaFiberEquiv D.orb).symm_apply_eq.mpr rfl
  rw [join, Matrix.submatrix_apply,he,he,Matrix.blockDiagonal'_apply_eq]

omit [Fintype ι] in
theorem join_ne (p : D.Blocks 𝕜) (i j : ι) (h : D.orb i ≠ D.orb j) :
    D.join p i j = 0 :=
  Matrix.blockDiagonal'_apply_ne p ⟨i,rfl⟩ ⟨j,rfl⟩ h

omit [Fintype ι] in
@[simp] theorem restrict_join (p : D.Blocks 𝕜) : D.restrict (D.join p) = p :=
  funext fun a => Matrix.ext fun i j => D.join_apply p a i j

def Controlled (p : Matrix ι ι (Ell1 G 𝕜)) :=
  ∀ i j g, p i j g ≠ 0 → (i,g,j) ∈ D.arrows

omit [Fintype ι] in
theorem join_restrict {p : Matrix ι ι (Ell1 G 𝕜)} (h : D.Controlled p) :
    D.join (D.restrict p) = p := by
  apply Matrix.ext
  intro i j
  by_cases hij : D.orb i = D.orb j
  · exact D.join_apply _ _ ⟨i,rfl⟩ ⟨j,hij.symm⟩
  rw [D.join_ne _ _ _ hij]
  symm
  apply Ell1.ext
  intro g
  exact by_contra fun hn => hij ((D.orb_eq i j).mpr ⟨g,h i j g hn⟩)

omit [Fintype ι] in
theorem controlled_join (p : D.Blocks 𝕜)
    (h : ∀ a, (D.part a).Controlled (p a)) : D.Controlled (D.join p) := by
  intro i j g he
  by_cases hij : D.orb i = D.orb j
  · have hv := D.join_apply p (D.orb i) ⟨i,rfl⟩ ⟨j,hij.symm⟩
    change D.join p i j = _ at hv
    rw [hv] at he
    exact h _ _ _ _ he
  rw [D.join_ne _ _ _ hij] at he
  exact (he rfl).elim

theorem join_mul (p q : D.Blocks 𝕜) :
    D.join p * D.join q = D.join (fun a => p a * q a) := by
  unfold join
  rw [Matrix.submatrix_mul_equiv, Matrix.blockDiagonal'_mul]

theorem restrict_idem {p : Matrix ι ι (Ell1 G 𝕜)} (h : D.Controlled p) (hp : p*p = p)
    (a : D.Orbits) : D.restrict p a * D.restrict p a = D.restrict p a := by
  have he := D.join_mul (D.restrict p) (D.restrict p)
  rw [D.join_restrict h,hp] at he
  exact (congrFun ((D.restrict_join _).symm.trans (congrArg D.restrict he.symm)) a)


theorem ctr₁ (p : Coeff 𝕜 D) : D.Controlled p.1.1.1 :=
  fun i j g h => p.2 (a := (i,g,j)) (Or.inl h)
theorem ctr₂ (p : Coeff 𝕜 D) : D.Controlled p.1.1.2 :=
  fun i j g h => p.2 (a := (i,g,j)) (Or.inr h)

def splitCoeff : Coeff 𝕜 D ≃ (∀ a : D.Orbits, Coeff 𝕜 (D.part a)) where
  toFun p a :=
    ⟨⟨(D.restrict p.1.1.1 a,D.restrict p.1.1.2 a),
       D.restrict_idem (D.ctr₁ p) p.1.2.1 a,D.restrict_idem (D.ctr₂ p) p.1.2.2 a⟩,by
       rintro ⟨i,g,j⟩ (h|h)
       · exact D.ctr₁ p i j g h
       · exact D.ctr₂ p i j g h⟩
  invFun p := ⟨⟨(D.join (fun a => (p a).1.1.1),D.join (fun a => (p a).1.1.2)),
      by rw [D.join_mul]; exact congrArg D.join (funext fun a => (p a).1.2.1),
      by rw [D.join_mul]; exact congrArg D.join (funext fun a => (p a).1.2.2)⟩,by
      rintro ⟨i,g,j⟩ (h|h)
      · exact D.controlled_join _ (fun a => (D.part a).ctr₁ (p a)) i j g h
      · exact D.controlled_join _ (fun a => (D.part a).ctr₂ (p a)) i j g h⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext
    (D.join_restrict (D.ctr₁ p)) (D.join_restrict (D.ctr₂ p))))
  right_inv p := funext fun a => Subtype.ext (Subtype.ext (Prod.ext
    (congrFun (D.restrict_join (fun a => (p a).1.1.1)) a)
    (congrFun (D.restrict_join (fun a => (p a).1.1.2)) a)))

omit [Fintype ι] in
theorem continuous_join : Continuous (D.join (𝕜 := 𝕜)) := by
  apply continuous_matrix
  intro i j
  by_cases h : D.orb i = D.orb j
  · have he : ∀ p : D.Blocks 𝕜, D.join p i j = p (D.orb i) ⟨i,rfl⟩ ⟨j,h.symm⟩ :=
      fun p => D.join_apply p (D.orb i) ⟨i,rfl⟩ ⟨j,h.symm⟩
    simp only [he]
    fun_prop
  simp only [D.join_ne _ i j h,continuous_const]

def coeffHomeo : Coeff 𝕜 D ≃ₜ (∀ a : D.Orbits, Coeff 𝕜 (D.part a)) where
  toEquiv := D.splitCoeff
  continuous_toFun := by
    apply continuous_pi
    intro a
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply continuous_matrix <;> intro i j <;>
      simp only [restrict,Matrix.submatrix_apply] <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply D.continuous_join.comp <;> fun_prop

def weightHomeo : Weight X D ≃ₜ (∀ a : D.Orbits, Weight X (D.part a)) where
  toEquiv := D.splitWeight
  continuous_toFun := by
    apply continuous_pi
    intro a
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply i.1).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (⟨i,rfl⟩ : D.Fiber (D.orb i))).comp
      (continuous_subtype_val.comp (continuous_apply (D.orb i)))

end Diagram
end Bost.DL
