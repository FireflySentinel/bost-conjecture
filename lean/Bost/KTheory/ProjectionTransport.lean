module

public import Bost.KTheory.ProjectionComparison

@[expose] public noncomputable section
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop Bost.Analytic
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory

variable {R : Type*} [NormedRing R] [CompleteSpace R]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Type}
local notation "M" => Matrix (ι⊕ι) (ι⊕ι) R
local notation "E" => base ι R
local notation "Z" => (N→I)×I

set_option backward.isDefEq.respectTransparency false

abbrev clutchCubeInv (x : (N⊕B ℂ)→I) : I×Z :=
  (unitInterval.symm (x (.inr (.inr ()))),fun i=>x (.inl i),x (.inr (.inl 0)))

theorem continuous_clutchCubeInv : Continuous (clutchCubeInv (N:=N)) :=
  (unitInterval.continuous_symm.comp (continuous_apply (Sum.inr (Sum.inr ()) : N⊕B ℂ))).prodMk
    ((continuous_pi fun i : N=>continuous_apply (Sum.inl i : N⊕B ℂ)).prodMk (continuous_apply (Sum.inr (Sum.inl 0) : N⊕B ℂ)))

theorem clutchCube_inv (x : (N⊕B ℂ)→I) : clutchCube (clutchCubeInv x).1 (clutchCubeInv x).2=x := by
  funext i
  rcases i with i|(i|i)
  · rfl
  · fin_cases i; rfl
  · cases i; exact unitInterval.symm_symm _

theorem clutchCube_boundary {x : N→I} {s t : I}
    (h : x∈Cube.boundary N ∨ t=0 ∨ t=1 ∨ s=0 ∨ s=1) : clutchCube s (x,t)∈Cube.boundary (N⊕B ℂ) := by
  rcases h with h|h|h|h|h
  · obtain ⟨i,hi⟩ := h; exact ⟨.inl i,hi⟩
  · exact ⟨.inr (.inl 0),Or.inl h⟩
  · exact ⟨.inr (.inl 0),Or.inr h⟩
  · exact ⟨.inr (.inr ()),Or.inr (by rw [h]; exact unitInterval.symm_zero)⟩
  · exact ⟨.inr (.inr ()),Or.inl (by rw [h]; exact unitInterval.symm_one)⟩

theorem clutchCubeInv_boundary {w : (N⊕B ℂ)→I} (hw : w∈Cube.boundary (N⊕B ℂ)) :
    (clutchCubeInv w).2.1∈Cube.boundary N ∨ (clutchCubeInv w).2.2=0 ∨ (clutchCubeInv w).2.2=1 ∨
    (clutchCubeInv w).1=0 ∨ (clutchCubeInv w).1=1 := by
  obtain ⟨i,hi⟩ := hw
  rcases i with i|(i|i)
  · exact Or.inl ⟨i,hi⟩
  · fin_cases i
    exact Or.inr (hi.imp_right Or.inl)
  · cases i
    rcases hi with h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by change unitInterval.symm (w (.inr (.inr ())))=1; rw [h]; exact unitInterval.symm_zero))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by change unitInterval.symm (w (.inr (.inr ())))=0; rw [h]; exact unitInterval.symm_one))))

structure CubeTransport (p : Cubes R ι (N⊕B ℂ)) where
  u : C(I×Z,Mˣ)
  zero : ∀ z,u (0,z)=1
  intertwine : ∀ w,(u w).val*E=(p (clutchCube w.1 w.2)).val*(u w).val
  side : ∀ x t,x∈Cube.boundary N ∨ t=0 ∨ t=1 → ∀ s,u (s,x,t)=1

namespace CubeTransport

variable {p q : Cubes R ι (N⊕B ℂ)}

omit [CompleteSpace R] in
theorem top_comm (T : CubeTransport p) (z : Z) : (T.u (1,z)).val*E=E*(T.u (1,z)).val := by
  rw [T.intertwine]
  have he : p (clutchCube 1 z)=reference R ι := p.property _ (clutchCube_boundary (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rw [he]; rfl

def topLoop (T : CubeTransport p) : C(Z,(Matrix ι ι R)ˣ) :=
  ⟨fun z=>upperUnit (T.u (1,z)) (T.top_comm z),continuous_upperUnit _
    (T.u.continuous.comp (continuous_const.prodMk continuous_id)) T.top_comm⟩

theorem topLoop_side (T : CubeTransport p) (x : N→I) (t : I)
    (h : x∈Cube.boundary N ∨ t=0 ∨ t=1) : T.topLoop (x,t)=1 := by
  change upperUnit (T.u (1,x,t)) (T.top_comm (x,t))=1
  have he : T.u (1,x,t)=1 := T.side x t h 1
  have hOne : (1:Mˣ).val*E=E*(1:Mˣ).val := by simp
  exact (upperUnit_ext (T.top_comm (x,t)) hOne he).trans (upperUnit_one hOne)

theorem exists_ofCube (p : Cubes R ι (N⊕B ℂ)) [Fintype N] : Nonempty (CubeTransport p) := by
  let F : C(I×Z,M) := ⟨fun w=>(p (clutchCube w.1 w.2)).val,p.val.continuous.subtype_val.comp continuous_clutchCube⟩
  have hF (w) : F w*F w=F w := (p _).property
  have hb : ∀ z,F (0,z)=E := by
    intro z
    have he : p (clutchCube 0 z)=reference R ι := p.property _ (clutchCube_boundary (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    exact congrArg Subtype.val he
  obtain ⟨U,h0,hU,hc⟩ := exists_idempotent_transport F hF
  refine ⟨⟨U,h0,?_,?_⟩⟩
  · intro w
    rw [← hb w.2]
    exact hU w
  · intro x t h s
    exact hc (x,t) (fun r=>by
      change F (r,(x,t))=F (0,(x,t))
      rw [hb (x,t)]
      have he : p (clutchCube r (x,t))=reference R ι := p.property _ (clutchCube_boundary (h.imp_right fun h=>h.imp_right Or.inl))
      exact congrArg Subtype.val he) s

omit [CompleteSpace R] in
theorem top_fixed_of_equal {u v : Mˣ} (hu : u.val*E=E*u.val) (hv : v.val*E=E*v.val)
    (he : upperUnit u hu=upperUnit v hv) : (u*v⁻¹).val*E=E ∧ E*(u*v⁻¹).val=E := by
  have hc : (u*v⁻¹).val*E=E*(u*v⁻¹).val := by
    change u.val*v⁻¹.val*E=E*(u.val*v⁻¹.val)
    rw [mul_assoc,inverse_commutes v hv,← mul_assoc,hu,mul_assoc]
  have hupper : (u*v⁻¹).val.toBlocks₁₁=1 := by
    change (u.val*v⁻¹.val).toBlocks₁₁=1
    rw [upperProduct hu (inverse_commutes v hv)]
    change (upperUnit u hu).val*(upperUnit v hv)⁻¹.val=1
    rw [he,Units.mul_inv]
  have he' : (u*v⁻¹).val * E=E := by
    let W := (u*v⁻¹).val
    have hcW : W*E=E*W := hc
    have hmat : fromBlocks W.toBlocks₁₁ 0 W.toBlocks₂₁ 0=fromBlocks W.toBlocks₁₁ W.toBlocks₁₂ 0 0 := by
      conv at hcW => lhs; rw [← fromBlocks_toBlocks W]
      conv at hcW => rhs; rw [← fromBlocks_toBlocks W]
      simpa [base,fromBlocks_multiply] using hcW
    have hz : W.toBlocks₂₁=0 := congrArg toBlocks₂₁ hmat
    change W*E=E
    rw [← fromBlocks_toBlocks W]
    simp [base,fromBlocks_multiply,hz]
    exact hupper
  exact ⟨he',hc.symm.trans he'⟩

theorem homotopic_of_topLoop [NormedAlgebra ℂ R] (P : CubeTransport p) (Q : CubeTransport q)
    (J : C(I×Z,(Matrix ι ι R)ˣ)) (hJ0 : ∀ z,J (0,z)=Q.topLoop z) (hJ1 : ∀ z,J (1,z)=P.topLoop z)
    (hJside : ∀ x t,x∈Cube.boundary N ∨ t=0 ∨ t=1 → ∀ s,J (s,x,t)=1) :
    GenLoop.Homotopic (Cubes.right (ι⊕ι) q) (Cubes.right (ι⊕ι) p) := by
  let D (w : I×Z) : Mˣ := clutchDiagUnit ((Q.topLoop w.2)⁻¹*J w) 1
  have hD : Continuous D := continuous_diagUnit.comp ((((Q.topLoop.continuous.comp continuous_snd).inv.mul J.continuous)).prodMk continuous_const)
  let V (w : I×Z) := Q.u w*D w
  have hV : Continuous V := Q.u.continuous.mul hD
  have hDcomm (w) : (D w).val*E=E*(D w).val := by
    change (fromBlocks _ 0 0 (1:Matrix ι ι R))*E=E*(fromBlocks _ 0 0 1)
    simp [base,fromBlocks_multiply]
  have hVi (w) : (V w).val*E=(q (clutchCube w.1 w.2)).val*(V w).val := by
    change (Q.u w).val*(D w).val*E=_
    rw [mul_assoc,hDcomm,← mul_assoc,Q.intertwine,mul_assoc]
    rfl
  have hV0 (z) : V (0,z)=1 := by
    change Q.u (0,z)*clutchDiagUnit ((Q.topLoop z)⁻¹*J (0,z)) 1=1
    rw [Q.zero,hJ0,inv_mul_cancel,one_mul]; apply Units.ext; exact fromBlocks_one
  have hVs (x t) (h : x∈Cube.boundary N ∨ t=0 ∨ t=1) (s) : V (s,x,t)=1 := by
    change Q.u (s,x,t)*clutchDiagUnit ((Q.topLoop (x,t))⁻¹*J (s,x,t)) 1=1
    rw [Q.side x t h,Q.topLoop_side x t h,hJside x t h,inv_one,mul_one,one_mul]
    apply Units.ext; exact fromBlocks_one
  have hVcomm (z : Z) : (V (1,z)).val*E=E*(V (1,z)).val := by
    rw [hVi]
    have he : q (clutchCube 1 z)=reference R ι := q.property _ (clutchCube_boundary (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    rw [he]; rfl
  have hVtop (z : Z) : upperUnit (V (1,z)) (hVcomm z)=P.topLoop z := by
    apply Units.ext
    change ((Q.u (1,z)).val*(D (1,z)).val).toBlocks₁₁=(P.topLoop z).val
    rw [upperProduct (Q.top_comm z) (hDcomm (1,z))]
    change (Q.topLoop z).val*((Q.topLoop z)⁻¹*J (1,z)).val= _
    rw [← Units.val_mul,mul_inv_cancel_left,hJ1]
  let F (w : I×Z) := P.u w*(V w)⁻¹
  have hF : Continuous F := P.u.continuous.mul hV.inv
  have hFi (w : I×Z) : (F w).val*(q (clutchCube w.1 w.2)).val=(p (clutchCube w.1 w.2)).val*(F w).val := by
    change (P.u w).val*(V w)⁻¹.val*(q (clutchCube w.1 w.2)).val=_
    have he : (V w)⁻¹.val*(q (clutchCube w.1 w.2)).val=E*(V w)⁻¹.val := by
      have h := congrArg (fun a : M=>(V w)⁻¹.val*a*(V w)⁻¹.val) (hVi w)
      simpa [mul_assoc] using h.symm
    rw [mul_assoc,he,← mul_assoc,P.intertwine,mul_assoc]
    rfl
  let C : C(((N⊕B ℂ)→I),Mˣ) := ⟨fun x=>F (clutchCubeInv x),hF.comp continuous_clutchCubeInv⟩
  have hCi (x) : (C x).val*(q x).val=(p x).val*(C x).val := by
    change (F (clutchCubeInv x)).val*(q x).val=(p x).val*(F (clutchCubeInv x)).val
    have h := hFi (clutchCubeInv x)
    rw [clutchCube_inv x] at h
    exact h
  refine homotopic_right_of_conjugacy p q C hCi ?_
  intro x hx
  let w := clutchCubeInv x
  rcases clutchCubeInv_boundary hx with h|h|h|h|h
  · have he : F w=1 := by change P.u w*(V w)⁻¹=1; rw [P.side w.2.1 w.2.2 (Or.inl h),hVs _ _ (Or.inl h),inv_one,mul_one]
    change (F w).val*E=E ∧ E*(F w).val=E
    simp [he]
  · have he : F w=1 := by change P.u w*(V w)⁻¹=1; rw [P.side w.2.1 w.2.2 (Or.inr (Or.inl h)),hVs _ _ (Or.inr (Or.inl h)),inv_one,mul_one]
    change (F w).val*E=E ∧ E*(F w).val=E; simp [he]
  · have he : F w=1 := by change P.u w*(V w)⁻¹=1; rw [P.side w.2.1 w.2.2 (Or.inr (Or.inr h)),hVs _ _ (Or.inr (Or.inr h)),inv_one,mul_one]
    change (F w).val*E=E ∧ E*(F w).val=E; simp [he]
  · have he : F w=1 := by change P.u (w.1,w.2)*(V (w.1,w.2))⁻¹=1; rw [show w.1=0 from h,P.zero,hV0,inv_one,mul_one]
    change (F w).val*E=E ∧ E*(F w).val=E; simp [he]
  · change (F (w.1,w.2)).val*E=E ∧ E*(F (w.1,w.2)).val=E
    rw [show w.1=1 from h]
    exact top_fixed_of_equal (P.top_comm w.2) (hVcomm w.2) (hVtop w.2).symm

end CubeTransport
end Bost.KTheory
