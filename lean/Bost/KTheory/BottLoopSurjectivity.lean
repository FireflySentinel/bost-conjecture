module

public import Bost.KTheory.BottLoopDifference

@[expose] public noncomputable section
open Matrix Bost.TopK Bost.Spec Bost.KTheory.Toeplitz
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]
local notation "Z" => (N→I)×I
local notation "M" => Matrix ι ι R

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

def bottLoopPad (n : ℕ) (u : Mˣ) :
    (Matrix (((ι⊕Fin n)⊕(ι⊕Fin n))⊕((ι⊕Fin n)⊕(ι⊕Fin n)))
      (((ι⊕Fin n)⊕(ι⊕Fin n))⊕((ι⊕Fin n)⊕(ι⊕Fin n))) R)ˣ :=
  padLoopUnit ((ι⊕Fin n)⊕(ι⊕Fin n)) (padLoopUnit (ι⊕Fin n) (padLoopUnit (Fin n) u))

omit [NormedAlgebra ℂ R] in
theorem continuous_bottLoopPad (n : ℕ) : Continuous (bottLoopPad (R := R) (ι:=ι) n) :=
  continuous_padLoopUnit.comp (continuous_padLoopUnit.comp continuous_padLoopUnit)

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem bottLoopPad_one (n : ℕ) : bottLoopPad (R := R) (ι:=ι) n 1=1 := by
  simp [bottLoopPad,padLoopUnit_one]

omit [Fintype N] in
theorem bott_loop_surjective (g : C(Z,Mˣ))
    (hS : ∀ x t,x∈Cube.boundary N ∨ t=0 ∨ t=1 → g (x,t)=1) :
    ∃ (n : ℕ) (q : Cubes R (ι⊕Fin n) N),
      ∃ J : C(I×Z,(Matrix (((ι⊕Fin n)⊕(ι⊕Fin n))⊕((ι⊕Fin n)⊕(ι⊕Fin n)))
        (((ι⊕Fin n)⊕(ι⊕Fin n))⊕((ι⊕Fin n)⊕(ι⊕Fin n))) R)ˣ),
      (∀ x t,J (0,x,t)=bottLoopPad n (g (x,t))) ∧
      (∀ x t,J (1,x,t)=clutchDiagUnit (projectionLoopUnit (q x) (cubeCircle t)*
        (projectionLoopUnit (reference R (ι⊕Fin n)) (cubeCircle t))⁻¹) 1) ∧
      (∀ x t,x∈Cube.boundary N ∨ t=0 ∨ t=1 → ∀ s,J (s,x,t)=1) := by
  let X := (N→I)⊕Unit
  let F : C(X×I,Mˣ) := ⟨fun w=>Sum.elim g (fun _ : Unit×I=>1) (Homeomorph.sumProdDistrib w),by
    have h : Continuous (Sum.elim (fun z : Z=>g z) (fun _ : Unit×I=>(1:Mˣ))) := continuous_sum_dom.mpr ⟨g.continuous,continuous_const⟩
    exact h.comp Homeomorph.sumProdDistrib.continuous⟩
  have hF0 (x : X) : F (x,0)=1 := by
    rcases x with x|u
    · exact hS x 0 (Or.inr (Or.inl rfl))
    · rfl
  have hF1 (x : X) : F (x,1)=1 := by
    rcases x with x|u
    · exact hS x 1 (Or.inr (Or.inr rfl))
    · rfl
  have hFr (t : I) : F (.inr (),t)=1 := rfl
  obtain ⟨n,p,hp,H,hH0,hH1,hHb,hHr⟩ := interval_loop_monomial F (.inr ()) hF0 hF1 hFr
  let κ := ι⊕Fin n
  let D := (Matrix ((κ⊕κ)⊕(κ⊕κ)) ((κ⊕κ)⊕(κ⊕κ)) R)ˣ
  let p₀ := p (.inr ())
  have hpref (x : N→I) (hx : x∈Cube.boundary N) : p (.inl x)=p₀ :=
    (hHr (.inl x) (fun t=>hS x t (Or.inl hx))).1
  obtain ⟨q,B,hB0,hB1,hBS⟩ := difference_loop_surjective (fun x=>p (.inl x)) p₀ (hp.comp continuous_inl) hpref
  let A : C(I×Z,D) := ⟨fun w=>padLoopUnit (κ⊕κ) (padLoopUnit κ (H (w.1,.inl w.2.1,w.2.2))),
    continuous_padLoopUnit.comp (continuous_padLoopUnit.comp (H.continuous.comp (continuous_fst.prodMk ((continuous_inl.comp continuous_snd.fst).prodMk continuous_snd.snd))))⟩
  have hA0 (x t) : A (0,x,t)=bottLoopPad n (g (x,t)) := by
    change padLoopUnit (κ⊕κ) (padLoopUnit κ (H (0,.inl x,t)))=_
    rw [hH0]; rfl
  have hA1 (x t) : A (1,x,t)=padLoopUnit (κ⊕κ) (padLoopUnit κ
      (matrixMonomial (p (.inl x)) (exponentialCircleUnit t)*(matrixMonomial p₀ (exponentialCircleUnit t))⁻¹)) := by
    change padLoopUnit (κ⊕κ) (padLoopUnit κ (H (1,.inl x,t)))=_
    rw [hH1]
  let S : Set Z := {z| z.1∈Cube.boundary N ∨ z.2=0 ∨ z.2=1}
  have hAS (z : Z) (hz : z∈S) (s : I) : A (s,z)=1 := by
    change padLoopUnit (κ⊕κ) (padLoopUnit κ (H (s,.inl z.1,z.2)))=1
    rcases hz with hz|hz|hz
    · rw [(hHr (.inl z.1) (fun t=>hS z.1 t (Or.inl hz))).2 s z.2,padLoopUnit_one,padLoopUnit_one]
    · rw [hz,(hHb s (.inl z.1)).1,padLoopUnit_one,padLoopUnit_one]
    · rw [hz,(hHb s (.inl z.1)).2,padLoopUnit_one,padLoopUnit_one]
  obtain ⟨J,hJ0,hJ1,hJside⟩ := relative_loop_concat A B
    (fun z=>(hA1 z.1 z.2).trans (hB0 z.1 z.2).symm) hAS (fun z hz s=>hBS z.1 z.2 hz s)
  exact ⟨n,q,J,fun x t=>(hJ0 (x,t)).trans (hA0 x t),
    fun x t=>(hJ1 (x,t)).trans (hB1 x t),fun x t h s=>hJside (x,t) h s⟩

end Bost.KTheory
