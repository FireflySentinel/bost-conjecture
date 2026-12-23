module

public import Bost.KTheory.LoopPadding
public import Bost.KTheory.AffineLoopHomotopy

@[expose] public noncomputable section
open Matrix Bost.KTheory Bost.Spec
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory.Toeplitz

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {X : Type*} [TopologicalSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]


abbrev loopTimeScalar (s : I) : ℂ := ((s:ℝ):ℂ)

theorem continuous_loopTimeScalar : Continuous loopTimeScalar :=
  Complex.continuous_ofReal.comp continuous_subtype_val

theorem polynomialLoop_linearize (d : ℕ)
    (a : Fin (d+2) → X → Matrix ι ι R) (ha : ∀ i, Continuous (a i))
    (g : C(X×LoopCircle,(Matrix ι ι R)ˣ))
    (hg : ∀ x t, (g (x,t)).val=polynomialEval (fun i=>a i x) (circleScalar t)) :
    ∃ (n : ℕ) (U V : X → Matrix (ι⊕Fin n) (ι⊕Fin n) R), Continuous U ∧ Continuous V ∧
      ∃ H : C(I×(X×LoopCircle),(Matrix (ι⊕Fin n) (ι⊕Fin n) R)ˣ),
        (∀ x t, H (0,x,t)=padLoopUnit (Fin n) (g (x,t))) ∧
        (∀ x t, (H (1,x,t)).val=U x+circleScalar t•V x) ∧
        (∀ x y, (∀ i, a i x=a i y) → U x=U y ∧ V x=V y ∧ ∀ s t, H (s,x,t)=H (s,y,t)) := by
  induction d generalizing ι with
  | zero =>
    let U (x : X) := fromBlocks (a 0 x) 0 0 (1 : Matrix (Fin 0) (Fin 0) R)
    let V (x : X) := fromBlocks (a 1 x) 0 0 (0 : Matrix (Fin 0) (Fin 0) R)
    let H : C(I×(X×LoopCircle),(Matrix (ι⊕Fin 0) (ι⊕Fin 0) R)ˣ) :=
      ⟨fun w => padLoopUnit (Fin 0) (g w.2),continuous_padLoopUnit.comp (g.continuous.comp continuous_snd)⟩
    refine ⟨0,U,V,(ha 0).matrix_fromBlocks continuous_const continuous_const continuous_const,
      (ha 1).matrix_fromBlocks continuous_const continuous_const continuous_const,H,fun _ _=>rfl,?_,?_⟩
    · intro x t
      change fromBlocks (g (x,t)).val 0 0 (1:Matrix (Fin 0) (Fin 0) R)=U x+circleScalar t•V x
      rw [hg]
      have he : polynomialEval (fun i : Fin 2=>a i x) (circleScalar t)=a 0 x+circleScalar t•a 1 x := by
        simp [polynomialEval,Fin.sum_univ_two]
      rw [he]
      ext (i|i) (j|j)
      · rfl
      · exact Fin.elim0 j
      · exact Fin.elim0 i
      · exact Fin.elim0 i
    · intro x y hxy
      have hge (t : LoopCircle) : g (x,t)=g (y,t) := by
        apply Units.ext
        rw [hg,hg]
        exact congrArg (fun b => polynomialEval b (circleScalar t)) (funext hxy)
      exact ⟨by dsimp [U]; rw [hxy],by dsimp [V]; rw [hxy],fun s t => congrArg (padLoopUnit (Fin 0)) (hge t)⟩
  | succ d ih =>
    let a' (i : Fin (d+2)) (x : X) := higmanCoeff (fun j=>a j x) i
    have ha' (i) : Continuous (a' i) := continuous_higmanCoeff ha i
    let H₀ : C(I×(X×LoopCircle),(Matrix (ι⊕ι) (ι⊕ι) R)ˣ) := ⟨fun w =>
      upperShearUnit (-(loopTimeScalar w.1 • (circleScalar w.2.2 • (1:Matrix ι ι R)))) *
        padLoopUnit ι (g w.2) *
        lowerShearUnit (loopTimeScalar w.1 • (circleScalar w.2.2^(d+1) • a (Fin.last (d+2)) w.2.1)), by
      have ht := continuous_loopTimeScalar.comp (continuous_fst : Continuous (fun w : I×(X×LoopCircle)=>w.1))
      have hz := continuous_circleScalar.comp (continuous_snd.snd : Continuous (fun w : I×(X×LoopCircle)=>w.2.2))
      exact ((continuous_upperShearUnit.comp ((ht.smul (hz.smul continuous_const)).neg)).mul
        (continuous_padLoopUnit.comp (g.continuous.comp continuous_snd))).mul
        (continuous_lowerShearUnit.comp (ht.smul ((hz.pow _).smul ((ha _).comp continuous_snd.fst))))⟩
    let g₁ : C(X×LoopCircle,(Matrix (ι⊕ι) (ι⊕ι) R)ˣ) := H₀.comp ⟨fun z=>(1,z),continuous_const.prodMk continuous_id⟩
    have hH₀ (x t) : H₀ (0,x,t)=padLoopUnit ι (g (x,t)) := by
      change upperShearUnit (-(loopTimeScalar 0 • (circleScalar t • (1:Matrix ι ι R)))) * _ *
        lowerShearUnit (loopTimeScalar 0 • (circleScalar t^(d+1) • a (Fin.last (d+2)) x))=_
      simp [loopTimeScalar,upperShearUnit_zero,lowerShearUnit_zero]
    have hg₁ (x t) : (g₁ (x,t)).val=polynomialEval (fun i=>a' i x) (circleScalar t) := by
      change (H₀ (1,x,t)).val=_
      change upper (-(loopTimeScalar 1 • (circleScalar t • (1:Matrix ι ι R)))) *
        fromBlocks (g (x,t)).val 0 0 1 * lower (loopTimeScalar 1 • (circleScalar t^(d+1) • a (Fin.last (d+2)) x))=_
      rw [show loopTimeScalar 1=1 by simp,one_smul,one_smul,hg]
      exact (higman_factor (fun j=>a j x) (circleScalar t)).symm
    obtain ⟨n,U,V,hU,hV,H,hH0,hH1,hrel⟩ := ih a' ha' g₁ hg₁
    let Z := X×LoopCircle
    let D := (Matrix ((ι⊕ι)⊕Fin n) ((ι⊕ι)⊕Fin n) R)ˣ
    let A₀ : C(Z,D) := ⟨fun z => padLoopUnit (Fin n) (padLoopUnit ι (g z)),
      continuous_padLoopUnit.comp (continuous_padLoopUnit.comp g.continuous)⟩
    let A₁ : C(Z,D) := ⟨fun z => padLoopUnit (Fin n) (g₁ z),continuous_padLoopUnit.comp g₁.continuous⟩
    let A₂ : C(Z,D) := H.comp ⟨fun z=>(1,z),continuous_const.prodMk continuous_id⟩
    let J₀ : A₀.Homotopy A₁ := ⟨⟨fun w => padLoopUnit (Fin n) (H₀ w),continuous_padLoopUnit.comp H₀.continuous⟩,
      fun z => congrArg (padLoopUnit (Fin n)) (hH₀ z.1 z.2),fun _=>rfl⟩
    let J₁ : A₁.Homotopy A₂ := ⟨H,fun z=>hH0 z.1 z.2,fun _=>rfl⟩
    let J := J₀.trans J₁
    let e := padAssocEquiv ι n
    let U' (x : X) := (U x).submatrix e.symm e.symm
    let V' (x : X) := (V x).submatrix e.symm e.symm
    let H' : C(I×Z,(Matrix (ι⊕Fin (Fintype.card ι+n)) (ι⊕Fin (Fintype.card ι+n)) R)ˣ) :=
      ⟨fun w=>reindexLoopUnit e (J w),continuous_reindexLoopUnit e |>.comp J.continuous⟩
    refine ⟨Fintype.card ι+n,U',V',hU.matrix_submatrix _ _,hV.matrix_submatrix _ _,H',?_,?_,?_⟩
    · intro x t
      change reindexLoopUnit e (J (0,(x,t)))=_
      rw [J.apply_zero]
      exact reindex_padAssoc (g (x,t)) n
    · intro x t
      change (reindexLoopUnit e (J (1,(x,t)))).val=_
      rw [J.apply_one,reindexLoopUnit_val]
      change (H (1,x,t)).val.submatrix e.symm e.symm=_
      rw [hH1]
      rfl
    · intro x y hxy
      have hxy' (i) : a' i x=a' i y := by dsimp [a']; rw [show (fun j=>a j x)=(fun j=>a j y) from funext hxy]
      obtain ⟨hUx,hVx,hHx⟩ := hrel x y hxy'
      have hge (t : LoopCircle) : g (x,t)=g (y,t) := by
        apply Units.ext
        rw [hg,hg]
        exact congrArg (fun b=>polynomialEval b (circleScalar t)) (funext hxy)
      have hHxe (s : I) (t : LoopCircle) : H₀ (s,x,t)=H₀ (s,y,t) := by
        change upperShearUnit (-(loopTimeScalar s • (circleScalar t • (1:Matrix ι ι R)))) *
          padLoopUnit ι (g (x,t)) * lowerShearUnit (loopTimeScalar s • (circleScalar t^(d+1) • a (Fin.last (d+2)) x)) =
          upperShearUnit (-(loopTimeScalar s • (circleScalar t • (1:Matrix ι ι R)))) *
          padLoopUnit ι (g (y,t)) * lowerShearUnit (loopTimeScalar s • (circleScalar t^(d+1) • a (Fin.last (d+2)) y))
        rw [hge t,hxy]
      refine ⟨by dsimp [U']; rw [hUx],by dsimp [V']; rw [hVx],?_⟩
      intro s t
      apply congrArg (reindexLoopUnit e)
      exact homotopy_trans_fiber_eq J₀ J₁
        (fun r=>congrArg (padLoopUnit (Fin n)) (hHxe r t)) (fun r=>hHx r t) s

end Bost.KTheory.Toeplitz
