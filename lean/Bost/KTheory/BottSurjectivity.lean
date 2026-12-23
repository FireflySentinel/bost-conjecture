module

public import Bost.KTheory.CubeTransportPadding
public import Bost.KTheory.BottLoopSurjectivity
public import Bost.TopK.Sized

@[expose] public noncomputable section
open Matrix Bost.TopK Bost.Spec Bost.Telescope Bost.KTheory.Toeplitz GenLoop
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {ι κ N : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype N]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

omit [NormedAlgebra ℂ R] [CompleteSpace R] [Fintype N] in
theorem expands_inCoords (p : Cubes R ι N) (e : ι≃κ) : Cubes.Expands p (Cubes.inCoords e p) := by
  refine ⟨(Equiv.sumEmpty ι Empty).trans e,?_⟩
  unfold Cubes.place
  rw [← Cubes.inCoords_trans,show Cubes.inCoords (Equiv.sumEmpty ι Empty) (Cubes.right Empty p)=p from Cubes.place_empty p]

theorem complex_cube_bott_surjective (p : Cubes R ι (N⊕B ℂ)) :
    ∃ (n m : ℕ) (q : Cubes R (ι⊕Fin n) N) (r s : Cubes R (Fin m) (N⊕B ℂ)),
      Cubes.Expands p r ∧ Cubes.Expands (Cubes.susp (𝕜:=ℂ) q) s ∧ Homotopic r s := by
  obtain ⟨T⟩ := CubeTransport.exists_ofCube p
  obtain ⟨n,q,J,hJ0,hJ1,hJS⟩ := bott_loop_surjective T.topLoop T.topLoop_side
  let K := ι⊕Fin n
  let L := (K⊕K)⊕(K⊕K)
  let p₁ := Cubes.right (Fin n) p
  let p₂ := Cubes.right K p₁
  let p₃ := Cubes.right (K⊕K) p₂
  let T₁ : CubeTransport p₁ := T.right (Fin n)
  let T₂ : CubeTransport p₂ := T₁.right K
  let T₃ : CubeTransport p₃ := T₂.right (K⊕K)
  let q₁ := Cubes.inCoords (clutchIndices K) (Cubes.susp (𝕜:=ℂ) q)
  obtain ⟨Q,hQ⟩ := CubeTransport.exists_bott q
  have hJ₀ (z : (N→I)×I) : J (0,z)=T₃.topLoop z := by
    rw [hJ0]
    change bottLoopPad n (T.topLoop z)=(T₂.right (K⊕K)).topLoop z
    rw [CubeTransport.right_topLoop]
    change bottLoopPad n (T.topLoop z)=padLoopUnit (K⊕K) ((T₁.right K).topLoop z)
    rw [CubeTransport.right_topLoop]
    change bottLoopPad n (T.topLoop z)=padLoopUnit (K⊕K) (padLoopUnit K ((T.right (Fin n)).topLoop z))
    rw [CubeTransport.right_topLoop]
    rfl
  have hJ₁ (z : (N→I)×I) : J (1,z)=Q.topLoop z := (hJ1 z.1 z.2).trans (hQ z.1 z.2).symm
  have hH : Homotopic (Cubes.right (L⊕L) p₃) (Cubes.right (L⊕L) q₁) :=
    CubeTransport.homotopic_of_topLoop Q T₃ J hJ₀ hJ₁ hJS
  let e := Fintype.equivFin (L⊕(L⊕L))
  let r := Cubes.inCoords e (Cubes.right (L⊕L) p₃)
  let s := Cubes.inCoords e (Cubes.right (L⊕L) q₁)
  have hp₁ : Cubes.Expands p p₁ := Cubes.Expands.right_block p
  have hp₂ : Cubes.Expands p₁ p₂ := Cubes.Expands.right_block p₁
  have hp₃ : Cubes.Expands p₂ p₃ := Cubes.Expands.right_block p₂
  have hpr : Cubes.Expands p₃ r := (Cubes.Expands.right_block p₃).trans (expands_inCoords _ e)
  have hq₁ : Cubes.Expands (Cubes.susp (𝕜:=ℂ) q) q₁ := expands_inCoords _ _
  have hqs : Cubes.Expands q₁ s := (Cubes.Expands.right_block q₁).trans (expands_inCoords _ e)
  exact ⟨n,_,q,r,s,hp₁.trans (hp₂.trans (hp₃.trans hpr)),hq₁.trans hqs,Cubes.inCoords_hom e hH⟩

section ClassAt

local instance bottSurjectivityD : NeZero (BottData.d ℂ) := ⟨by change (1 : ℕ) ≠ 0; decide⟩
local instance bottSurjectivityC : NeZero (BottData.c ℂ) := ⟨by change (1 : ℕ) ≠ 0; decide⟩

omit [Fintype κ] [DecidableEq κ] [Fintype N] in
private theorem complex_classAt_axisZero (a : ℕ) (p : Cubes R ι (axis ℂ 0 (a+1))) :
    ∃ (m : ℕ) (q : Cubes R (Fin m) (axis ℂ 0 0)),
      classAt (𝕜 := ℂ) (j := 0) a p = classAt (𝕜 := ℂ) (j := 0) 0 (Cubes.susp q) := by
  induction a generalizing ι with
  | zero =>
    obtain ⟨n,m,q,r,s,hpr,hqs,hrs⟩ := complex_cube_bott_surjective p
    let e := Fintype.equivFin (ι ⊕ Fin n)
    refine ⟨_,Cubes.inCoords e q,?_⟩
    rw [Cubes.susp_inCoords]
    exact (classAt_expand (𝕜 := ℂ) (j := 0) 0 hpr).trans ((classAt_hom (𝕜 := ℂ) (j := 0) 0 hrs).trans
      ((classAt_expand (𝕜 := ℂ) (j := 0) 0 hqs).symm.trans
        (classAt_expand (𝕜 := ℂ) (j := 0) 0 (expands_inCoords _ (nextEquiv ℂ e)))))
  | succ a ih =>
    obtain ⟨n,m,q,r,s,hpr,hqs,hrs⟩ := complex_cube_bott_surjective p
    obtain ⟨l,d,hd⟩ := ih q
    refine ⟨l,d,?_⟩
    exact (classAt_expand (𝕜 := ℂ) (j := 0) (a+1) hpr).trans ((classAt_hom (𝕜 := ℂ) (j := 0) (a+1) hrs).trans
      ((classAt_expand (𝕜 := ℂ) (j := 0) (a+1) hqs).symm.trans ((classAt_susp (𝕜 := ℂ) (j := 0) a q).trans hd)))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype N] in
theorem complex_KZero_axisZero (x : K ℂ R 0) :
    ∃ (m : ℕ) (q : Cubes R (Fin m) (axis ℂ 0 0)),
      x = classAt (𝕜 := ℂ) (j := 0) 0 (Cubes.susp q) := by
  obtain ⟨a,p,rfl⟩ := exists_family x
  rw [← classAt_family a p]
  exact complex_classAt_axisZero a p

end ClassAt

end Bost.KTheory
