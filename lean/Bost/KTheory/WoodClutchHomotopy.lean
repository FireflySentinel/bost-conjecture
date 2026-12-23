module

public import Bost.KTheory.WoodNormalized
public import Bost.KTheory.WoodClutchProjection
public import Bost.KTheory.WoodExtend

@[expose] public section
noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator Topology.Homotopy
open Bost.TopK Bost.Analytic GenLoop
open Bost.KTheory.WoodProjection Bost.KTheory.WoodScalarClutch Bost.KTheory.WoodTwistPaths
open Bost.KTheory.WoodNormalized Bost.KTheory.WoodClutchProjection Bost.KTheory.WoodExtend

namespace Bost.KTheory.WoodClutchHomotopy

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]


variable (qR : A →A[ℝ] ℝ) (qC : (Cplx A) →A[ℂ] ℂ)
variable (hinc : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (p : Proj A κ),
    onProj (𝕜:=ℝ) qR p=reference ℝ κ → onProj (𝕜:=ℂ) qC (onProj (𝕜:=ℝ) inclUnit p)=reference ℂ κ)
variable (hclutch : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (z t : I) (p : Proj (Cplx A) κ),
    onProj (𝕜:=ℂ) qC p=reference ℂ κ → onProj (𝕜:=ℂ) qC (clutchProj z t p)=reference ℂ (width κ))
variable (h : ∀ {κ M : Type} [Fintype κ] [DecidableEq κ] [Fintype M]
    (p : Cubes (Cplx A) κ M), IsNormalized (𝕜:=ℂ) qC p → StablyNull p)

private theorem extend_rel {Z Y : Type*} (L M R : I×Z→Y) (C : Y → Y → Prop) (s z : I) (x y : Z)
    (hL : C (L (leftParam s z,x)) (L (leftParam s z,y)))
    (hR : C (R (rightParam s z,x)) (R (rightParam s z,y)))
    (hM : C (M (middleParam s z,x)) (M (middleParam s z,y))) : C (extend L M R s z x) (extend L M R s z y) := by
  unfold extend
  split_ifs
  · exact hL
  · exact hR
  · exact hM

private theorem extend_induction {Z Y : Type*} (L M R : I×Z→Y) (C : Y → Prop) (s z : I) (x : Z)
    (hL : C (L (leftParam s z,x))) (hR : C (R (rightParam s z,x))) (hM : C (M (middleParam s z,x))) :
    C (extend L M R s z x) :=
  extend_rel L M R (fun a _ => C a) s z x x hL hR hM

omit [Fintype N] in
include hinc hclutch in
private theorem clutch_extension
    (p : Cubes A ι N) (hp : IsNormalized (𝕜:=ℝ) qR p)
    (R : I × (I × (N→I)) → Proj A (width ι)) (hRc : Continuous R)
    (hR₀ : ∀ t x, R (0,t,x)=realProjIncl (A:=A) (ι:=ι) t (p x))
    (hR₁ : ∀ t x, R (1,t,x)=reference A _)
    (hRend : ∀ s x, R (s,1,x)=R (s,0,x))
    (hRn : ∀ w, onProj (𝕜:=ℝ) qR (R w)=reference ℝ _)
    (hRb : ∀ s t x, x ∈ Cube.boundary N → R (s,t,x)=reference A _) :
    ∃ Q : I×(I×((N→I)×I)) → Proj (Cplx A) (width ι), Continuous Q ∧
      (∀ t x z,Q (0,t,(x,z))=clutchProj z t (onProj (𝕜:=ℝ) inclUnit (p x))) ∧
      (∀ s x z,Q (s,1,(x,z))=Q (s,0,(x,z))) ∧
      (∀ s t x z,x∈Cube.boundary N → Q (s,t,(x,z))=reference (Cplx A) _) ∧
      (∀ w,onProj (𝕜:=ℂ) qC (Q w)=reference ℂ _) ∧
      (∀ s t x z,z=0∨z=1 → onProj (𝕜:=ℝ) conjugateUnit (Q (s,t,(x,z)))=Q (s,t,(x,z))) ∧
      (∀ t x z,z=0∨z=1 → Q (1,t,(x,z))=reference (Cplx A) _) := by
  obtain ⟨L,hL⟩ : ∃ L : I×(I×(N→I)) → Proj (Cplx A) (width ι),
      ∀ w, L w = onProj (𝕜:=ℝ) inclUnit (R (w.1,fold w.2.1,w.2.2)) := ⟨_,fun _ => rfl⟩
  obtain ⟨M,hM⟩ : ∃ M : I×(I×(N→I)) → Proj (Cplx A) (width ι),
      ∀ w, M w = clutchProj w.1 w.2.1 (onProj (𝕜:=ℝ) inclUnit (p w.2.2)) := ⟨_,fun _ => rfl⟩
  obtain ⟨P,hP⟩ : ∃ P : I×(I×(N→I)) → Proj (Cplx A) (width ι),
      ∀ w, P w = onProj (𝕜:=ℝ) inclUnit (R w) := ⟨_,fun _ => rfl⟩
  have hLc : Continuous L := by
    rw [show L = fun w => inclProj (R (w.1,fold w.2.1,w.2.2)) from funext hL]
    exact (continuous_inclProj (A:=A) (ι:=width ι)).comp (hRc.comp
      (continuous_fst.prodMk ((continuous_fold.comp (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))))
  have hMc : Continuous M := by
    rw [show M = fun w => clutchProjIncl w.1 w.2.1 (p w.2.2) from funext hM]
    exact continuous_clutchProjIncl_of (A:=A) (ι:=ι) continuous_fst (continuous_fst.comp continuous_snd)
      (p.val.continuous.comp (continuous_snd.comp continuous_snd))
  have hPc : Continuous P := by
    rw [show P = fun w => inclProj (R w) from funext hP]
    exact (continuous_inclProj (A:=A) (ι:=width ι)).comp hRc
  have hL₀ (w : I×(N→I)) : L (0,w)=M (0,w) := by
    rw [hL,hM]
    dsimp only
    rw [hR₀,clutchProj_zzero]
    rfl
  have hP₀ (w : I×(N→I)) : P (0,w)=M (1,w) := by
    rw [hP,hM]
    dsimp only
    rw [show ((0,w) : I×(I×(N→I))) = (0,w.1,w.2) from rfl,hR₀,clutchProj_zone]
    rfl
  obtain ⟨Q,hQ⟩ : ∃ Q : I×(I×((N→I)×I)) → Proj (Cplx A) (width ι),
      ∀ s t x z, Q (s,t,(x,z)) = extend L M P s z (t,x) :=
    ⟨fun w => extend L M P w.1 w.2.2.2 (w.2.1,w.2.2.1),fun _ _ _ _ => rfl⟩
  have hQc : Continuous Q := by
    rw [show Q = fun w => extend L M P w.1 w.2.2.2 (w.2.1,w.2.2.1) from funext fun w => hQ w.1 w.2.1 w.2.2.1 w.2.2.2]
    exact (continuous_extend hLc hMc hPc hL₀ hP₀).comp
      (continuous_fst.prodMk ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
  have hQ₀ (t : I) (x : N→I) (z : I) : Q (0,t,(x,z))=clutchProj z t (onProj (𝕜:=ℝ) inclUnit (p x)) := by
    rw [hQ,extend_start hL₀ hP₀ z (t,x),hM]
  have hQleft (s t : I) (x : N→I) : Q (s,t,(x,0))=L (s,t,x) := by
    rw [hQ,extend_left L M P s (t,x)]
  have hQright (s t : I) (x : N→I) : Q (s,t,(x,1))=P (s,t,x) := by
    rw [hQ,extend_right L M P s (t,x)]
  have hQend (s : I) (x : N→I) (z : I) : Q (s,1,(x,z))=Q (s,0,(x,z)) := by
    rw [hQ,hQ]
    refine extend_rel L M P (fun a b => a = b) s z (1,x) (0,x) ?_ ?_ ?_
    · rw [hL,hL]
      dsimp only
      rw [fold_one,fold_zero]
    · rw [hP,hP,hRend]
    · rw [hM,hM]
      exact clutchProj_tone _ _
  have hQb (s t : I) (x : N→I) (z : I) (hx : x∈Cube.boundary N) : Q (s,t,(x,z))=reference (Cplx A) _ := by
    have hR (s' t' : I) : onProj (𝕜:=ℝ) inclUnit (R (s',t',x))=reference (Cplx A) (width ι) :=
      (congrArg (onProj (𝕜:=ℝ) inclUnit) (hRb s' t' x hx)).trans (onProj_ref (ι:=width ι) (inclUnit (A:=A)))
    rw [hQ]
    refine extend_induction L M P (fun a => a = reference (Cplx A) (width ι)) s z (t,x) ?_ ?_ ?_
    · rw [hL]
      exact hR _ _
    · rw [hP]
      exact hR _ _
    · have he : onProj (𝕜:=ℝ) inclUnit (p x)=reference (Cplx A) ι :=
        (congrArg (onProj (𝕜:=ℝ) inclUnit) (p.property x hx)).trans (onProj_ref (ι:=ι) (inclUnit (A:=A)))
      rw [hM]
      dsimp only
      rw [he,clutchProj_ref]
  have hQn (w : I×(I×((N→I)×I))) : onProj (𝕜:=ℂ) qC (Q w)=reference ℂ _ := by
    obtain ⟨s,t,x,z⟩ := w
    rw [hQ]
    refine extend_induction L M P (fun a => onProj (𝕜:=ℂ) qC a=reference ℂ (width ι)) s z (t,x) ?_ ?_ ?_
    · rw [hL]
      exact hinc _ (hRn _)
    · rw [hP]
      exact hinc _ (hRn _)
    · rw [hM]
      exact hclutch _ _ _ (hinc _ (hp _))
  have hQreal (s t : I) (x : N→I) (z : I) (hz : z=0∨z=1) : onProj (𝕜:=ℝ) conjugateUnit (Q (s,t,(x,z)))=Q (s,t,(x,z)) := by
    rcases hz with rfl|rfl
    · rw [hQleft,hL]; exact onProj_conjugate_incl _
    · rw [hQright,hP]; exact onProj_conjugate_incl _
  have hQfinal (t : I) (x : N→I) (z : I) (hz : z=0∨z=1) : Q (1,t,(x,z))=reference (Cplx A) _ := by
    have hR (t' : I) : onProj (𝕜:=ℝ) inclUnit (R (1,t',x))=reference (Cplx A) (width ι) :=
      (congrArg (onProj (𝕜:=ℝ) inclUnit) (hR₁ t' x)).trans (onProj_ref (ι:=width ι) (inclUnit (A:=A)))
    rcases hz with rfl|rfl
    · rw [hQleft,hL]; exact hR _
    · rw [hQright,hP]; exact hR _
  exact ⟨Q,hQc,hQ₀,hQend,hQb,hQn,hQreal,hQfinal⟩

omit [Fintype N] in
include hinc hclutch in
theorem clutch_preparation
    (p : Cubes A ι N) (hp : IsNormalized (𝕜:=ℝ) qR p)
    (R : I × (I × (N→I)) → Proj A (width ι)) (hRc : Continuous R)
    (hR₀ : ∀ t x, R (0,t,x)=realProjIncl (A:=A) (ι:=ι) t (p x))
    (hR₁ : ∀ t x, R (1,t,x)=reference A _)
    (hRend : ∀ s x, R (s,1,x)=R (s,0,x))
    (hRn : ∀ w, onProj (𝕜:=ℝ) qR (R w)=reference ℝ _)
    (hRb : ∀ s t x, x ∈ Cube.boundary N → R (s,t,x)=reference A _) :
    ∃ D : I×(I×((N→I)×I)) → Proj (Cplx A) (width ι⊕width ι), Continuous D ∧
      (∀ t x z,D (0,t,(x,z))=clutchDifference z t (p x)) ∧
      (∀ s x z,D (s,0,(x,z))=reference (Cplx A) _) ∧
      (∀ s x z,D (s,1,(x,z))=reference (Cplx A) _) ∧
      (∀ s t x z,x∈Cube.boundary N → D (s,t,(x,z))=reference (Cplx A) _) ∧
      (∀ w,onProj (𝕜:=ℂ) qC (D w)=reference ℂ _) ∧
      (∀ s t x z,z=0∨z=1 → onProj (𝕜:=ℝ) conjugateUnit (D (s,t,(x,z)))=D (s,t,(x,z))) ∧
      (∀ t x z,z=0∨z=1 → D (1,t,(x,z))=reference (Cplx A) _) := by
  obtain ⟨Q,hQc,hQ₀,hQend,hQb,hQn,hQreal,hQfinal⟩ :=
    clutch_extension qR qC hinc hclutch p hp R hRc hR₀ hR₁ hRend hRn hRb
  obtain ⟨D,hD⟩ : ∃ D : I×(I×((N→I)×I)) → Proj (Cplx A) (width ι⊕width ι),
      ∀ s t x z, D (s,t,(x,z)) = projectionDifference (Q (s,t,(x,z))) (Q (s,0,(x,z))) :=
    ⟨fun w => projectionDifference (Q w) (Q (w.1,0,w.2.2)),fun _ _ _ _ => rfl⟩
  have hDc : Continuous D := by
    rw [show D = fun w => projectionDifference (Q w) (Q (w.1,0,w.2.2)) from
      funext fun w => hD w.1 w.2.1 w.2.2.1 w.2.2.2]
    exact continuous_projectionDifference hQc
      (hQc.comp (continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hD₀ (t : I) (x : N→I) (z : I) : D (0,t,(x,z))=clutchDifference z t (p x) := by
    rw [hD,hQ₀,hQ₀]
    rfl
  have hDt₀ (s : I) (x : N→I) (z : I) : D (s,0,(x,z))=reference (Cplx A) (width ι ⊕ width ι) := by
    rw [hD,projectionDifference_self]
  have hDt₁ (s : I) (x : N→I) (z : I) : D (s,1,(x,z))=reference (Cplx A) (width ι ⊕ width ι) := by
    rw [hD,hQend,projectionDifference_self]
  have hDb (s t : I) (x : N→I) (z : I) (hx : x∈Cube.boundary N) : D (s,t,(x,z))=reference (Cplx A) (width ι ⊕ width ι) := by
    rw [hD,hQb _ _ _ _ hx,hQb _ _ _ _ hx,projectionDifference_self]
  have hDn (w : I×(I×((N→I)×I))) : onProj (𝕜:=ℂ) qC (D w)=reference ℂ (width ι ⊕ width ι) := by
    obtain ⟨s,t,x,z⟩ := w
    rw [hD,onProjectionDifference,hQn,hQn,projectionDifference_self]
  have hDreal (s t : I) (x : N→I) (z : I) (hz : z=0∨z=1) : onProj (𝕜:=ℝ) conjugateUnit (D (s,t,(x,z)))=D (s,t,(x,z)) := by
    rw [hD,onProjectionDifference,hQreal _ _ _ _ hz,hQreal _ _ _ _ hz]
  have hDz (t : I) (x : N→I) (z : I) (hz : z=0∨z=1) : D (1,t,(x,z))=reference (Cplx A) (width ι ⊕ width ι) := by
    rw [hD,hQfinal _ _ _ hz,hQfinal _ _ _ hz,projectionDifference_self]
  exact ⟨D,hDc,hD₀,hDt₀,hDt₁,hDb,hDn,hDreal,hDz⟩

include h in
theorem clutch_half_complete {κ : Type} [Fintype κ] [DecidableEq κ]
    (D : I×(I×((N→I)×I)) → Proj (Cplx A) κ) (hDc : Continuous D)
    (hDt₀ : ∀ s x z,D (s,0,(x,z))=reference (Cplx A) κ)
    (hDt₁ : ∀ s x z,D (s,1,(x,z))=reference (Cplx A) κ)
    (hDb : ∀ s t x z,x∈Cube.boundary N → D (s,t,(x,z))=reference (Cplx A) κ)
    (hDn : ∀ w,onProj (𝕜:=ℂ) qC (D w)=reference ℂ κ)
    (hDreal : ∀ s t x z,z=0∨z=1 → onProj (𝕜:=ℝ) conjugateUnit (D (s,t,(x,z)))=D (s,t,(x,z)))
    (hDz : ∀ t x z,z=0∨z=1 → D (1,t,(x,z))=reference (Cplx A) κ) :
    ∃ n : ℕ, ∃ F : I×(I×((N→I)×I)) → Proj (Cplx A) (κ⊕Fin n), Continuous F ∧
      (∀ t x z,F (0,t,(x,z))=blockSum (D (0,t,(x,z))) (reference (Cplx A) (Fin n))) ∧
      (∀ t x z,F (1,t,(x,z))=reference (Cplx A) _) ∧
      (∀ s x z,F (s,0,(x,z))=reference (Cplx A) _) ∧
      (∀ s x z,F (s,1,(x,z))=reference (Cplx A) _) ∧
      (∀ s t x z,x∈Cube.boundary N → F (s,t,(x,z))=reference (Cplx A) _) ∧
      (∀ s t x z,z=0∨z=1 → onProj (𝕜:=ℝ) conjugateUnit (F (s,t,(x,z)))=F (s,t,(x,z))) := by
  let G := fun w : I×((Unit⊕N)→I) => D (1,(cubeSplit w.2).1,((cubeSplit w.2).2,w.1))
  have hGc : Continuous G := hDc.comp (continuous_const.prodMk
    (((continuous_fst.comp continuous_cubeSplit).comp continuous_snd).prodMk
      (((continuous_snd.comp continuous_cubeSplit).comp continuous_snd).prodMk continuous_fst)))
  have hGb (y : (Unit⊕N)→I) (z : I) (hy : y∈Cube.boundary (Unit⊕N) ∨ z=0∨z=1) : G (z,y)=reference (Cplx A) κ := by
    rcases hy with hy|hz
    · have hs : cubeJoin (cubeSplit y).2 (cubeSplit y).1 ∈ Cube.boundary (Unit⊕N) := by rw [cubeJoin_split]; exact hy
      rcases (cubeJoin_boundary _ _).1 hs with hb|ht|ht
      · exact hDb _ _ _ _ hb
      · change D (1,(cubeSplit y).1,((cubeSplit y).2,z)) = _; rw [ht,hDt₀]
      · change D (1,(cubeSplit y).1,((cubeSplit y).2,z)) = _; rw [ht,hDt₁]
    · exact hDz _ _ _ hz
  let g := extraCube G hGc hGb
  have hgn : IsNormalized (𝕜:=ℂ) qC g := fun y => hDn _
  obtain ⟨n,⟨J⟩⟩ := h g hgn
  let D₁ := fun w : I×(I×((N→I)×I)) => blockSum (D w) (reference (Cplx A) (Fin n))
  let D₂ := fun w : I×(I×((N→I)×I)) => J (w.1,cubeJoin (cubeJoin w.2.2.1 w.2.1) w.2.2.2)
  have hD₁c : Continuous D₁ := continuous_blockSum hDc continuous_const
  have hD₂c : Continuous D₂ := J.continuous.comp (continuous_fst.prodMk
    (continuous_cubeJoin.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_cubeJoin.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))))))
  have hJoin (w : I×((N→I)×I)) : D₁ (1,w)=D₂ (0,w) := by
    change blockSum (D (1,w)) (reference (Cplx A) (Fin n)) = J (0,cubeJoin (cubeJoin w.2.1 w.1) w.2.2)
    rw [J.apply_zero]
    rfl
  have hD₂b (s t : I) (x : N→I) (z : I)
      (hb : x∈Cube.boundary N ∨ t=0∨t=1 ∨ z=0∨z=1) : D₂ (s,t,(x,z))=reference (Cplx A) _ := by
    have hh : cubeJoin (cubeJoin x t) z ∈ Cube.boundary (Unit⊕(Unit⊕N)) := by
      apply (cubeJoin_boundary _ _).2
      rcases hb with hx|ht|ht|hz
      · exact Or.inl ((cubeJoin_boundary _ _).2 (Or.inl hx))
      · exact Or.inl ((cubeJoin_boundary _ _).2 (Or.inr (Or.inl ht)))
      · exact Or.inl ((cubeJoin_boundary _ _).2 (Or.inr (Or.inr ht)))
      · exact Or.inr hz
    change J (s,cubeJoin (cubeJoin x t) z)=_
    exact (J.prop' s _ hh).trans ((Cubes.right (Fin n) g).property _ hh)
  refine ⟨n, fun w => concat D₁ D₂ w.1 w.2, continuous_concat hD₁c hD₂c hJoin, ?_,?_,?_,?_,?_,?_⟩
  · intro t x z
    change concat D₁ D₂ 0 (t,x,z)=_
    rw [concat_zero]
  · intro t x z
    change concat D₁ D₂ 1 (t,x,z)=_
    rw [concat_one]
    exact J.apply_one _
  · intro s x z
    change concat D₁ D₂ s (0,x,z)=_
    unfold concat; split_ifs
    · change blockSum (D (_,0,(x,z))) _ = _; rw [hDt₀,blockSum_ref]
    · exact hD₂b _ _ _ _ (Or.inr (Or.inl rfl))
  · intro s x z
    change concat D₁ D₂ s (1,x,z)=_
    unfold concat; split_ifs
    · change blockSum (D (_,1,(x,z))) _ = _; rw [hDt₁,blockSum_ref]
    · exact hD₂b _ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))
  · intro s t x z hx
    change concat D₁ D₂ s (t,x,z)=_
    unfold concat; split_ifs
    · change blockSum (D (_,_,(x,z))) _ = _; rw [hDb _ _ _ _ hx,blockSum_ref]
    · exact hD₂b _ _ _ _ (Or.inl hx)
  · intro s t x z hz
    change onProj (𝕜:=ℝ) conjugateUnit (concat D₁ D₂ s (t,x,z))=concat D₁ D₂ s (t,x,z)
    unfold concat; split_ifs
    · change onProj (𝕜:=ℝ) conjugateUnit (blockSum (D (_,_,(x,z))) _) = _
      rw [onBlockSum,hDreal _ _ _ _ hz,onProj_ref]
    · rw [hD₂b _ _ _ _ (Or.inr (Or.inr (Or.inr hz))),onProj_ref]

include hinc hclutch h in
theorem clutch_homotopy_of_mobius
    (p : Cubes A ι N) (hp : IsNormalized (𝕜:=ℝ) qR p)
    (R : I × (I × (N→I)) → Proj A (width ι)) (hRc : Continuous R)
    (hR₀ : ∀ t x, R (0,t,x)=realProjIncl (A:=A) (ι:=ι) t (p x))
    (hR₁ : ∀ t x, R (1,t,x)=reference A _)
    (hRend : ∀ s x, R (s,1,x)=R (s,0,x))
    (hRn : ∀ w, onProj (𝕜:=ℝ) qR (R w)=reference ℝ _)
    (hRb : ∀ s t x, x ∈ Cube.boundary N → R (s,t,x)=reference A _) :
    ∃ n : ℕ, ∃ F : I × (I × ((N→I)×I)) → Proj (Cplx A) ((width ι ⊕ width ι)⊕Fin n), Continuous F ∧
      (∀ t x z, F (0,t,(x,z))=blockSum (clutchDifference z t (p x)) (reference (Cplx A) (Fin n))) ∧
      (∀ t x z, F (1,t,(x,z))=reference (Cplx A) _) ∧
      (∀ s x z, F (s,0,(x,z))=reference (Cplx A) _) ∧
      (∀ s x z, F (s,1,(x,z))=reference (Cplx A) _) ∧
      (∀ s t x z, x ∈ Cube.boundary N → F (s,t,(x,z))=reference (Cplx A) _) ∧
      (∀ s t x z, z=0∨z=1 → onProj (𝕜:=ℝ) conjugateUnit (F (s,t,(x,z)))=F (s,t,(x,z))) := by
  obtain ⟨D,hDc,hD₀,hDt₀,hDt₁,hDb,hDn,hDreal,hDz⟩ := clutch_preparation qR qC hinc hclutch p hp R hRc hR₀ hR₁ hRend hRn hRb
  obtain ⟨n,F,hFc,hF₀,hF₁,hFbot,hFtop,hFb,hFreal⟩ := clutch_half_complete qC h D hDc hDt₀ hDt₁ hDb hDn hDreal hDz
  exact ⟨n,F,hFc,fun t x z => by rw [hF₀,hD₀],hF₁,hFbot,hFtop,hFb,hFreal⟩

end Bost.KTheory.WoodClutchHomotopy
