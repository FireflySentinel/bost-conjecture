module

public import Bost.KTheory.ClutchToeplitzEnd
public import Bost.KTheory.LaurentNewton

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix Bost.TopK Bost.KTheory.Toeplitz Bost.Spec

namespace Bost.KTheory

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {N : Type} [Fintype N]

private theorem continuous_monomial {D : Type*} [NormedRing D] [CompleteSpace D] (k : ℤ) :
    Continuous (fun p : D => monomial p k) :=
  ((Ell1.continuous_single 1).comp (continuous_const.sub continuous_id)).add
    (Ell1.continuous_single (Multiplicative.ofAdd k))

private theorem radius_monomial {D : Type*} [NormedRing D] [CompleteSpace D] (p : D) (k : ℤ)
    (hk : -1 ≤ k ∧ k ≤ 1) : radius (monomial p k) 1 := by
  intro l hl
  have he : Multiplicative.ofAdd l ≠ (1 : Multiplicative ℤ) := by
    intro e
    have h : l=0 := e
    rcases hl with hl|hl <;> omega
  have he' : Multiplicative.ofAdd l ≠ Multiplicative.ofAdd k := by
    intro e
    have h : l=k := e
    rcases hl with hl|hl <;> omega
  simp [monomial,coeff,Ell1.add_apply,Ell1.single_apply,he,he']

theorem continuous_pairMonomial {D : Type*} [NormedRing D] [CompleteSpace D] {X : Type*} [TopologicalSpace X]
    {p q : X → D} (hp : Continuous p) (hq : Continuous q) (k : ℤ) :
    Continuous fun x => pairMonomial (p x) (q x) k :=
  ((continuous_monomial k |>.comp hp).add (continuous_monomial (-k) |>.comp hq)).sub continuous_const

theorem radius_pairMonomial {D : Type*} [NormedRing D] [CompleteSpace D] (p q : D) (k : ℤ)
    (hk : -1 ≤ k ∧ k ≤ 1) : radius (pairMonomial p q k) 1 := by
  have hq : -1 ≤ -k ∧ -k ≤ 1 := by omega
  have h := radius_sub (radius_add (radius_monomial p k hk) (radius_monomial q (-k) hq))
    (radius_one (A:=D))
  simpa [pairMonomial] using h

def clutchAuxFamily (p : Cubes A ι N) : ((N→I) ⊕ Unit) → Proj A ι :=
  Sum.elim p (fun _ => reference A ι)

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nonempty ι] [Fintype N] in
theorem continuous_clutchAuxFamily (p : Cubes A ι N) : Continuous (clutchAuxFamily p) :=
  continuous_sum_dom.mpr ⟨p.val.continuous,continuous_const⟩

def clutchLaurent (n : ℕ) (p : Proj A ι) (k : ℤ) : Laurent (Matrix (ClutchIndexType ι n) (ClutchIndexType ι n) A) :=
  pairMonomial (positiveClutchProjection n) (negativeClutchProjection n p) k

omit [NormedAlgebra ℂ A] [Fintype N] in
theorem stablyNull_of_laurentIndex (p : Cubes A ι N) (n r : ℕ) (M ε : ℝ)
    (a b : I×((N→I)⊕Unit) → Laurent (Matrix (ClutchIndexType ι n) (ClutchIndexType ι n) A))
    (hM : 0≤M) (hε : 0≤ε) (hs : ε*errorFactor M<1/2)
    (ha : Continuous a) (hb : Continuous b)
    (hra' : ∀ w,radius (a w) r) (hrb' : ∀ w,radius (b w) r)
    (hMa : ∀ w,‖a w‖≤M) (hMb : ∀ w,‖b w‖≤M)
    (hL : ∀ w,‖a w*b w-1‖≤ε) (hR : ∀ w,‖b w*a w-1‖≤ε)
    (ha0 : ∀ x,a (0,x)=clutchLaurent n (clutchAuxFamily p x) 1)
    (hb0 : ∀ x,b (0,x)=clutchLaurent n (clutchAuxFamily p x) (-1))
    (ha1 : ∀ x,a (1,x)=1) (hb1 : ∀ x,b (1,x)=1)
    (habrel : ∀ x∈Cube.boundary N,∀ s,a (s,.inl x)=a (s,.inr ()) ∧ b (s,.inl x)=b (s,.inr ())) :
    StablyNull p := by
  let X := (N→I)⊕Unit
  let D := Matrix (ClutchIndexType ι n) (ClutchIndexType ι n) A
  let m := 3*r+1
  have hm : 3*r < m := by omega
  have hmpos : 0 < m := by omega
  let F : C(I×X,Matrix (Half m) (Half m) D) :=
    ⟨fun z => indexProjection m (a z) (b z),
      continuous_indexProjection hm ha hb hra' hrb' hM hε hMa hMb hL hR hs⟩
  have hF (z) : F z * F z = F z :=
    indexProjection_idem hm (hra' z) (hrb' z) hM hε (hMa z) (hMb z) (hL z) (hR z) hs
  let φ := Matrix.compRingEquiv (Half m) (ClutchIndexType ι n) A
  let W := (Half m) × ClutchIndexType ι n
  let Q : C(I×(N→I), Matrix W W A) := ⟨fun z => φ (F (z.1,.inl z.2)), by
    apply continuous_matrix
    rintro ⟨i,j⟩ ⟨k,l⟩
    exact ((F.continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))).matrix_elem i k).matrix_elem j l⟩
  let R : C(I×(N→I), Matrix W W A) := ⟨fun z => φ (F (z.1,.inr ())), by
    apply continuous_matrix
    rintro ⟨i,j⟩ ⟨k,l⟩
    exact ((F.continuous.comp (continuous_fst.prodMk continuous_const)).matrix_elem i k).matrix_elem j l⟩
  have hQ (z) : Q z * Q z = Q z := by change φ (F _) * φ (F _) = φ (F _); rw [←map_mul,hF]
  have hR' (z) : R z * R z = R z := by change φ (F _) * φ (F _) = φ (F _); rw [←map_mul,hF]
  have hF0 (x : X) : φ (F (0,x)) = clutchEnd n m (clutchAuxFamily p x) := by
    change φ (indexProjection m (a (0,x)) (b (0,x))) = _
    rw [ha0,hb0]
    change φ (indexProjection m (pairMonomial (positiveClutchProjection n) (negativeClutchProjection n (clutchAuxFamily p x)) 1)
      (pairMonomial (positiveClutchProjection n) (negativeClutchProjection n (clutchAuxFamily p x)) (-1))) = _
    rw [indexProjection_pair_pos m hmpos (positiveClutchProjection_idem n)
      (negativeClutchProjection_idem n _) (clutchProjections_orthogonal n _).1 (clutchProjections_orthogonal n _).2]
    rfl
  let C := endConstant (A:=A) (ι:=ι) n m hmpos
  let e := endEquiv (ι:=ι) n m hmpos
  have hQ0 (x) : Matrix.reindexRingEquiv A e (Q (0,x)) = fromBlocks (p x).val 0 0 C :=
    (congrArg (Matrix.reindexRingEquiv A e) (hF0 (.inl x))).trans (clutchEnd_block n m hmpos (p x))
  have hR0 (x) : Matrix.reindexRingEquiv A e (R (0,x)) = fromBlocks (base ι A) 0 0 C :=
    (congrArg (Matrix.reindexRingEquiv A e) (hF0 (.inr ()))).trans (clutchEnd_block n m hmpos (reference A ι))
  have hC : C*C=C := by
    let x : N→I := fun _=>0
    have h := congrArg (Matrix.reindexRingEquiv A e) (hR' (0,x))
    rw [map_mul,hR0,fromBlocks_multiply] at h
    simpa using congrArg Matrix.toBlocks₂₂ h
  have h1 (x) : Q (1,x)=R (1,x) := by
    change φ (indexProjection m (a (1,.inl x)) (b (1,.inl x))) =
      φ (indexProjection m (a (1,.inr ())) (b (1,.inr ())))
    rw [ha1,hb1,ha1,hb1]
  have hrel' (x) (hx : x∈Cube.boundary N) (s : I) : Q (s,x)=R (s,x) := by
    obtain ⟨ha,hb⟩ := habrel x hx s
    change φ (indexProjection m (a (s,.inl x)) (b (s,.inl x))) =
      φ (indexProjection m (a (s,.inr ())) (b (s,.inr ())))
    rw [ha,hb]
  exact stablyNull_of_block_index p Q R hQ hR' e C hC hQ0 hR0 h1 hrel'

omit [Fintype N] in
theorem stablyNull_of_laurentClutch (p : Cubes A ι N) (n : ℕ)
    {f g : I×((N→I)⊕Unit) → C(LoopCircle, Matrix (ClutchIndexType ι n) (ClutchIndexType ι n) A)}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ w, f w*g w=1) (hgf : ∀ w, g w*f w=1)
    (hf0 : ∀ x, f (0,x)=evalLaurent (clutchLaurent n (clutchAuxFamily p x) 1))
    (hg0 : ∀ x, g (0,x)=evalLaurent (clutchLaurent n (clutchAuxFamily p x) (-1)))
    (hf1 : ∀ x, f (1,x)=1) (hg1 : ∀ x, g (1,x)=1)
    (hrel : ∀ x∈Cube.boundary N,∀ s,f (s,.inl x)=f (s,.inr ()) ∧ g (s,.inl x)=g (s,.inr ())) :
    StablyNull p := by
  let X := (N→I)⊕Unit
  let D := Matrix (ClutchIndexType ι n) (ClutchIndexType ι n) A
  let a₀ : X → Laurent D := fun x => clutchLaurent n (clutchAuxFamily p x) 1
  let b₀ : X → Laurent D := fun x => clutchLaurent n (clutchAuxFamily p x) (-1)
  let a₁ : X → Laurent D := fun _ => 1
  have hneg := continuous_negativeClutchProjection n |>.comp (continuous_clutchAuxFamily p)
  have ha₀ : Continuous a₀ := continuous_pairMonomial continuous_const hneg 1
  have hb₀ : Continuous b₀ := continuous_pairMonomial continuous_const hneg (-1)
  have hra (x) : radius (a₀ x) 1 := radius_pairMonomial _ _ _ (by norm_num)
  have hrb (x) : radius (b₀ x) 1 := radius_pairMonomial _ _ _ (by norm_num)
  have hr1 (x) : radius (a₁ x) 1 := by
    intro k hk
    apply radius_one (A:=D) k
    rcases hk with hk|hk <;> omega
  obtain ⟨r,M,ε,a,b,hM,hε,hs,ha,hb,hra',hrb',hMa,hMb,hL,hR,ha0,ha1,hb0,hb1,habrel⟩ :=
    exists_relative_laurentInverseApprox hf hg hfg hgf ha₀
      (continuous_const : Continuous a₁) hb₀ (continuous_const : Continuous a₁) 1
      hra hr1 hrb hr1 hf0 (fun x => (hf1 x).trans evalLaurent_one.symm) hg0
      (fun x => (hg1 x).trans evalLaurent_one.symm)
  exact stablyNull_of_laurentIndex p n r M ε a b hM hε hs ha hb hra' hrb' hMa hMb hL hR
    ha0 hb0 ha1 hb1 (fun x hx s => habrel (.inl x) (.inr ()) (fun s => (hrel x hx s).1) (fun s => (hrel x hx s).2) s)

omit [NormedAlgebra ℂ A] [Fintype N] in
theorem stablyNull_of_real_laurentClutch [NormedAlgebra ℝ A] (p : Cubes A ι N) (n : ℕ)
    {f g : I×((N→I)⊕Unit) → C(LoopCircle, Cplx (Matrix (ClutchIndexType ι n) (ClutchIndexType ι n) A))}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ w, f w*g w=1) (hgf : ∀ w, g w*f w=1)
    (hfreal : ∀ w t, cplxConjugation (f w (-t)) = f w t)
    (hgreal : ∀ w t, cplxConjugation (g w (-t)) = g w t)
    (hf0 : ∀ x, f (0,x)=evalLaurent (complexifyLaurent (clutchLaurent n (clutchAuxFamily p x) 1)))
    (hg0 : ∀ x, g (0,x)=evalLaurent (complexifyLaurent (clutchLaurent n (clutchAuxFamily p x) (-1))))
    (hf1 : ∀ x, f (1,x)=1) (hg1 : ∀ x, g (1,x)=1)
    (hrel : ∀ x∈Cube.boundary N,∀ s,f (s,.inl x)=f (s,.inr ()) ∧ g (s,.inl x)=g (s,.inr ())) :
    StablyNull p := by
  let X := (N→I)⊕Unit
  let D := Matrix (ClutchIndexType ι n) (ClutchIndexType ι n) A
  let a₀ : X → Laurent D := fun x => clutchLaurent n (clutchAuxFamily p x) 1
  let b₀ : X → Laurent D := fun x => clutchLaurent n (clutchAuxFamily p x) (-1)
  let a₁ : X → Laurent D := fun _ => 1
  have hneg := continuous_negativeClutchProjection n |>.comp (continuous_clutchAuxFamily p)
  have ha₀ : Continuous a₀ := continuous_pairMonomial continuous_const hneg 1
  have hb₀ : Continuous b₀ := continuous_pairMonomial continuous_const hneg (-1)
  have hra (x) : radius (a₀ x) 1 := radius_pairMonomial _ _ _ (by norm_num)
  have hrb (x) : radius (b₀ x) 1 := radius_pairMonomial _ _ _ (by norm_num)
  have hr1 (x) : radius (a₁ x) 1 := by
    intro k hk
    apply radius_one (A:=D) k
    rcases hk with hk|hk <;> omega
  obtain ⟨r,M,ε,a,b,hM,hε,hs,ha,hb,hra',hrb',hMa,hMb,hL,hR,ha0,ha1,hb0,hb1,habrel⟩ :=
    exists_relative_real_laurentInverseApprox hf hg hfg hgf hfreal hgreal ha₀
      (continuous_const : Continuous a₁) hb₀ (continuous_const : Continuous a₁) 1
      hra hr1 hrb hr1 hf0 (fun x => (hf1 x).trans (by rw [map_one,evalLaurent_one])) hg0
      (fun x => (hg1 x).trans (by rw [map_one,evalLaurent_one]))
  exact stablyNull_of_laurentIndex p n r M ε a b hM hε hs ha hb hra' hrb' hMa hMb hL hR
    ha0 hb0 ha1 hb1 (fun x hx s => habrel (.inl x) (.inr ()) (fun s => (hrel x hx s).1) (fun s => (hrel x hx s).2) s)

end Bost.KTheory
