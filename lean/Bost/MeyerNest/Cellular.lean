module

public import Bost.MeyerNest.Localizing

@[expose] public section

namespace Bost.MeyerNest

open CategoryTheory Category Limits Pretriangulated ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]

section Projection

variable {J : Type*} [DecidableEq J] (Y : J → C) [HasCoproduct Y]

noncomputable def sigmaProj (k : J) : ∐ Y ⟶ Y k :=
  Sigma.desc fun j => if h : j = k then eqToHom (by rw [h]) else 0

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCountableCoproducts C] in
omit [HasShift C ℤ] in
@[reassoc (attr := simp)]
lemma ι_sigmaProj_self (k : J) : Sigma.ι Y k ≫ sigmaProj Y k = 𝟙 _ := by
  simp [sigmaProj]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCountableCoproducts C] in
omit [HasShift C ℤ] in
@[reassoc]
lemma ι_sigmaProj_of_ne {j k : J} (h : j ≠ k) : Sigma.ι Y j ≫ sigmaProj Y k = 0 := by
  simp [sigmaProj, h]

end Projection

def IsSeqCompact (W : C) : Prop :=
  ∀ (Y : ℕ → C) (h : W ⟶ ∐ Y),
    ∃ m : ℕ, h = ∑ k ∈ Finset.range m, h ≫ sigmaProj Y k ≫ Sigma.ι Y k

omit [HasShift C ℤ] in
omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma IsSeqCompact.of_iso {W W' : C} (e : W ≅ W') (hW : IsSeqCompact W) : IsSeqCompact W' := by
  intro Y h
  obtain ⟨m, hm⟩ := hW Y (e.hom ≫ h)
  refine ⟨m, ?_⟩
  have := congrArg (fun t => e.inv ≫ t) hm
  simpa [Preadditive.comp_sum] using this

section Sequence

variable (Y : ℕ → C) (φ : ∀ k, Y k ⟶ Y (k + 1))

noncomputable def seqShift : ∐ Y ⟶ ∐ Y :=
  Sigma.desc fun k => φ k ≫ Sigma.ι Y (k + 1)

omit [HasShift C ℤ] [Preadditive C] in
omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
@[reassoc (attr := simp)]
lemma ι_seqShift (k : ℕ) : Sigma.ι Y k ≫ seqShift Y φ = φ k ≫ Sigma.ι Y (k + 1) :=
  Sigma.ι_comp_desc _ _

omit [HasShift C ℤ] in
omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma seqShift_sigmaProj_zero : seqShift Y φ ≫ sigmaProj Y 0 = 0 := by
  refine Sigma.hom_ext _ _ (fun k => ?_)
  rw [ι_seqShift_assoc, ι_sigmaProj_of_ne _ (Nat.succ_ne_zero k), comp_zero, comp_zero]

omit [HasShift C ℤ] in
omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma seqShift_sigmaProj_succ (j : ℕ) :
    seqShift Y φ ≫ sigmaProj Y (j + 1) = sigmaProj Y j ≫ φ j := by
  refine Sigma.hom_ext _ _ (fun k => ?_)
  rw [ι_seqShift_assoc]
  by_cases hk : k = j
  · subst hk
    simp
  · rw [ι_sigmaProj_of_ne _ (fun h => hk (Nat.succ_injective h)), comp_zero,
      ι_sigmaProj_of_ne_assoc _ hk, zero_comp]

omit [HasShift C ℤ] [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma eq_zero_of_comp_seqShift {W : C} (hW : IsSeqCompact W) (h : W ⟶ ∐ Y)
    (hh : h ≫ (𝟙 _ - seqShift Y φ) = 0) : h = 0 := by
  have h1 : h = h ≫ seqShift Y φ := by
    rw [Preadditive.comp_sub, comp_id, sub_eq_zero] at hh
    exact hh
  have h2 : ∀ k, h ≫ sigmaProj Y k = 0 := by
    intro k
    induction k with
    | zero => rw [h1, assoc, seqShift_sigmaProj_zero, comp_zero]
    | succ j ih => rw [h1, assoc, seqShift_sigmaProj_succ, ← assoc, ih, zero_comp]
  obtain ⟨m, hm⟩ := hW Y h
  rw [hm]
  exact Finset.sum_eq_zero (fun k _ => by rw [← assoc, h2 k, zero_comp])

variable {Y φ}

lemma ι_comp_cocone {Z : C} (π : ∐ Y ⟶ Z) (δ : Z ⟶ (∐ Y)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (𝟙 (∐ Y) - seqShift Y φ) π δ ∈ distTriang C) (k : ℕ) :
    Sigma.ι Y k ≫ π = φ k ≫ Sigma.ι Y (k + 1) ≫ π := by
  have h12 : (𝟙 (∐ Y) - seqShift Y φ) ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h := congrArg (fun t => Sigma.ι Y k ≫ t) h12
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, id_comp, ι_seqShift_assoc,
    comp_zero] at h
  exact sub_eq_zero.mp h

lemma exists_stage_comp_cocone {Z : C} (π : ∐ Y ⟶ Z) (δ : Z ⟶ (∐ Y)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (𝟙 (∐ Y) - seqShift Y φ) π δ ∈ distTriang C) (m : ℕ) :
    ∀ k ≤ m, ∃ ψ : Y k ⟶ Y m, Sigma.ι Y k ≫ π = ψ ≫ Sigma.ι Y m ≫ π := by
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨𝟙 _, by simp⟩
  | succ m ih =>
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · obtain ⟨ψ, hψ⟩ := ih k (Nat.lt_succ_iff.mp hk)
      exact ⟨ψ ≫ φ m, by rw [hψ, ι_comp_cocone π δ hT m]; simp only [assoc]⟩
    · exact ⟨𝟙 _, by simp⟩

lemma exists_factor_cocone {Z : C} (π : ∐ Y ⟶ Z) (δ : Z ⟶ (∐ Y)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (𝟙 (∐ Y) - seqShift Y φ) π δ ∈ distTriang C) {W : C}
    (hW : IsSeqCompact W) (hW' : IsSeqCompact (W⟦(-1 : ℤ)⟧)) (h : W ⟶ Z) :
    ∃ (m : ℕ) (c : W ⟶ Y m), h = c ≫ Sigma.ι Y m ≫ π := by
  have h31 : δ ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 (∐ Y) - seqShift Y φ) = 0 :=
    comp_distTriang_mor_zero₃₁ _ hT
  have hδ : h ≫ δ = 0 := by
    let e := (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by norm_num)).app W
    let g := (shiftFunctor C (1 : ℤ)).preimage (e.hom ≫ h ≫ δ)
    have hg : (shiftFunctor C (1 : ℤ)).map g = e.hom ≫ h ≫ δ := by
      simp [g]
    have hg0 : g ≫ (𝟙 (∐ Y) - seqShift Y φ) = 0 := by
      apply (shiftFunctor C (1 : ℤ)).map_injective
      rw [Functor.map_comp, hg, Functor.map_zero, assoc, assoc, h31, comp_zero, comp_zero]
    have := eq_zero_of_comp_seqShift Y φ hW' g hg0
    rw [this, Functor.map_zero] at hg
    rw [← cancel_epi e.hom, comp_zero]
    exact hg.symm
  obtain ⟨h₁', hh₁'⟩ : ∃ g : W ⟶ ∐ Y, h = g ≫ π := Triangle.coyoneda_exact₃ _ hT h hδ
  obtain ⟨m, hm⟩ := hW Y h₁'
  have hψ : ∀ k ∈ Finset.range m, ∃ ψ : Y k ⟶ Y m,
      Sigma.ι Y k ≫ π = ψ ≫ Sigma.ι Y m ≫ π := fun k hk =>
    exists_stage_comp_cocone π δ hT m k (Finset.mem_range.mp hk).le
  choose ψ hψ using hψ
  refine ⟨m, ∑ k ∈ Finset.range m,
    h₁' ≫ sigmaProj Y k ≫ (if hk : k ∈ Finset.range m then ψ k hk else 0), ?_⟩
  rw [hh₁']
  conv_lhs => rw [hm]
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [dite_eq_left hk, assoc, assoc, hψ k hk]
  simp only [assoc]

end Sequence

section Detect

variable {P B : C} (f : P ⟶ B)

def Detects (A : C) : Prop := Function.Bijective (fun g : A ⟶ P => g ≫ f)

variable {f}

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCountableCoproducts C] in
omit [HasShift C ℤ] in
lemma Detects.eq_zero {A : C} (h : Detects f A) {u : A ⟶ P} (hu : u ≫ f = 0) : u = 0 :=
  h.1 (by simpa using hu)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCountableCoproducts C] in
omit [HasShift C ℤ] [Preadditive C] in
lemma Detects.of_iso {A A' : C} (e : A ≅ A') (h : Detects f A) : Detects f A' := by
  constructor
  · intro g₁ g₂ hg
    dsimp only at hg
    have : (e.hom ≫ g₁) ≫ f = (e.hom ≫ g₂) ≫ f := by
      simp only [assoc]
      rw [hg]
    exact (cancel_epi e.hom).1 (h.1 this)
  · intro y
    obtain ⟨x, hx⟩ := h.2 (e.hom ≫ y)
    dsimp only at hx
    refine ⟨e.inv ≫ x, ?_⟩
    dsimp only
    rw [assoc, hx, Iso.inv_hom_id_assoc]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCountableCoproducts C] in
omit [HasShift C ℤ] in
lemma Detects.of_isZero {A : C} (hA : IsZero A) : Detects f A :=
  ⟨fun _ _ _ => hA.eq_of_src _ _, fun _ => ⟨0, hA.eq_of_src _ _⟩⟩

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCountableCoproducts C] in
omit [HasShift C ℤ] in
lemma Detects.of_injective_zero {A : C} (h : ∀ u : A ⟶ P, u ≫ f = 0 → u = 0)
    (hs : Function.Surjective (fun g : A ⟶ P => g ≫ f)) : Detects f A := by
  refine ⟨fun g₁ g₂ hg => ?_, hs⟩
  dsimp only at hg
  have := h (g₁ - g₂) (by rw [Preadditive.sub_comp, hg, sub_self])
  exact sub_eq_zero.mp this

omit [HasCountableCoproducts C] in
lemma Detects.obj₂ (T : Triangle C) (hT : T ∈ distTriang C) (h₁ : Detects f T.obj₁)
    (h₃ : Detects f T.obj₃) (h₁' : Detects f (T.obj₁⟦(1 : ℤ)⟧))
    (h₃' : Detects f (T.obj₃⟦(-1 : ℤ)⟧)) : Detects f T.obj₂ := by
  refine Detects.of_injective_zero (fun u hu => ?_) (fun y => ?_)
  · have hu₁ : T.mor₁ ≫ u = 0 := h₁.eq_zero (by rw [assoc, hu, comp_zero])
    obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ T hT u hu₁
    have hv₂ : T.mor₂ ≫ (v ≫ f) = 0 := by rw [← assoc, ← hv, hu]
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ T hT (v ≫ f) hv₂
    obtain ⟨w', hw'⟩ := h₁'.2 w
    dsimp only at hw'
    have hv' : v - T.mor₃ ≫ w' = 0 := h₃.eq_zero (by
      rw [Preadditive.sub_comp, hw, assoc, hw', sub_self])
    rw [sub_eq_zero] at hv'
    rw [hv, hv', ← assoc, comp_distTriang_mor_zero₂₃ T hT, zero_comp]
  · obtain ⟨x, hx⟩ := h₁.2 (T.mor₁ ≫ y)
    dsimp only at hx
    have hT' := inv_rot_of_distTriang T hT
    let a : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
    have h12 : a ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
    have hx₀ : a ≫ x = 0 := h₃'.eq_zero (by
      rw [assoc, hx, ← assoc, h12, zero_comp])
    obtain ⟨x', hx'⟩ : ∃ x' : T.obj₂ ⟶ P, x = T.mor₁ ≫ x' :=
      Triangle.yoneda_exact₂ _ hT' x hx₀
    have hy : T.mor₁ ≫ (y - x' ≫ f) = 0 := by
      rw [Preadditive.comp_sub, ← assoc, ← hx', hx, sub_self]
    obtain ⟨z, hz⟩ := Triangle.yoneda_exact₂ T hT _ hy
    obtain ⟨z', hz'⟩ := h₃.2 z
    dsimp only at hz'
    refine ⟨x' + T.mor₂ ≫ z', ?_⟩
    dsimp only
    rw [Preadditive.add_comp, assoc, hz', ← hz]
    abel

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCountableCoproducts C] in
omit [HasShift C ℤ] in
lemma Detects.sigma {J : Type*} (Z : J → C) [HasCoproduct Z] (h : ∀ j, Detects f (Z j)) :
    Detects f (∐ Z) := by
  refine Detects.of_injective_zero (fun u hu => ?_) (fun y => ?_)
  · refine Sigma.hom_ext _ _ (fun j => ?_)
    rw [comp_zero]
    exact (h j).eq_zero (by rw [assoc, hu, comp_zero])
  · choose x hx using fun j => (h j).2 (Sigma.ι Z j ≫ y)
    refine ⟨Sigma.desc x, ?_⟩
    dsimp only
    refine Sigma.hom_ext _ _ (fun j => ?_)
    rw [Sigma.ι_comp_desc_assoc]
    exact hx j

variable (f)

def detectsAll : ObjectProperty C := fun A => ∀ n : ℤ, Detects f (A⟦n⟧)

lemma isLocalizing_detectsAll : IsLocalizing (detectsAll f) where
  isClosedUnderIsomorphisms := ⟨fun e hA n => (hA n).of_iso ((shiftFunctor C n).mapIso e)⟩
  isTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun n =>
        Detects.of_isZero ((shiftFunctor C n).map_isZero (isZero_zero C))⟩
      isStableUnderShiftBy := fun a =>
        ⟨fun A hA n => (hA (a + n)).of_iso ((shiftFunctorAdd' C a n (a + n) rfl).app A)⟩
      ext₂' := fun T hT h₁ h₃ => ObjectProperty.le_isoClosure _ _ (fun n => by
        have hTn := Triangle.shift_distinguished T hT n
        exact Detects.obj₂ _ hTn (h₁ n) (h₃ n)
          ((h₁ (n + 1)).of_iso ((shiftFunctorAdd' C n 1 (n + 1) rfl).app T.obj₁))
          ((h₃ (n + -1)).of_iso ((shiftFunctorAdd' C n (-1) (n + -1) rfl).app T.obj₃))) }
  coproducts := fun _ _ X hX n =>
    (Detects.sigma _ (fun j => hX j n)).of_iso (PreservesCoproduct.iso (shiftFunctor C n) X).symm

lemma detects_of_localizingClosure {ι : Type*} (X : ι → C)
    (h : ∀ i (n : ℤ), Detects f ((X i)⟦n⟧)) {A : C}
    (hA : localizingClosure (ObjectProperty.ofObj X) A) : Detects f A := by
  have hle : ObjectProperty.ofObj X ≤ detectsAll f := by
    rintro _ ⟨i⟩
    exact h i
  exact ((localizingClosure_le (isLocalizing_detectsAll f) hle) A hA 0).of_iso
    ((shiftFunctorZero C ℤ).app A)

end Detect

section Tower

variable {ι : Type} [Countable ι] (X : ι → C)

omit [Countable ι] in
lemma localizingClosure_shift_ofObj (i : ι) (n : ℤ) :
    localizingClosure (ObjectProperty.ofObj X) ((X i)⟦n⟧) :=
  (isLocalizing_localizingClosure _).prop_shift
    (le_localizingClosure _ _ (ObjectProperty.ofObj_apply X i)) n

lemma exists_first_stage (hcount : ∀ i (n : ℤ) (Y : C), Countable ((X i)⟦n⟧ ⟶ Y)) (B : C) :
    ∃ (Y₀ : C) (f₀ : Y₀ ⟶ B), localizingClosure (ObjectProperty.ofObj X) Y₀ ∧
      ∀ i (n : ℤ) (g : (X i)⟦n⟧ ⟶ B), ∃ g' : (X i)⟦n⟧ ⟶ Y₀, g' ≫ f₀ = g := by
  have : ∀ i (n : ℤ), Countable ((X i)⟦n⟧ ⟶ B) := fun i n => hcount i n B
  let Z : (Σ (i : ι) (n : ℤ), ((X i)⟦n⟧ ⟶ B)) → C := fun j => (X j.1)⟦j.2.1⟧
  refine ⟨∐ Z, Sigma.desc fun j => j.2.2, ?_, fun i n g =>
    ⟨Sigma.ι Z ⟨i, n, g⟩, Sigma.ι_comp_desc _ _⟩⟩
  exact (isLocalizing_localizingClosure _).sigma Z
    (fun j => localizingClosure_shift_ofObj X j.1 j.2.1)

lemma exists_next_stage (hcount : ∀ i (n : ℤ) (Y : C), Countable ((X i)⟦n⟧ ⟶ Y)) {B Y : C}
    (f : Y ⟶ B) (hY : localizingClosure (ObjectProperty.ofObj X) Y) :
    ∃ (Y' : C) (φ : Y ⟶ Y') (f' : Y' ⟶ B), φ ≫ f' = f ∧
      localizingClosure (ObjectProperty.ofObj X) Y' ∧
      ∀ i (n : ℤ) (g : (X i)⟦n⟧ ⟶ Y), g ≫ f = 0 → g ≫ φ = 0 := by
  have : ∀ i (n : ℤ), Countable ((X i)⟦n⟧ ⟶ Y) := fun i n => hcount i n Y
  let Z : (Σ (i : ι) (n : ℤ), {g : (X i)⟦n⟧ ⟶ Y // g ≫ f = 0}) → C := fun j => (X j.1)⟦j.2.1⟧
  let κ : ∐ Z ⟶ Y := Sigma.desc fun j => j.2.2.1
  have hκ : κ ≫ f = 0 := Sigma.hom_ext _ _ (fun j => by simp [κ, j.2.2.2])
  obtain ⟨Y', φ, δ, hT⟩ := distinguished_cocone_triangle κ
  obtain ⟨f', hf'⟩ := Triangle.yoneda_exact₂ _ hT f hκ
  have h12 : κ ≫ φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine ⟨Y', φ, f', hf'.symm, ?_, fun i n g hg => ?_⟩
  · refine (isLocalizing_localizingClosure _).ext₃ _ hT ?_ hY
    exact (isLocalizing_localizingClosure _).sigma Z
      (fun j => localizingClosure_shift_ofObj X j.1 j.2.1)
  · have : g = Sigma.ι Z ⟨i, n, g, hg⟩ ≫ κ := by simp [κ]
    rw [this, assoc, h12, comp_zero]

abbrev CellStage (B : C) :=
  {p : Σ Y : C, Y ⟶ B // localizingClosure (ObjectProperty.ofObj X) p.1}

variable (hcount : ∀ i (n : ℤ) (Y : C), Countable ((X i)⟦n⟧ ⟶ Y))

noncomputable def CellStage.next {B : C} (s : CellStage X B) : CellStage X B :=
  ⟨⟨(exists_next_stage X hcount s.1.2 s.2).choose,
    (exists_next_stage X hcount s.1.2 s.2).choose_spec.choose_spec.choose⟩,
    (exists_next_stage X hcount s.1.2 s.2).choose_spec.choose_spec.choose_spec.2.1⟩

noncomputable def CellStage.nextMap {B : C} (s : CellStage X B) :
    s.1.1 ⟶ (CellStage.next X hcount s).1.1 :=
  (exists_next_stage X hcount s.1.2 s.2).choose_spec.choose

lemma CellStage.nextMap_comp {B : C} (s : CellStage X B) :
    CellStage.nextMap X hcount s ≫ (CellStage.next X hcount s).1.2 = s.1.2 :=
  (exists_next_stage X hcount s.1.2 s.2).choose_spec.choose_spec.choose_spec.1

lemma CellStage.nextMap_kill {B : C} (s : CellStage X B) (i : ι) (n : ℤ)
    (g : (X i)⟦n⟧ ⟶ s.1.1) (hg : g ≫ s.1.2 = 0) : g ≫ CellStage.nextMap X hcount s = 0 :=
  (exists_next_stage X hcount s.1.2 s.2).choose_spec.choose_spec.choose_spec.2.2 i n g hg

noncomputable def cellStage {B : C} (s₀ : CellStage X B) : ℕ → CellStage X B
  | 0 => s₀
  | k + 1 => CellStage.next X hcount (cellStage s₀ k)

omit hcount in
theorem exists_cellular_approximation
    (hcount : ∀ i (n : ℤ) (Y : C), Countable ((X i)⟦n⟧ ⟶ Y))
    (hcomp : ∀ i (n : ℤ), IsSeqCompact ((X i)⟦n⟧)) (B : C) :
    ∃ (P : C) (f : P ⟶ B), localizingClosure (ObjectProperty.ofObj X) P ∧
      ∀ A, localizingClosure (ObjectProperty.ofObj X) A →
        Function.Bijective (fun g : A ⟶ P => g ≫ f) := by
  obtain ⟨Y₀, f₀, hY₀, hsurj⟩ := exists_first_stage X hcount B
  let s := cellStage X hcount (⟨⟨Y₀, f₀⟩, hY₀⟩ : CellStage X B)
  let Y : ℕ → C := fun k => (s k).1.1
  let F : ∀ k, Y k ⟶ B := fun k => (s k).1.2
  let φ : ∀ k, Y k ⟶ Y (k + 1) := fun k => CellStage.nextMap X hcount (s k)
  have hφ : ∀ k, φ k ≫ F (k + 1) = F k := fun k => CellStage.nextMap_comp X hcount (s k)
  have hkill : ∀ k i (n : ℤ) (g : (X i)⟦n⟧ ⟶ Y k), g ≫ F k = 0 → g ≫ φ k = 0 :=
    fun k i n g hg => CellStage.nextMap_kill X hcount (s k) i n g hg
  obtain ⟨Z, π, δ, hT⟩ := distinguished_cocone_triangle (𝟙 (∐ Y) - seqShift Y φ)
  have hd : (𝟙 (∐ Y) - seqShift Y φ) ≫ Sigma.desc F = 0 := by
    refine Sigma.hom_ext _ _ (fun k => ?_)
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, id_comp, ι_seqShift_assoc,
      Sigma.ι_comp_desc, comp_zero]
    rw [hφ, sub_self]
  obtain ⟨f, hf⟩ : ∃ f : Z ⟶ B, Sigma.desc F = π ≫ f := Triangle.yoneda_exact₂ _ hT _ hd
  have hclos : ∀ k, localizingClosure (ObjectProperty.ofObj X) (Y k) := fun k => (s k).2
  have hZ : localizingClosure (ObjectProperty.ofObj X) Z :=
    (isLocalizing_localizingClosure _).ext₃ _ hT
      ((isLocalizing_localizingClosure _).sigma Y hclos)
      ((isLocalizing_localizingClosure _).sigma Y hclos)
  have hιf : ∀ k, Sigma.ι Y k ≫ π ≫ f = F k := fun k => by
    rw [← hf, Sigma.ι_comp_desc]
  refine ⟨Z, f, hZ, fun A hA => detects_of_localizingClosure f X (fun i n => ?_) hA⟩
  refine Detects.of_injective_zero (fun h hh => ?_) (fun g => ?_)
  · have hW' : IsSeqCompact (((X i)⟦n⟧)⟦(-1 : ℤ)⟧) :=
      (hcomp i (n + -1)).of_iso ((shiftFunctorAdd' C n (-1) (n + -1) rfl).app (X i))
    obtain ⟨m, c, hc⟩ := exists_factor_cocone π δ hT (hcomp i n) hW' h
    have hcF : c ≫ F m = 0 := by
      rw [← hh, hc, assoc, assoc, hιf]
    have hc0 := hkill m i n c hcF
    rw [hc, ι_comp_cocone π δ hT m, ← assoc c, hc0, zero_comp]
  · obtain ⟨g', hg'⟩ : ∃ g' : (X i)⟦n⟧ ⟶ Y 0, g' ≫ F 0 = g := hsurj i n g
    refine ⟨g' ≫ Sigma.ι Y 0 ≫ π, ?_⟩
    dsimp only
    rw [assoc, assoc, hιf 0]
    exact hg'

end Tower

end Bost.MeyerNest
