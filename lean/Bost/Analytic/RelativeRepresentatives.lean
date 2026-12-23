module

public import Bost.Analytic.NormalizedProjection
public import Bost.Analytic.ProjectionDifference

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy unitInterval
open Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {E Q : Type*} [NormedRing E] [NormedRing Q] [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 Q]
    {ι : Type} [Fintype ι] [DecidableEq ι] {N : Type} {j : ℤ} {a b : ℕ}

def laterFamily (h : a ≤ b) (p : Family 𝕜 E j a) : Family 𝕜 E j b :=
  Nat.leRec (motive := fun k _ => Family 𝕜 E j k) p (fun _ _ r => advance r) h

omit [NeZero (BottData.d 𝕜)] in
theorem laterFamily_self (p : Family 𝕜 E j a) : laterFamily le_rfl p = p := by
  unfold laterFamily
  rw [Nat.leRec_self]

omit [NeZero (BottData.d 𝕜)] in
theorem laterFamily_succ (h : a ≤ b) (p : Family 𝕜 E j a) :
    laterFamily (Nat.le.step h) p = advance (laterFamily h p) := by
  unfold laterFamily
  exact Nat.leRec_succ _ _ h

theorem transition_element_later (h : a ≤ b) (p : Family 𝕜 E j a) :
    transition 𝕜 E j a b h (element p) = element (laterFamily h p) := by
  induction b,h using Nat.le_induction with
  | base => rw [TopK.identity, laterFamily_self]; rfl
  | succ b h ih => rw [TopK.successor 𝕜 E j a b h, AddMonoidHom.comp_apply, ih, TopK.step_element, laterFamily_succ h p]

theorem classOf_laterFamily (h : a ≤ b) (p : Family 𝕜 E j a) :
    classOf (laterFamily h p) = classOf p := by
  unfold classOf
  rw [← transition_element_later]
  exact AddCommGroup.DirectLimit.of_f h _

omit [NeZero (BottData.d 𝕜)] in
theorem onFamily_laterFamily (f : E →A[𝕜] Q) (h : a ≤ b) (p : Family 𝕜 E j a) :
    onFamily f (laterFamily h p) = laterFamily h (onFamily f p) := by
  induction b,h using Nat.le_induction with
  | base => rw [laterFamily_self, laterFamily_self]
  | succ b h ih => rw [laterFamily_succ h p, laterFamily_succ h (onFamily f p), onFamily_advance, ih]

theorem classOf_const : classOf (j := j) (a := a)
    (GenLoop.const : Family 𝕜 E j a) = 0 :=
  (AddCommGroup.DirectLimit.of _ _ a).map_zero

theorem laterFamily_null (p : Family 𝕜 E j a) (hp : classOf p = 0) :
    ∃ b, ∃ h : a ≤ b, GenLoop.Homotopic (laterFamily h p) GenLoop.const := by
  obtain ⟨b, h, hb⟩ := AddCommGroup.DirectLimit.of.zero_exact a (element p) hp
  rw [transition_element_later] at hb
  exact ⟨b, h, (element_eq _ _).mp hb⟩

variable (q : E →A[𝕜] Q)

def IsNormalized (p : Cubes E ι N) : Prop :=
  ∀ x, onProj q (p x) = reference Q ι

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem normalized_of_onCubes_eq_const {p : Cubes E ι N}
    (hp : onCubes q p = GenLoop.const) : IsNormalized q p :=
  fun x => congrArg (fun h : Cubes Q ι N => h x) hp

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem onCubes_eq_const_of_normalized {p : Cubes E ι N} (hp : IsNormalized q p) :
    onCubes q p = GenLoop.const := GenLoop.ext _ _ hp

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem normalized_place {κ ρ : Type} [Fintype κ] [Fintype ρ]
    [DecidableEq κ] [DecidableEq ρ] (e : ι ⊕ κ ≃ ρ)
    {p : Cubes E ι N} (hp : IsNormalized q p) : IsNormalized q (Cubes.place e p) := by
  intro x
  change onProj q (relabel e (blockSum (p x) (reference E κ))) = _
  rw [onRelabel, onBlockSum, hp x, onProj_ref, blockSum_ref, relabel_ref]

omit [NeZero (BottData.d 𝕜)] in
theorem normalized_susp {p : Cubes E ι N} (hp : IsNormalized q p) :
    IsNormalized q (Cubes.susp (𝕜 := 𝕜) p) := by
  intro x
  change onProj q (bott (expand 1 (fun i : B 𝕜 => x (.inr i))) (p (fun i => x (.inl i)))) = _
  rw [onBott, hp, bott_ref]

omit [NeZero (BottData.d 𝕜)] in
theorem normalized_advance {p : Family 𝕜 E j a} (hp : IsNormalized q p) :
    IsNormalized q (advance p) := by
  intro x
  have h := (onFamily_advance q p)
  rw [show onFamily q p = GenLoop.const from onCubes_eq_const_of_normalized q hp] at h
  exact (congrArg (fun r : Family 𝕜 Q j (a+1) => r x) h).trans (structure_base _)

omit [NeZero (BottData.d 𝕜)] in
theorem normalized_laterFamily {p : Family 𝕜 E j a} (hp : IsNormalized q p) (h : a ≤ b) :
    IsNormalized q (laterFamily h p) := by
  induction b,h using Nat.le_induction with
  | base => rw [laterFamily_self]; exact hp
  | succ b h ih => rw [laterFamily_succ h p]; exact normalized_advance q ih

variable (s : Q →A[𝕜] E) (hqs : q.comp s = ContinuousAlgHom.id 𝕜 Q)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
include hqs in
theorem sectionProj (p : Proj Q ι) : onProj q (onProj s p) = p := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact DFunLike.congr_fun hqs (p.val i j)

def normalizeProj (v : Proj E ι) : NormalizedProj q (ι ⊕ ι) :=
  ⟨orderedDifference v (onProj s (onProj q v)), by
    rw [onProj_orderedDifference, sectionProj q s hqs, orderedDifference_self]⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem normalizeProj_ref :
    normalizeProj q s hqs (reference E ι) = normalizedReference q := by
  apply Subtype.ext
  change orderedDifference (reference E ι) (onProj s (onProj q (reference E ι))) = _
  rw [onProj_ref, onProj_ref, orderedDifference_self]
  rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem normalizeProj_of_normalized (v : NormalizedProj q ι) :
    (normalizeProj q s hqs v.val).val = blockSum v.val (reference E ι) := by
  change orderedDifference v.val (onProj s (onProj q v.val)) = _
  rw [v.property, onProj_ref, orderedDifference_ref]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem continuous_normalizeProj : Continuous (normalizeProj (ι := ι) q s hqs) :=
  (continuous_orderedDifference continuous_id
    ((onProj_continuous s).comp (onProj_continuous q))).subtype_mk _

def normalizeCube (v : Cubes E ι N) : Cubes E (ι ⊕ ι) N :=
  post (fun x => (normalizeProj q s hqs x).val)
    (continuous_subtype_val.comp (continuous_normalizeProj q s hqs))
    (congrArg Subtype.val (normalizeProj_ref q s hqs)) v

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem normalizeCube_normalized (v : Cubes E ι N) :
    IsNormalized q (normalizeCube q s hqs v) :=
  fun x => (normalizeProj q s hqs (v x)).property

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem normalizeCube_hom_right (v : Cubes E ι N)
    (hv : GenLoop.Homotopic (onCubes q v) GenLoop.const) :
    GenLoop.Homotopic (normalizeCube q s hqs v) (Cubes.right ι v) := by
  obtain ⟨H⟩ := hv
  refine post_hom (fun z => orderedDifference (v z.2) (onProj s (H z)))
    (continuous_orderedDifference (v.val.continuous.comp continuous_snd)
      ((onProj_continuous s).comp H.continuous)) ?_ ?_ ?_
  · intro x
    rw [H.apply_zero]
    rfl
  · intro x
    rw [H.apply_one]
    change orderedDifference (v x) (onProj s (reference Q ι)) = blockSum (v x) (reference E ι)
    rw [onProj_ref, orderedDifference_ref]
  · intro t x hx
    have he : H (t,x) = onCubes q v x := H.prop' t x hx
    rw [he]
    have hp : v x = reference E ι := v.property x hx
    change orderedDifference (v x) (onProj s (onProj q (v x))) = reference E (ι ⊕ ι)
    rw [hp, onProj_ref, onProj_ref, orderedDifference_self]

variable [NeZero (BottData.c 𝕜)]

theorem classAt_const (a : ℕ) :
    classAt (j := j) a (GenLoop.const : Cubes E ι (axis 𝕜 j (a+1))) = 0 := by
  refine size_induction j a (fun b {κ} _ _ (r : Cubes E κ (axis 𝕜 j (b+1))) =>
    r = GenLoop.const → classAt b r = 0) ?_ ?_ _ rfl
  · intro b κ _ _ r hr he
    subst r
    rw [classAt_now b _ hr]
    have hc : Cubes.place (fit hr) (GenLoop.const : Cubes E κ (axis 𝕜 j (b+1))) =
        (GenLoop.const : Family 𝕜 E j b) :=
      GenLoop.ext _ _ fun x => by
        change relabel (fit hr) (blockSum (reference E κ) (reference E _)) = _
        rw [blockSum_ref, relabel_ref]
        rfl
    rw [hc, classOf_const]
  · intro b κ _ _ r ih he
    subst r
    rw [← classAt_susp]
    exact ih (GenLoop.ext _ _ fun x => bott_ref _)

theorem exists_normalized_family (a : ℕ) (v : Cubes E ι (axis 𝕜 j (a+1)))
    (hv : IsNormalized q v) :
    ∃ b, ∃ p : Family 𝕜 E j b, IsNormalized q p ∧ classOf p = classAt a v := by
  refine size_induction j a (fun b {κ} _ _ (r : Cubes E κ (axis 𝕜 j (b+1))) =>
    IsNormalized q r → ∃ c, ∃ p : Family 𝕜 E j c, IsNormalized q p ∧ classOf p = classAt b r)
    ?_ ?_ v hv
  · intro b κ _ _ r hr her
    exact ⟨b, Cubes.place (fit hr) r, normalized_place q _ her, (classAt_now b r hr).symm⟩
  · intro b κ _ _ r ih hr
    obtain ⟨c, p, hp, hc⟩ := ih (normalized_susp q hr)
    exact ⟨c, p, hp, hc.trans (classAt_susp b r)⟩

include hqs in
theorem relativeK_normalized_family (x : TopK.K 𝕜 E j) (hx : TopK.map q j x = 0) :
    ∃ b, ∃ p : Family 𝕜 E j b, IsNormalized q p ∧ classOf p = x := by
  obtain ⟨a, v, rfl⟩ := exists_family x
  rw [map_classOf] at hx
  obtain ⟨b, h, hb⟩ := laterFamily_null (onFamily q v) hx
  rw [← onFamily_laterFamily] at hb
  let l := laterFamily h v
  have hl : GenLoop.Homotopic (onCubes q l) GenLoop.const := hb
  let w := normalizeCube q s hqs l
  have hw : classAt b w = classOf v := by
    rw [classAt_hom b (normalizeCube_hom_right q s hqs l hl),
      ← classAt_expand b (Cubes.Expands.right_block l), classAt_family, classOf_laterFamily]
  obtain ⟨c, r, hr, hc⟩ := exists_normalized_family q b w (normalizeCube_normalized q s hqs l)
  exact ⟨c, r, hr, hc.trans hw⟩

end Bost.Analytic
