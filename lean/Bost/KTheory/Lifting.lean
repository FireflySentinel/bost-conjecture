module

public import Bost.KTheory.CubeTransfer
public import Bost.Analytic.IdempotentPathLifting
public import Bost.TopK.Shift

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Bost.TopK Bost.Spec Bost.Analytic GenLoop

namespace Bost.KTheory

section Normalized

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {E Q E' Q' : Type*} [NormedRing E] [NormedRing Q] [NormedRing E'] [NormedRing Q']
  [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 Q] [NormedAlgebra 𝕜 E'] [NormedAlgebra 𝕜 Q']
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : Type}

def toN (q : E →A[𝕜] Q) (p : Cubes E ι N) (hp : IsNormalized q p) :
    Ω^ N (NormalizedProj q ι) (normalizedReference q) :=
  ⟨⟨fun x => ⟨p x, hp x⟩, p.val.continuous.subtype_mk _⟩,
    fun x hx => Subtype.ext (p.property x hx)⟩

def NHom (q : E →A[𝕜] Q) (p p' : Cubes E ι N) : Prop :=
  ∃ (hp : IsNormalized q p) (hp' : IsNormalized q p'),
    GenLoop.Homotopic (toN q p hp) (toN q p' hp')

variable {q : E →A[𝕜] Q}

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem NHom.refl {p : Cubes E ι N} (hp : IsNormalized q p) : NHom q p p :=
  ⟨hp, hp, GenLoop.Homotopic.refl _⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem NHom.trans {p p' p'' : Cubes E ι N} (h : NHom q p p') (h' : NHom q p' p'') :
    NHom q p p'' :=
  let ⟨hp, _, hh⟩ := h
  let ⟨_, hp'', hh'⟩ := h'
  ⟨hp, hp'', hh.trans hh'⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem NHom.of_eq {p p' : Cubes E ι N} (hp : IsNormalized q p) (he : p = p') : NHom q p p' :=
  he ▸ NHom.refl hp

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem NHom.of_data {p p' : Cubes E ι N} (H : I × (N → I) → Proj E ι) (hc : Continuous H)
    (hn : ∀ z, onProj q (H z) = reference Q ι) (h0 : ∀ x, H (0, x) = p x)
    (h1 : ∀ x, H (1, x) = p' x)
    (hb : ∀ t x, x ∈ Cube.boundary N → H (t, x) = reference E ι) : NHom q p p' :=
  ⟨fun x => (h0 x) ▸ hn (0, x), fun x => (h1 x) ▸ hn (1, x),
    post_hom (fun z => ⟨H z, hn z⟩) (hc.subtype_mk _) (fun x => Subtype.ext (h0 x))
      (fun x => Subtype.ext (h1 x)) (fun t x hx => Subtype.ext (hb t x hx))⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem NHom.data {p p' : Cubes E ι N} (h : NHom q p p') :
    ∃ H : I × (N → I) → Proj E ι, Continuous H ∧ (∀ z, onProj q (H z) = reference Q ι) ∧
      (∀ x, H (0, x) = p x) ∧ (∀ x, H (1, x) = p' x) ∧
      (∀ t x, x ∈ Cube.boundary N → H (t, x) = reference E ι) := by
  obtain ⟨hp, hp', ⟨H⟩⟩ := h
  refine ⟨fun z => (H z).val, continuous_subtype_val.comp H.continuous,
    fun z => (H z).property, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · exact congrArg Subtype.val (H.apply_zero x)
  · exact congrArg Subtype.val (H.apply_one x)
  · change (H (t, x)).val = _
    rw [H.eq_fst t hx]
    exact p.property x hx

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem NHom.homotopic {p p' : Cubes E ι N} (h : NHom q p p') : GenLoop.Homotopic p p' := by
  obtain ⟨H, hc, -, h0, h1, hb⟩ := h.data
  exact post_hom H hc h0 h1 hb

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem NHom.post {q' : E' →A[𝕜] Q'} (Φ : NormalizedProj q ι → NormalizedProj q' κ)
    (hΦ : Continuous Φ) (hr : Φ (normalizedReference q) = normalizedReference q')
    {p p' : Cubes E ι N} {u u' : Cubes E' κ N} (h : NHom q p p')
    (hu : ∀ x (hx : onProj q (p x) = reference Q ι), (Φ ⟨p x, hx⟩).val = u x)
    (hu' : ∀ x (hx : onProj q (p' x) = reference Q ι), (Φ ⟨p' x, hx⟩).val = u' x) :
    NHom q' u u' := by
  obtain ⟨hp, hp', ⟨H⟩⟩ := h
  refine NHom.of_data (fun z => (Φ (H z)).val) (continuous_subtype_val.comp (hΦ.comp H.continuous))
    (fun z => (Φ (H z)).property) (fun x => ?_) (fun x => ?_) (fun t x hx => ?_)
  · rw [H.apply_zero]
    exact hu x (hp x)
  · rw [H.apply_one]
    exact hu' x (hp' x)
  · have he : H (t, x) = normalizedReference q := (H.prop' t x hx).trans (Subtype.ext (p.property x hx))
    rw [he, hr]
    rfl

end Normalized

section Lift

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {E Q : Type*} [NormedRing E] [NormedRing Q] [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 Q]
  [CompleteSpace E] {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type}

variable (q : E →A[𝕜] Q) (s : Q → E) (hs : Continuous s) (hs₀ : s 0 = 0) (hsq : ∀ a, q (s a) = a)

include hs hs₀ hsq in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem lift_proj_homotopy {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f : I × Z → Proj Q ι) (hf : Continuous f) (a : Z → Proj E ι) (ha : Continuous a)
    (haq : ∀ z, onProj q (a z) = f (0, z)) :
    ∃ F : I × Z → Proj E ι, Continuous F ∧ (∀ z, F (0, z) = a z) ∧ (∀ w, onProj q (F w) = f w) ∧
      ∀ z, (∀ t : I, f (t, z) = f (0, z)) → ∀ t : I, F (t, z) = a z := by
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) E →+* Matrix (ι ⊕ ι) (ι ⊕ ι) Q :=
    q.toAlgHom.toRingHom.mapMatrix
  let L (x : Matrix (ι ⊕ ι) (ι ⊕ ι) Q) : Matrix (ι ⊕ ι) (ι ⊕ ι) E := x.map s
  have hL : Continuous L :=
    continuous_matrix fun i j => hs.comp (continuous_id.matrix_elem i j)
  have hL₀ : L 0 = 0 := Matrix.ext fun i j => hs₀
  have hML (x) : M (L x) = x := Matrix.ext fun i j => hsq (x i j)
  let d : C(I × Z, Matrix (ι ⊕ ι) (ι ⊕ ι) Q) := ⟨fun w => (f w).val, hf.subtype_val⟩
  let a' : C(Z, Matrix (ι ⊕ ι) (ι ⊕ ι) E) := ⟨fun z => (a z).val, ha.subtype_val⟩
  have ha' (z) : M (a' z) = d (0, z) := congrArg Subtype.val (haq z)
  obtain ⟨P, h₀, hP, hq, hr⟩ := lift_compact_idempotent_homotopy M L hL hL₀ hML
    d (fun w => (f w).property) a' (fun z => (a z).property) ha'
  exact ⟨fun w => ⟨P w, hP w⟩, P.continuous.subtype_mk _, fun z => Subtype.ext (h₀ z),
    fun w => Subtype.ext (hq w),
    fun z hz t => Subtype.ext (hr z (fun t => congrArg Subtype.val (hz t)) t)⟩

def join (t : I) (y : Y → I) : Fin 1 ⊕ Y → I := Sum.elim (fun _ => t) y

theorem continuous_join : Continuous fun z : I × (Y → I) => join z.1 z.2 :=
  continuous_pi fun c => match c with
    | .inl _ => continuous_fst
    | .inr i => (continuous_apply i).comp continuous_snd

theorem join_zero_mem (y : Y → I) : join 0 y ∈ Cube.boundary (Fin 1 ⊕ Y) :=
  ⟨.inl 0, Or.inl rfl⟩

theorem join_one_mem (y : Y → I) : join 1 y ∈ Cube.boundary (Fin 1 ⊕ Y) :=
  ⟨.inl 0, Or.inr rfl⟩

theorem join_mem (t : I) {y : Y → I} (hy : y ∈ Cube.boundary Y) :
    join t y ∈ Cube.boundary (Fin 1 ⊕ Y) :=
  let ⟨i, hi⟩ := hy
  ⟨.inr i, hi⟩

structure IsLift (v : Cubes Q ι (Fin 1 ⊕ Y)) (F : I × (Y → I) → Proj E ι) : Prop where
  cont : Continuous F
  zero : ∀ y, F (0, y) = reference E ι
  proj : ∀ t y, onProj q (F (t, y)) = v (join t y)
  bdry : ∀ t y, y ∈ Cube.boundary Y → F (t, y) = reference E ι

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
include hs hs₀ hsq in
theorem exists_lift (v : Cubes Q ι (Fin 1 ⊕ Y)) : ∃ F, IsLift q v F := by
  obtain ⟨F, hc, h0, hq, hr⟩ := lift_proj_homotopy q s hs hs₀ hsq (Z := Y → I)
    (fun z => v (join z.1 z.2)) (v.val.continuous.comp continuous_join)
    (fun _ => reference E ι) continuous_const
    (fun y => (onProj_ref q).trans (v.property _ (join_zero_mem y)).symm)
  refine ⟨F, hc, h0, fun t y => hq (t, y), fun t y hy => ?_⟩
  exact hr y (fun t => (v.property _ (join_mem t hy)).trans (v.property _ (join_mem 0 hy)).symm) t

variable {q}

def endCube {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι} (hF : IsLift q v F) :
    Cubes E ι Y :=
  ⟨⟨fun y => F (1, y), hF.cont.comp (continuous_const.prodMk continuous_id)⟩,
    fun y hy => hF.bdry 1 y hy⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem endCube_normalized {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) : IsNormalized q (endCube hF) :=
  fun y => (hF.proj 1 y).trans (v.property _ (join_one_mem y))

def backForth (u : I) : I := Set.projIcc 0 1 zero_le_one |1 - 2 * (u : ℝ)|

def foldTime (z : I × I) : I := ⟨max |1 - 2 * (z.2 : ℝ)| z.1, by
  constructor
  · exact le_max_of_le_right z.1.2.1
  · refine max_le ?_ z.1.2.2
    rw [abs_le]
    constructor <;> linarith [z.2.2.1, z.2.2.2]⟩

theorem continuous_foldTime : Continuous foldTime :=
  ((continuous_const.sub (continuous_const.mul
    (continuous_subtype_val.comp continuous_snd))).abs.max
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem foldTime_zero (u : I) : foldTime (0, u) = backForth u := by
  apply Subtype.ext
  have h : |1 - 2 * (u : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [u.2.1, u.2.2]
  change max |1 - 2 * (u : ℝ)| 0 = (Set.projIcc 0 1 zero_le_one |1 - 2 * (u : ℝ)| : ℝ)
  rw [max_eq_left (abs_nonneg _), Set.projIcc_of_mem _ ⟨abs_nonneg _, h⟩]

theorem foldTime_one_left (u : I) : foldTime (1, u) = 1 := by
  apply Subtype.ext
  change max |1 - 2 * (u : ℝ)| 1 = 1
  refine max_eq_right ?_
  rw [abs_le]
  constructor <;> linarith [u.2.1, u.2.2]

theorem foldTime_zero_right (s : I) : foldTime (s, 0) = 1 := by
  apply Subtype.ext
  change max |1 - 2 * (0 : ℝ)| s = 1
  norm_num
  exact s.2.2

theorem foldTime_one_right (s : I) : foldTime (s, 1) = 1 := by
  apply Subtype.ext
  change max |1 - 2 * (1 : ℝ)| s = 1
  norm_num
  exact s.2.2

def firstHalf (u : I) : I := Set.projIcc 0 1 zero_le_one (1 - 2 * (u : ℝ))

def secondHalf (u : I) : I := Set.projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)

theorem firstHalf_zero : firstHalf 0 = 1 := by
  have h : (1 : ℝ) - 2 * ((0 : I) : ℝ) = 1 := by norm_num
  unfold firstHalf
  rw [h, Set.projIcc_right]
  rfl

theorem secondHalf_one : secondHalf 1 = 1 := by
  have h : 2 * ((1 : I) : ℝ) - 1 = 1 := by norm_num
  unfold secondHalf
  rw [h, Set.projIcc_right]
  rfl

theorem firstHalf_half {u : I} (hu : (u : ℝ) = 1 / 2) : firstHalf u = 0 := by
  have h : (1 : ℝ) - 2 * (u : ℝ) = 0 := by rw [hu]; norm_num
  unfold firstHalf
  rw [h, Set.projIcc_left]
  rfl

theorem secondHalf_half {u : I} (hu : (u : ℝ) = 1 / 2) : secondHalf u = 0 := by
  have h : 2 * (u : ℝ) - 1 = 0 := by rw [hu]; norm_num
  unfold secondHalf
  rw [h, Set.projIcc_left]
  rfl

theorem backForth_first {u : I} (hu : (u : ℝ) ≤ 1 / 2) : backForth u = firstHalf u := by
  unfold backForth firstHalf
  rw [abs_of_nonneg (by linarith)]

theorem backForth_second {u : I} (hu : ¬ (u : ℝ) ≤ 1 / 2) : backForth u = secondHalf u := by
  unfold backForth secondHalf
  rw [abs_of_nonpos (by linarith)]
  congr 1
  ring

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
include hs hs₀ hsq in
theorem lift_unique {v : Cubes Q ι (Fin 1 ⊕ Y)} {F F' : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) (hF' : IsLift q v F') : NHom q (endCube hF) (endCube hF') := by
  let P : I × (Y → I) → Proj E ι := fun z =>
    if (z.1 : ℝ) ≤ 1 / 2 then F (firstHalf z.1, z.2) else F' (secondHalf z.1, z.2)
  have hP : Continuous P := by
    refine Continuous.if_le (hF.cont.comp ((continuous_projIcc.comp (continuous_const.sub
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).prodMk continuous_snd))
      (hF'.cont.comp ((continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro z hz
    rw [firstHalf_half hz, secondHalf_half hz, hF.zero, hF'.zero]
  have hPq : ∀ z : I × (Y → I), onProj q (P z) = v (join (foldTime (0, z.1)) z.2) := by
    intro z
    rw [foldTime_zero]
    change onProj q (if (z.1 : ℝ) ≤ 1 / 2 then _ else _) = _
    split
    · rename_i h
      rw [hF.proj, backForth_first h]
    · rename_i h
      rw [hF'.proj, backForth_second h]
  obtain ⟨G, hG, hG0, hGq, hGs⟩ := lift_proj_homotopy q s hs hs₀ hsq (Z := I × (Y → I))
    (fun w => v (join (foldTime (w.1, w.2.1)) w.2.2))
    (v.val.continuous.comp (continuous_join.comp ((continuous_foldTime.comp
      (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)))
    P hP hPq
  have hend0 : ∀ y, P (0, y) = F (1, y) := by
    intro y
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_left (by norm_num), firstHalf_zero]
  have hend1 : ∀ y, P (1, y) = F' (1, y) := by
    intro y
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_right (by norm_num), secondHalf_one]
  refine NHom.of_data (fun z => G (1, z)) (hG.comp (continuous_const.prodMk continuous_id))
    (fun z => ?_) (fun y => ?_) (fun y => ?_) (fun t y hy => ?_)
  · rw [hGq]
    change v (join (foldTime (1, z.1)) z.2) = _
    rw [foldTime_one_left]
    exact v.property _ (join_one_mem _)
  · rw [hGs (0, y) (fun t => by
      change v (join (foldTime (t, 0)) y) = v (join (foldTime (0, 0)) y)
      rw [foldTime_zero_right, foldTime_zero_right]) 1]
    exact hend0 y
  · rw [hGs (1, y) (fun t => by
      change v (join (foldTime (t, 1)) y) = v (join (foldTime (0, 1)) y)
      rw [foldTime_one_right, foldTime_one_right]) 1]
    exact hend1 y
  · rw [hGs (t, y) (fun r => by
      change v (join (foldTime (r, t)) y) = v (join (foldTime (0, t)) y)
      exact (v.property _ (join_mem _ hy)).trans (v.property _ (join_mem _ hy)).symm) 1]
    change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
    split
    · exact hF.bdry _ y hy
    · exact hF'.bdry _ y hy

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
include hs hs₀ hsq in
theorem lift_hom {v v' : Cubes Q ι (Fin 1 ⊕ Y)} (hv : GenLoop.Homotopic v v')
    {F F' : I × (Y → I) → Proj E ι} (hF : IsLift q v F) (hF' : IsLift q v' F') :
    NHom q (endCube hF) (endCube hF') := by
  obtain ⟨H⟩ := hv
  obtain ⟨G, hG, hG0, hGq, hGs⟩ := lift_proj_homotopy q s hs hs₀ hsq (Z := I × (Y → I))
    (fun w => H (w.2.1, join w.1 w.2.2))
    (H.continuous.comp (continuous_snd.fst.prodMk (continuous_join.comp
      (continuous_fst.prodMk continuous_snd.snd))))
    (fun _ => reference E ι) continuous_const
    (fun z => by
      change onProj q (reference E ι) = H (z.1, join 0 z.2)
      rw [onProj_ref, H.eq_fst z.1 (join_zero_mem z.2)]
      exact (v.property _ (join_zero_mem z.2)).symm)
  have hst : ∀ (r : I) (y : Y → I), y ∈ Cube.boundary Y → ∀ t : I, G (t, (r, y)) = reference E ι := by
    intro r y hy t
    refine hGs (r, y) (fun t => ?_) t
    change H (r, join t y) = H (r, join 0 y)
    rw [H.eq_fst r (join_mem t hy), H.eq_fst r (join_mem 0 hy)]
    exact (v.property _ (join_mem t hy)).trans (v.property _ (join_mem 0 hy)).symm
  have hL0 : IsLift q v (fun z => G (z.1, (0, z.2))) :=
    ⟨hG.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
      fun y => hG0 (0, y), fun t y => (hGq (t, (0, y))).trans (H.apply_zero _),
      fun t y hy => hst 0 y hy t⟩
  have hL1 : IsLift q v' (fun z => G (z.1, (1, z.2))) :=
    ⟨hG.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
      fun y => hG0 (1, y), fun t y => (hGq (t, (1, y))).trans (H.apply_one _),
      fun t y hy => hst 1 y hy t⟩
  have hmid : NHom q (endCube hL0) (endCube hL1) := by
    refine NHom.of_data (fun z => G (1, z)) (hG.comp (continuous_const.prodMk continuous_id))
      (fun z => ?_) (fun y => rfl) (fun y => rfl) (fun t y hy => hst t y hy 1)
    rw [hGq]
    change H (z.1, join 1 z.2) = _
    rw [H.eq_fst z.1 (join_one_mem z.2)]
    exact v.property _ (join_one_mem z.2)
  exact ((lift_unique s hs hs₀ hsq hF hL0).trans hmid).trans (lift_unique s hs hs₀ hsq hL1 hF')

section Ops

variable {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem IsLift.place {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) (e : ι ⊕ α ≃ κ) :
    IsLift q (Cubes.place e v) (fun z => relabel e (blockSum (F z) (reference E α))) where
  cont := (continuous_relabel e).comp (continuous_blockSum hF.cont continuous_const)
  zero y := by rw [hF.zero, blockSum_ref, relabel_ref]
  proj t y := by
    rw [onRelabel, onBlockSum, hF.proj, onProj_ref]
    rfl
  bdry t y hy := by rw [hF.bdry t y hy, blockSum_ref, relabel_ref]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem endCube_place {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) (e : ι ⊕ α ≃ κ) :
    endCube (hF.place e) = Cubes.place e (endCube hF) := GenLoop.ext _ _ fun _ => rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem IsLift.right {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) (α : Type) [Fintype α] [DecidableEq α] :
    IsLift q (Cubes.right α v) (fun z => blockSum (F z) (reference E α)) where
  cont := continuous_blockSum hF.cont continuous_const
  zero y := by rw [hF.zero, blockSum_ref]
  proj t y := by
    rw [onBlockSum, hF.proj, onProj_ref]
    rfl
  bdry t y hy := by rw [hF.bdry t y hy, blockSum_ref]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem IsLift.map {E' Q' : Type*} [NormedRing E'] [NormedRing Q'] [NormedAlgebra 𝕜 E']
    [NormedAlgebra 𝕜 Q'] {q' : E' →A[𝕜] Q'} (ψ : E →A[𝕜] E') (χ : Q →A[𝕜] Q')
    (hsq : q'.comp ψ = χ.comp q) {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) : IsLift q' (onCubes χ v) (fun z => onProj ψ (F z)) where
  cont := (onProj_continuous ψ).comp hF.cont
  zero y := by rw [hF.zero, onProj_ref]
  proj t y := by
    rw [onProj_square q q' ψ χ hsq, hF.proj]
    rfl
  bdry t y hy := by rw [hF.bdry t y hy, onProj_ref]

omit [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem IsLift.susp {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) :
    IsLift q (Bost.Period.changeAxes (Equiv.sumAssoc (Fin 1) Y (B 𝕜)) (Cubes.susp (𝕜 := 𝕜) v))
      (fun z : I × (Y ⊕ B 𝕜 → I) =>
        bott (expand 1 (fun i : B 𝕜 => z.2 (.inr i))) (F (z.1, fun i => z.2 (.inl i)))) where
  cont := continuous_bott (hF.cont.comp (continuous_fst.prodMk
      (continuous_pi fun i => (continuous_apply _).comp continuous_snd)))
    (cont_expand continuous_const (continuous_pi fun i => (continuous_apply _).comp continuous_snd))
  zero y := by rw [hF.zero, bott_ref]
  proj t y := by
    rw [onBott, hF.proj]
    change _ = bott _ (v (fun i => join t y (Equiv.sumAssoc (Fin 1) Y (B 𝕜) (.inl i))))
    congr 2
    funext c
    rcases c with c | c <;> rfl
  bdry t y hy := by
    obtain ⟨c, hc⟩ := hy
    rcases c with c | c
    · rw [hF.bdry t _ ⟨c, hc⟩, bott_ref]
    · exact bott_outer (expand_boundary zero_le_one ⟨c, hc⟩) _

omit [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem endCube_susp {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) : endCube hF.susp = Cubes.susp (𝕜 := 𝕜) (endCube hF) :=
  GenLoop.ext _ _ fun _ => rfl

def slice {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι} (hF : IsLift q v F) (t : I) :
    Cubes E ι Y :=
  ⟨⟨fun y => F (t, y), hF.cont.comp (continuous_const.prodMk continuous_id)⟩,
    fun y hy => hF.bdry t y hy⟩

theorem join_update [DecidableEq Y] (t : I) (y : Y → I) (i : Y) (a : I) :
    join t (Function.update y i a) = Function.update (join t y) (.inr i) a := by
  funext c
  rcases c with c | c
  · rw [Function.update_of_ne Sum.inl_ne_inr]
    rfl
  · by_cases h : c = i
    · subst h
      rw [Function.update_self]
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (fun h' => h (Sum.inr_injective h'))]
      exact Function.update_of_ne h _ _

theorem transAt_left {X : Type*} [TopologicalSpace X] {x₀ : X} {N : Type} [DecidableEq N] (i : N)
    (f g : Ω^ N X x₀) (y : N → I) (h : (y i : ℝ) ≤ 1 / 2) :
    transAt i f g y = f (Function.update y i (Set.projIcc 0 1 zero_le_one (2 * y i))) := by
  simp only [transAt, GenLoop.coe_copy]
  exact ite_eq_left h

theorem transAt_right {X : Type*} [TopologicalSpace X] {x₀ : X} {N : Type} [DecidableEq N] (i : N)
    (f g : Ω^ N X x₀) (y : N → I) (h : ¬ (y i : ℝ) ≤ 1 / 2) :
    transAt i f g y = g (Function.update y i (Set.projIcc 0 1 zero_le_one (2 * y i - 1))) := by
  simp only [transAt, GenLoop.coe_copy]
  exact ite_eq_right h

theorem continuous_update_proj [DecidableEq Y] (i : Y) (c : ℝ) :
    Continuous fun z : I × (Y → I) =>
      Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * z.2 i - c)) := by
  refine continuous_pi fun k => ?_
  by_cases h : k = i
  · subst h
    simp only [Function.update_self]
    exact continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd))).sub continuous_const)
  · simp only [Function.update_of_ne h]
    exact (continuous_apply k).comp continuous_snd

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem IsLift.trans [DecidableEq Y] (i : Y) {v v' : Cubes Q ι (Fin 1 ⊕ Y)}
    {F F' : I × (Y → I) → Proj E ι} (hF : IsLift q v F) (hF' : IsLift q v' F') :
    IsLift q (transAt (.inr i) v v') (fun z => transAt i (slice hF z.1) (slice hF' z.1) z.2) where
  cont := by
    have he : (fun z : I × (Y → I) => transAt i (slice hF z.1) (slice hF' z.1) z.2) =
        fun z => if ((z.2 i : I) : ℝ) ≤ 1 / 2
          then F (z.1, Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * z.2 i - 0)))
          else F' (z.1, Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * z.2 i - 1))) := by
      funext z
      by_cases h : ((z.2 i : I) : ℝ) ≤ 1 / 2
      · rw [transAt_left _ _ _ _ h, ite_eq_left h, sub_zero]
        rfl
      · rw [transAt_right _ _ _ _ h, ite_eq_right h]
        rfl
    rw [he]
    refine Continuous.if_le (hF.cont.comp (continuous_fst.prodMk (continuous_update_proj i 0)))
      (hF'.cont.comp (continuous_fst.prodMk (continuous_update_proj i 1)))
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)) continuous_const ?_
    intro z hz
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * z.2 i - 0) = 1 := by
      have e : (2 : ℝ) * (1 / 2) - 0 = 1 := by norm_num
      rw [hz, e, Set.projIcc_right]
      rfl
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * z.2 i - 1) = 0 := by
      have e : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      rw [hz, e, Set.projIcc_left]
      rfl
    change F (z.1, _) = F' (z.1, _)
    rw [hF.bdry _ _ ⟨i, Or.inr (by rw [Function.update_self, h1])⟩,
      hF'.bdry _ _ ⟨i, Or.inl (by rw [Function.update_self, h0])⟩]
  zero y := by
    by_cases h : (y i : ℝ) ≤ 1 / 2
    · rw [transAt_left _ _ _ _ h]
      exact hF.zero _
    · rw [transAt_right _ _ _ _ h]
      exact hF'.zero _
  proj t y := by
    by_cases h : (y i : ℝ) ≤ 1 / 2
    · rw [transAt_left _ _ _ _ h, transAt_left (Sum.inr i : Fin 1 ⊕ Y) v v' (join t y) h]
      refine (hF.proj _ _).trans ?_
      rw [join_update]
      rfl
    · rw [transAt_right _ _ _ _ h, transAt_right (Sum.inr i : Fin 1 ⊕ Y) v v' (join t y) h]
      refine (hF'.proj _ _).trans ?_
      rw [join_update]
      rfl
  bdry t y hy := (transAt i (slice hF t) (slice hF' t)).property y hy

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem endCube_trans [DecidableEq Y] (i : Y) {v v' : Cubes Q ι (Fin 1 ⊕ Y)}
    {F F' : I × (Y → I) → Proj E ι} (hF : IsLift q v F) (hF' : IsLift q v' F') :
    endCube (hF.trans i hF') = transAt i (endCube hF) (endCube hF') := GenLoop.ext _ _ fun _ => rfl


omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem isLift_onCubes (W : Cubes E ι (Fin 1 ⊕ Y)) :
    IsLift q (onCubes q W) (fun z => W (join z.1 z.2)) where
  cont := W.val.continuous.comp continuous_join
  zero y := W.property _ (join_zero_mem y)
  proj _ _ := rfl
  bdry t _ hy := W.property _ (join_mem t hy)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem endCube_onCubes (W : Cubes E ι (Fin 1 ⊕ Y)) :
    endCube (isLift_onCubes (q := q) W) = GenLoop.const :=
  GenLoop.ext _ _ fun y => W.property _ (join_one_mem y)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem endCube_null {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) : GenLoop.Homotopic (endCube hF) GenLoop.const :=
  post_hom (fun z => F (unitInterval.symm z.1, z.2))
    (hF.cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
    (fun y => by
      change F (unitInterval.symm 0, y) = F (1, y)
      rw [unitInterval.symm_zero])
    (fun y => by
      change F (unitInterval.symm 1, y) = reference E ι
      rw [unitInterval.symm_one]
      exact hF.zero y)
    (fun t y hy => hF.bdry _ y hy)

theorem update_inl [DecidableEq Y] (z : Fin 1 ⊕ Y → I) (a : I) :
    Function.update z (.inl 0) a = join a (fun i => z (.inr i)) := by
  funext c
  rcases c with c | c
  · rw [Fin.fin_one_eq_zero c, Function.update_self]
    rfl
  · rw [Function.update_of_ne Sum.inr_ne_inl]
    rfl

def concatCube {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι} (hF : IsLift q v F)
    (H : I × (Y → I) → Proj E ι) (hc : Continuous H) (h0 : ∀ y, H (0, y) = F (1, y))
    (h1 : ∀ y, H (1, y) = reference E ι)
    (hb : ∀ t y, y ∈ Cube.boundary Y → H (t, y) = reference E ι) : Cubes E ι (Fin 1 ⊕ Y) :=
  ⟨⟨fun z => if ((z (.inl 0) : I) : ℝ) ≤ 1 / 2
      then F (Set.projIcc 0 1 zero_le_one (2 * z (.inl 0) - 0), fun i => z (.inr i))
      else H (Set.projIcc 0 1 zero_le_one (2 * z (.inl 0) - 1), fun i => z (.inr i)), by
    refine Continuous.if_le (hF.cont.comp ?_) (hc.comp ?_)
      (continuous_subtype_val.comp (continuous_apply _)) continuous_const ?_
    · exact (continuous_projIcc.comp ((continuous_const.mul
        (continuous_subtype_val.comp (continuous_apply _))).sub continuous_const)).prodMk
        (continuous_pi fun i => continuous_apply _)
    · exact (continuous_projIcc.comp ((continuous_const.mul
        (continuous_subtype_val.comp (continuous_apply _))).sub continuous_const)).prodMk
        (continuous_pi fun i => continuous_apply _)
    · intro z hz
      have e1 : (2 : ℝ) * (1 / 2) - 0 = 1 := by norm_num
      have e0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      change F (Set.projIcc 0 1 zero_le_one (2 * ((z (.inl 0) : I) : ℝ) - 0), _) =
        H (Set.projIcc 0 1 zero_le_one (2 * ((z (.inl 0) : I) : ℝ) - 1), _)
      rw [hz, e1, e0, Set.projIcc_left, Set.projIcc_right]
      exact (h0 _).symm⟩, by
    rintro z ⟨c, hc⟩
    change (if ((z (.inl 0) : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rcases c with c | c
    · rw [Fin.fin_one_eq_zero c] at hc
      rcases hc with hc | hc
      · rw [hc, ite_eq_left (by norm_num)]
        have e : (2 : ℝ) * ((0 : I) : ℝ) - 0 = 0 := by norm_num
        rw [e, Set.projIcc_left]
        exact hF.zero _
      · rw [hc, ite_eq_right (by norm_num)]
        have e : (2 : ℝ) * ((1 : I) : ℝ) - 1 = 1 := by norm_num
        rw [e, Set.projIcc_right]
        exact h1 _
    · split
      · exact hF.bdry _ _ ⟨c, hc⟩
      · exact hb _ _ ⟨c, hc⟩⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem concatCube_left {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) (H : I × (Y → I) → Proj E ι) (hc : Continuous H)
    (h0 : ∀ y, H (0, y) = F (1, y)) (h1 : ∀ y, H (1, y) = reference E ι)
    (hb : ∀ t y, y ∈ Cube.boundary Y → H (t, y) = reference E ι) (z : Fin 1 ⊕ Y → I)
    (h : ((z (.inl 0) : I) : ℝ) ≤ 1 / 2) :
    concatCube hF H hc h0 h1 hb z =
      F (Set.projIcc 0 1 zero_le_one (2 * z (.inl 0) - 0), fun i => z (.inr i)) :=
  ite_eq_left h

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem concatCube_right {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) (H : I × (Y → I) → Proj E ι) (hc : Continuous H)
    (h0 : ∀ y, H (0, y) = F (1, y)) (h1 : ∀ y, H (1, y) = reference E ι)
    (hb : ∀ t y, y ∈ Cube.boundary Y → H (t, y) = reference E ι) (z : Fin 1 ⊕ Y → I)
    (h : ¬ ((z (.inl 0) : I) : ℝ) ≤ 1 / 2) :
    concatCube hF H hc h0 h1 hb z =
      H (Set.projIcc 0 1 zero_le_one (2 * z (.inl 0) - 1), fun i => z (.inr i)) :=
  ite_eq_right h

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem onCubes_concatCube [DecidableEq Y] {v : Cubes Q ι (Fin 1 ⊕ Y)} {F : I × (Y → I) → Proj E ι}
    (hF : IsLift q v F) (H : I × (Y → I) → Proj E ι) (hc : Continuous H)
    (h0 : ∀ y, H (0, y) = F (1, y)) (h1 : ∀ y, H (1, y) = reference E ι)
    (hb : ∀ t y, y ∈ Cube.boundary Y → H (t, y) = reference E ι)
    (hq : ∀ w, onProj q (H w) = reference Q ι) :
    onCubes q (concatCube hF H hc h0 h1 hb) = transAt (.inl 0) v GenLoop.const := by
  apply GenLoop.ext
  intro z
  change onProj q (concatCube hF H hc h0 h1 hb z) = _
  by_cases h : ((z (.inl 0) : I) : ℝ) ≤ 1 / 2
  · rw [concatCube_left hF H hc h0 h1 hb z h, transAt_left _ _ _ _ h, hF.proj, update_inl, sub_zero]
  · rw [concatCube_right hF H hc h0 h1 hb z h, transAt_right _ _ _ _ h, hq]
    rfl


def revCube (H : I × (Y → I) → Proj E ι) (hc : Continuous H)
    (h0 : ∀ y, onProj q (H (0, y)) = reference Q ι) (h1 : ∀ y, H (1, y) = reference E ι)
    (hb : ∀ t y, y ∈ Cube.boundary Y → H (t, y) = reference E ι) : Cubes Q ι (Fin 1 ⊕ Y) :=
  ⟨⟨fun z => onProj q (H (unitInterval.symm (z (.inl 0)), fun i => z (.inr i))),
    (onProj_continuous q).comp (hc.comp ((unitInterval.continuous_symm.comp
      (continuous_apply (Sum.inl 0 : Fin 1 ⊕ Y))).prodMk
      (continuous_pi fun i => continuous_apply (Sum.inr i : Fin 1 ⊕ Y))))⟩, by
    rintro z ⟨c, hc'⟩
    change onProj q (H (unitInterval.symm (z (.inl 0)), fun i => z (.inr i))) = _
    rcases c with c | c
    · rw [Fin.fin_one_eq_zero c] at hc'
      rcases hc' with hc' | hc'
      · rw [hc', unitInterval.symm_zero, h1, onProj_ref]
      · rw [hc', unitInterval.symm_one]
        exact h0 _
    · rw [hb _ _ ⟨c, hc'⟩, onProj_ref]⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem isLift_rev (H : I × (Y → I) → Proj E ι) (hc : Continuous H)
    (h0 : ∀ y, onProj q (H (0, y)) = reference Q ι) (h1 : ∀ y, H (1, y) = reference E ι)
    (hb : ∀ t y, y ∈ Cube.boundary Y → H (t, y) = reference E ι) :
    IsLift q (revCube H hc h0 h1 hb) (fun z => H (unitInterval.symm z.1, z.2)) where
  cont := hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  zero y := by
    change H (unitInterval.symm 0, y) = _
    rw [unitInterval.symm_zero, h1]
  proj _ _ := rfl
  bdry _ y hy := hb _ y hy

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace E] in
theorem endCube_rev (H : I × (Y → I) → Proj E ι) (hc : Continuous H)
    (h0 : ∀ y, onProj q (H (0, y)) = reference Q ι) (h1 : ∀ y, H (1, y) = reference E ι)
    (hb : ∀ t y, y ∈ Cube.boundary Y → H (t, y) = reference E ι) (y : Y → I) :
    endCube (isLift_rev H hc h0 h1 hb) y = H (0, y) := by
  change H (unitInterval.symm 1, y) = _
  rw [unitInterval.symm_one]

end Ops

end Lift

end Bost.KTheory
