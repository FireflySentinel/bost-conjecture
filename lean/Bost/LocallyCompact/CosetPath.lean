module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.Algebra.MulAction

@[expose] public section

noncomputable section
open Topology
open scoped NNReal

namespace Bost.LocallyCompact

section Geometry

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

def displacement (o : X) (g : G) : ℝ := dist o (g • o)

omit [IsIsometricSMul G X] in
@[simp] theorem displacement_one (o : X) : displacement (G := G) o 1 = 0 := by
  simp [displacement]

omit [IsIsometricSMul G X] in
theorem displacement_nonneg (o : X) (g : G) : 0 ≤ displacement o g := dist_nonneg

theorem displacement_inv (o : X) (g : G) : displacement o g⁻¹ = displacement o g := by
  unfold displacement
  calc
    dist o (g⁻¹ • o) = dist (g • o) (g • (g⁻¹ • o)) := ((isometry_smul X g).dist_eq _ _).symm
    _ = dist o (g • o) := by rw [smul_smul, mul_inv_cancel, one_smul, dist_comm]

theorem displacement_mul_le (o : X) (g h : G) :
    displacement o (g * h) ≤ displacement o g + displacement o h := by
  unfold displacement
  rw [← smul_smul]
  exact (dist_triangle o (g • o) (g • (h • o))).trans_eq
    (congrArg (dist o (g • o) + ·) ((isometry_smul X g).dist_eq _ _))

omit [IsIsometricSMul G X] in
theorem continuous_displacement [TopologicalSpace G] [ContinuousSMul G X] (o : X) :
    Continuous (displacement (G := G) o) :=
  continuous_const.dist (continuous_id.smul continuous_const)

def variationBetween (b e : X) : List X → ℝ
  | [] => dist b e
  | x :: xs => dist b x + variationBetween x e xs

theorem variationBetween_triangle (b x e : X) (v : List X) :
    variationBetween b e v ≤ dist b x + variationBetween x e v := by
  cases v with
  | nil => exact dist_triangle _ _ _
  | cons y ys =>
    change dist b y + variationBetween y e ys ≤ dist b x + (dist x y + variationBetween y e ys)
    rw [← add_assoc]
    exact add_le_add (dist_triangle b x y) le_rfl

theorem variationBetween_sublist (b e : X) {v w : List X} (hv : v.Sublist w) :
    variationBetween b e v ≤ variationBetween b e w := by
  induction hv generalizing b with
  | slnil => exact le_rfl
  | cons x h ih => exact (variationBetween_triangle b x e _).trans (add_le_add le_rfl (ih x))
  | cons_cons x h ih => exact add_le_add le_rfl (ih x)

theorem variationBetween_smul (g : G) (b e : X) (v : List X) :
    variationBetween (g • b) (g • e) (v.map (g • ·)) = variationBetween b e v := by
  induction v generalizing b with
  | nil => exact (isometry_smul X g).dist_eq _ _
  | cons x v ih =>
    simp only [List.map_cons, variationBetween, (isometry_smul X g).dist_eq, ih]

def walkLabels (o : X) (b : G) : List G → List X
  | [] => []
  | g :: gs => ((b * g) • o) :: walkLabels o (b * g) gs

theorem variationBetween_walkLabels (o : X) (b : G) (gs : List G) :
    variationBetween (b • o) ((b * gs.prod) • o) (walkLabels o b gs) =
      (gs.map (displacement o)).sum := by
  induction gs generalizing b with
  | nil => simp [walkLabels, variationBetween]
  | cons g gs ih =>
    simp only [walkLabels, variationBetween, List.prod_cons, List.map_cons, List.sum_cons]
    rw [← mul_assoc, ih, mul_smul]
    rw [(isometry_smul X b).dist_eq]
    rfl

theorem variationBetween_translated_subwalk (o : X) (b k : G) (gs : List G) {v : List X}
    (hv : v.Sublist (walkLabels o b gs)) :
    variationBetween (k • (b • o)) (k • ((b * gs.prod) • o)) (v.map (k • ·)) ≤
      (gs.map (displacement o)).sum := by
  rw [variationBetween_smul, ← variationBetween_walkLabels o b gs]
  exact variationBetween_sublist _ _ hv

end Geometry

structure Timeline (X : Type*) where
  initial : X
  cuts : List (ℝ × X)

namespace Timeline

variable {X G : Type*}

def sample (p : Timeline X) (s : ℝ) : X :=
  p.cuts.foldl (fun x c => if c.1 ≤ s then c.2 else x) p.initial

def shift (t : ℝ) (p : Timeline X) : Timeline X :=
  ⟨p.initial, p.cuts.map (fun c => (c.1+t, c.2))⟩

def act [SMul G X] (g : G) (p : Timeline X) : Timeline X :=
  ⟨g • p.initial, p.cuts.map (fun c => (c.1, g • c.2))⟩

@[simp] theorem sample_shift (p : Timeline X) (t s : ℝ) :
    (p.shift t).sample s = p.sample (s-t) := by
  cases p with
  | mk a cs =>
    induction cs generalizing a with
    | nil => rfl
    | cons c cs ih =>
      have hs : c.1 + t ≤ s ↔ c.1 ≤ s-t := le_sub_iff_add_le.symm
      simpa only [sample, shift, List.map_cons, List.foldl_cons, hs] using
        ih (if c.1 ≤ s-t then c.2 else a)

@[simp] theorem sample_act [SMul G X] (g : G) (p : Timeline X) (s : ℝ) :
    (p.act g).sample s = g • p.sample s := by
  cases p with
  | mk a cs =>
    induction cs generalizing a with
    | nil => rfl
    | cons c cs ih =>
      by_cases h : c.1 ≤ s
      · simpa only [sample, act, List.map_cons, List.foldl_cons, ite_eq_left h] using ih c.2
      · simpa only [sample, act, List.map_cons, List.foldl_cons, ite_eq_right h] using ih a

theorem shift_add (s t : ℝ) (p : Timeline X) : (p.shift s).shift t = p.shift (s+t) := by
  cases p
  simp [shift, List.map_map, Function.comp_def, add_assoc]

theorem act_mul [Monoid G] [MulAction G X] (g h : G) (p : Timeline X) :
    (p.act h).act g = p.act (g*h) := by
  cases p
  simp [act, List.map_map, Function.comp_def, mul_smul]

theorem act_shift [SMul G X] (g : G) (t : ℝ) (p : Timeline X) :
    (p.shift t).act g = (p.act g).shift t := by
  cases p
  simp [act, shift, List.map_map, Function.comp_def]

abbrev Segments (X : Type*) := List (ℝ≥0 × X)

def Segments.length (v : Segments X) : ℝ :=
  (v.map (fun ep => (ep.1 : ℝ))).sum

def Segments.act [SMul G X] (g : G) (v : Segments X) : Segments X :=
  v.map (fun ep => (ep.1,g • ep.2))

@[simp] theorem Segments.length_act [SMul G X] (g : G) (v : Segments X) :
    (v.act g).length = v.length := by simp [Segments.length, Segments.act, List.map_map, Function.comp_def]

@[simp] theorem Segments.length_append (v w : Segments X) : (v ++ w : Segments X).length = v.length + w.length := by
  simp [Segments.length, List.sum_append]

theorem Segments.act_mul [Monoid G] [MulAction G X] (g h : G) (v : Segments X) :
    (v.act h).act g = v.act (g*h) := by
  simp [Segments.act, List.map_map, Function.comp_def, mul_smul]

@[simp] theorem Segments.act_one [Monoid G] [MulAction G X] (v : Segments X) :
    v.act (1 : G) = v := by
  simp [Segments.act]

def starts (s : ℝ) : Segments X → List (ℝ × X)
  | [] => []
  | h::v => (s,h.2) :: starts (s+h.1) v

theorem starts_append (s : ℝ) (v w : Segments X) :
    starts s (v ++ w) = starts s v ++ starts (s+v.length) w := by
  induction v generalizing s with
  | nil => simp [starts, Segments.length]
  | cons a v ih =>
    simp only [starts, List.cons_append, Segments.length, List.map_cons, List.sum_cons]
    rw [ih]
    simp [add_assoc, Segments.length]

theorem starts_shift (s t : ℝ) (v : Segments X) :
    (starts s v).map (fun c => (c.1+t,c.2)) = starts (s+t) v := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih =>
    simp only [starts, List.map_cons, ih]
    rw [add_right_comm s (a.1 : ℝ) t]

theorem starts_act [SMul G X] (g : G) (s : ℝ) (v : Segments X) :
    (starts s v).map (fun c => (c.1,g • c.2)) = starts s (v.act g) := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih => simp [starts, Segments.act, ih]

def extendAt (p : Timeline X) (s : ℝ) (v : Segments X) : Timeline X :=
  ⟨p.initial, p.cuts ++ starts s v⟩

theorem sample_extendAt_independent (p q : Timeline X) (s t : ℝ) (v : Segments X)
    (hv : v ≠ []) (hst : s ≤ t) : (p.extendAt s v).sample t = (q.extendAt s v).sample t := by
  cases v with
  | nil => exact False.elim (hv rfl)
  | cons a rest => simp [extendAt, sample, starts, List.foldl_append, hst]

theorem extendAt_extendAt (p : Timeline X) (s : ℝ) (v w : Segments X) :
    (p.extendAt s v).extendAt (s+v.length) w = p.extendAt s (v++w) := by
  cases p
  simp [extendAt, starts_append, List.append_assoc]

theorem shift_extendAt (p : Timeline X) (s t : ℝ) (v : Segments X) :
    (p.extendAt s v).shift t = (p.shift t).extendAt (s+t) v := by
  cases p
  simp [shift, extendAt, starts_shift]

theorem act_extendAt [SMul G X] (g : G) (p : Timeline X) (s : ℝ) (v : Segments X) :
    (p.extendAt s v).act g = (p.act g).extendAt s (v.act g) := by
  cases p
  simp [act, extendAt, starts_act]

variable [Group G] [MulAction G X]

def normalize (h : G) (T : ℝ) (p : Timeline X) : Timeline X :=
  (p.shift (-T)).act h⁻¹

theorem sample_normalize (h : G) (T s : ℝ) (p : Timeline X) :
    (normalize h T p).sample s = h⁻¹ • p.sample (s+T) := by
  simp [normalize, sub_neg_eq_add]

theorem sample_normalize_long (h : G) (p q : Timeline X) (v : Segments X)
    (hv : 1 < v.length) (s : ℝ) (hs : -1 ≤ s) :
    (normalize h v.length (p.extendAt 0 v)).sample s =
      (normalize h v.length (q.extendAt 0 v)).sample s := by
  rw [sample_normalize, sample_normalize]
  congr 1
  apply sample_extendAt_independent
  · intro he
    rw [he] at hv
    simp [Segments.length] at hv
    exact (not_lt_of_ge zero_le_one) hv
  · calc
      0 ≤ v.length - 1 := sub_nonneg.mpr hv.le
      _ = -1 + v.length := by rw [sub_eq_add_neg, add_comm]
      _ ≤ s + v.length := add_le_add hs le_rfl

theorem normalize_normalize (g h : G) (s t : ℝ) (p : Timeline X) :
    normalize h t (normalize g s p) = normalize (g*h) (s+t) p := by
  simp only [normalize]
  rw [← act_shift, shift_add, act_mul, mul_inv_rev, neg_add]

theorem normalize_extendAt (g : G) (T s : ℝ) (p : Timeline X) (v : Segments X) :
    normalize g T (p.extendAt s v) = (normalize g T p).extendAt (s-T) (v.act g⁻¹) := by
  simp only [normalize]
  rw [shift_extendAt, act_extendAt, sub_eq_add_neg]

theorem normalized_extend_comp (g h : G) (p : Timeline X) (v w : Segments X) :
    normalize h w.length ((normalize g v.length (p.extendAt 0 v)).extendAt 0 w) =
      normalize (g*h) (v.length+w.length) (p.extendAt 0 (v ++ w.act g)) := by
  rw [← show normalize g v.length ((p.extendAt 0 v).extendAt v.length (w.act g)) =
      (normalize g v.length (p.extendAt 0 v)).extendAt 0 w by
    rw [normalize_extendAt, sub_self, Segments.act_mul, inv_mul_cancel, Segments.act_one]]
  rw [normalize_normalize, ← zero_add v.length, extendAt_extendAt]

end Timeline
end Bost.LocallyCompact
