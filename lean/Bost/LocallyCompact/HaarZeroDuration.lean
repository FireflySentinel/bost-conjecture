module

public import Bost.LocallyCompact.CosetLabels

@[expose] public section

noncomputable section
open scoped NNReal

namespace Bost.LocallyCompact

namespace Timeline

variable {X : Type*}

theorem sample_extendAt_zero_cons (p : Timeline X) (s t : ℝ) (x : X) (w : ℝ≥0 × X)
    (v : Segments X) : (p.extendAt s ((0,x)::w::v)).sample t = (p.extendAt s (w::v)).sample t := by
  by_cases ht : s ≤ t <;> simp [extendAt,starts,sample,List.foldl_append,ht]

theorem sample_extendAt_terminal_zero (p : Timeline X) {s t : ℝ} (h : t < s) (x : X) :
    (p.extendAt s [(0,x)]).sample t = p.sample t := by
  simp [extendAt,starts,sample,List.foldl_append,not_le_of_gt h]

theorem sample_extendAt_erase_zero (p : Timeline X) (s t : ℝ) (u : Segments X)
    (x : X) (w : ℝ≥0 × X) (v : Segments X) :
    (p.extendAt s (u++(0,x)::w::v)).sample t = (p.extendAt s (u++w::v)).sample t := by
  rw [← extendAt_extendAt,← extendAt_extendAt]
  exact sample_extendAt_zero_cons (p.extendAt s u) (s+u.length) t x w v

variable {G : Type*} [Group G] [MulAction G X]

theorem sample_normalize_erase_zero (p : Timeline X) (h : G) (t : ℝ) (u : Segments X)
    (x : X) (w : ℝ≥0 × X) (v : Segments X) :
    (normalize h (u++(0,x)::w::v : Segments X).length (p.extendAt 0 (u++(0,x)::w::v))).sample t =
      (normalize h (u++w::v : Segments X).length (p.extendAt 0 (u++w::v))).sample t := by
  have hlen : (u++(0,x)::w::v : Segments X).length = (u++w::v : Segments X).length := by
    simp [Segments.length,List.map_append]
  rw [hlen,sample_normalize,sample_normalize,sample_extendAt_erase_zero]

end Timeline

namespace HaarWords

variable {G X : Type*} [Group G] [MulAction G X]

def prefixLabels (o : X) (g : G) : List (HaarLabel G) → List X
  | [] => []
  | u::us => ((g*HaarLabel.groupValue u) • o)::prefixLabels o (g*HaarLabel.groupValue u) us

@[simp] theorem length_prefixLabels (o : X) (g : G) (u : List (HaarLabel G)) :
    (prefixLabels o g u).length = u.length := by
  induction u generalizing g with
  | nil => rfl
  | cons i u ih => simp [prefixLabels,ih]

theorem prefixLabels_append (o : X) (g : G) (v w : List (HaarLabel G)) :
    prefixLabels o g (v++w) =
      prefixLabels o g v ++ prefixLabels o (g*HaarLabel.groupValue (endpoint v)) w := by
  induction v generalizing g with
  | nil => simp [prefixLabels,endpoint]
  | cons x xs ih =>
    simp only [List.cons_append,prefixLabels,ih,endpoint,HaarLabel.groupValue_mul,mul_assoc]

theorem prefixLabels_merge (o : X) (k : G) (v w : List (HaarLabel G)) (g h : HaarLabel G) :
    prefixLabels o k (v++g::h::w) =
      prefixLabels o k v ++ ((k*HaarLabel.groupValue (endpoint v)*HaarLabel.groupValue g) • o) ::
        prefixLabels o (k*HaarLabel.groupValue (endpoint v)) (HaarLabel.mul g h::w) := by
  rw [prefixLabels_append]
  simp only [prefixLabels,HaarLabel.groupValue_mul,mul_assoc]

theorem endpoint_merge (v w : List (HaarLabel G)) (g h : HaarLabel G) :
    endpoint (v++g::h::w) = endpoint (v++HaarLabel.mul g h::w) := by
  simp only [endpoint_append,endpoint,HaarLabel.mul_assoc]

def normalizedWordTimeline (o : X) (p : Timeline X) (w : List (HaarLabel G)) (d : List ℝ≥0) : Timeline X :=
  let v := d.zip (prefixLabels o 1 w)
  Timeline.normalize (HaarLabel.groupValue (endpoint w)) (Timeline.Segments.length v) (p.extendAt 0 v)

theorem normalizedWordTimeline_zero_face (o : X) (p : Timeline X) (before after : List (HaarLabel G))
    (g h : HaarLabel G) (d e : List ℝ≥0) (hlen : d.length = before.length)
    {t : ℝ} (ht : t < 0) :
    (normalizedWordTimeline o p (before++g::h::after) (d++0::e)).sample t =
      (normalizedWordTimeline o p (before++HaarLabel.mul g h::after) (d++e)).sample t := by
  let k := HaarLabel.groupValue (endpoint before)
  let x := (1*k*HaarLabel.groupValue g) • o
  let s := d.zip (prefixLabels o 1 before)
  let w := prefixLabels o (1*k) (HaarLabel.mul g h::after)
  have h₁ : (d++0::e).zip (prefixLabels o 1 (before++g::h::after)) = s++(0,x)::e.zip w := by
    rw [prefixLabels_merge,List.zip_append (by simpa using hlen),List.zip_cons_cons]
  have h₂ : (d++e).zip (prefixLabels o 1 (before++HaarLabel.mul g h::after)) = s++e.zip w := by
    rw [prefixLabels_append,List.zip_append (by simpa using hlen)]
  unfold normalizedWordTimeline
  dsimp only
  rw [h₁,h₂,endpoint_merge]
  cases hh : e.zip w with
  | nil =>
    simp only [List.append_nil]
    have he : Timeline.Segments.length (s++[(0,x)]) = Timeline.Segments.length s := by
      simp [Timeline.Segments.length,List.map_append]
    rw [he,Timeline.sample_normalize,Timeline.sample_normalize,← Timeline.extendAt_extendAt]
    exact congrArg (fun y => (HaarLabel.groupValue (endpoint (before++HaarLabel.mul g h::after)))⁻¹ • y)
      (Timeline.sample_extendAt_terminal_zero (p.extendAt 0 s) (by linarith) x)
  | cons q qs => exact Timeline.sample_normalize_erase_zero p _ t s x q qs

end HaarWords

end Bost.LocallyCompact
