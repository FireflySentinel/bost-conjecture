import Bost.An.Channel.Score

/-! # Finite families of coefficient functions -/
noncomputable section
namespace Bost.An

namespace Pattern
variable {α β γ δ ι : Type*} {f : α → β} {g : α → γ}

theorem const (b : β) : Pattern (fun _ : α => b) := Set.finite_range_const

theorem pre (hf : Pattern f) (h : δ → α) : Pattern fun d => f (h d) :=
  Set.Finite.subset hf fun _ ⟨_,hd⟩ => ⟨_,hd⟩

theorem post (hf : Pattern f) (h : β → δ) : Pattern fun x => h (f x) :=
  (Set.Finite.image h hf).subset fun _ ⟨x,hx⟩ => ⟨_,⟨x,rfl⟩,hx⟩

theorem pair (hf : Pattern f) (hg : Pattern g) (h : β → γ → δ) :
    Pattern fun x => h (f x) (g x) :=
  ((Set.Finite.prod hf hg).image fun p => h p.1 p.2).subset fun _ ⟨x,hx⟩ =>
    ⟨(f x,g x),⟨⟨x,rfl⟩,⟨x,rfl⟩⟩,hx⟩

theorem switch {p : α → Prop} [DecidablePred p] {g : α → β}
    (hf : Pattern f) (hg : Pattern g) : Pattern fun x => if p x then f x else g x :=
  Set.finite_range_ite hf hg

theorem pi [Finite ι] {F : α → ι → β} (h : ∀ i, Pattern fun x => F x i) : Pattern F := by
  let S := fun i => Set.range (fun x => F x i)
  exact (Set.Finite.pi (t := S) h).subset fun _ ⟨x,hx⟩ i _ => ⟨x,by rw [← hx]⟩

theorem sum [AddCommMonoid β] (s : Finset ι) {F : α → ι → β}
    (h : ∀ i ∈ s, Pattern fun x => F x i) : Pattern fun x => ∑ i ∈ s, F x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α:=α) (0 : β))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).pair (ih (fun j hj => h j (by simp [hj]))) (· + ·)

theorem finsum {F : α → β → ι → ℝ} (hs : Covered F)
    (h : ∀ i : α → ι, Pattern fun x t => F x t (i x)) :
    Pattern fun x t => ∑ᶠ i, F x t i := by
  classical
  obtain ⟨s,hs⟩ := hs
  have ha (s : Finset (α → ι)) :
      Pattern fun x t => ∑ i ∈ s.image (· x), F x t i := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (α:=α) (fun _ : β => (0:ℝ)))
    | @insert i s hi ih =>
      have e : (fun x t => ∑ j ∈ (insert i s).image (· x), F x t j) =
          fun x => if i x ∈ s.image (· x) then (fun t => ∑ j ∈ s.image (· x), F x t j)
            else fun t => F x t (i x) + ∑ j ∈ s.image (· x), F x t j := by
        funext x t
        rw [Finset.image_insert]
        split
        · rename_i he; rw [Finset.insert_eq_of_mem he]
        · rename_i he; rw [Finset.sum_insert he]
      rw [e]
      exact ih.switch ((h i).pair ih (fun a b t => a t + b t))
  convert ha s using 1
  funext x t
  exact finsum_eq_sum_of_support_subset _ fun i hi => Finset.mem_image.mpr (hs x t i hi)

variable {H : Type} [Group H] {L : WordLen H} {r : ℕ}

theorem tent_len (L : WordLen H) (hr : 0 < r) (x : α → H) :
    Pattern fun a => tent r (L.len (x a)) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine (((Set.finite_Iic (2*r)).image fun i : ℕ => tent r i).insert 0).subset ?_
  rintro _ ⟨a,rfl⟩
  by_cases he : tent r (L.len (x a)) = 0
  · exact Or.inl he
  exact Or.inr ⟨_,by exact_mod_cast (lt_of_tent hr' he).le,rfl⟩

end Pattern

variable {H : Type} [Group H] {L : WordLen H} {α β ι : Type}
  {P : α → β → H →₀ ℝ}

theorem probes_of_support (L : WordLen H)
    (hS : Covered fun x t y => P x t y)
    (h : ∀ y : α → H, Pattern fun x t => P x t (y x)) : Probes L P := by
  classical
  obtain ⟨s,hs⟩ := hS
  constructor
  · intro r hr y
    have he : (fun x t => score L r (P x t) (y x)) =
        fun x t => ∑ᶠ i, P x t i * tent r (L.len (i⁻¹ * y x)) := by
      funext x t
      rw [score_eq,lin_eq_sum _ (Finset.Subset.refl (P x t).support)]
      symm
      exact finsum_eq_sum_of_support_subset _ fun i hi =>
        Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hi)
    rw [he]
    exact Pattern.finsum ⟨s,fun x t i hi => hs x t i (left_ne_zero_of_mul hi)⟩
      fun i => (h i).pair (Pattern.tent_len L hr fun x => (i x)⁻¹ * y x) (fun f z t => f t*z)
  · intro r hr
    refine ⟨(s ×ˢ ballF L (2*r)).image (fun p x => p.1 x * p.2),?_⟩
    intro x t y hy
    change score L r (P x t) y ≠ 0 at hy
    rw [score_eq,lin_eq_sum _ (Finset.Subset.refl (P x t).support)] at hy
    obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨g,hg,he⟩ := hs x t i (Finsupp.mem_support_iff.mp hi)
    have hl := lt_of_tent (show (0:ℝ) < r by exact_mod_cast hr) (right_ne_zero_of_mul hn)
    refine ⟨_,Finset.mem_image.mpr ⟨(g,i⁻¹*y),Finset.mem_product.mpr
      ⟨hg,(mem_ballF L).mpr (by exact_mod_cast hl.le)⟩,rfl⟩,?_⟩
    simp [he]

end Bost.An

namespace Bost.An
theorem pattern_centre {H : Type} [Group H] (L : WordLen H) {r : ℕ} (hr : 0 < r)
    (θ ρ : ℝ → ℝ) (hθ : θ 0 = 0) :
    PatternField L fun P y =>
      let s := ∑ᶠ z, θ (score L r P z)
      θ (score L r P y) * (s + ρ s)⁻¹ := by
  intro α β P hp
  obtain ⟨s,hs⟩ := hp.cover _ hr
  have hc : Covered fun x t y => θ (score L r (P x t) y) := by
    refine ⟨s,fun x t y h => hs x t y ?_⟩
    intro he
    exact h (by simp [he,hθ])
  have h (i : α → H) : Pattern fun x t => θ (score L r (P x t) (i x)) :=
    (hp.values _ hr i).post fun f t => θ (f t)
  exact ⟨⟨s,fun x t y hn => hs x t y fun he => hn (by simp [he,hθ])⟩,
    fun i => (h i).pair (Pattern.finsum hc h) fun f q t => f t * (q t + ρ (q t))⁻¹⟩

end Bost.An
