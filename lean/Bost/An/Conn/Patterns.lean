import Bost.An.Conn.Naturality
import Bost.An.Channel.Pattern

/-! # Finitely many smooth coefficients on a fixed set of cuts -/
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {L : WordLen H} {α β : Type}
  {b : α → ℤ → H} {s : Finset ℤ} {p : α → β → H →₀ ℝ}

structure Family (p : α → β → H →₀ ℝ) : Prop where
  covered : Covered fun x t y => p x t y
  pattern : ∀ y : α → H, Pattern fun x t => p x t (y x)

namespace Family
omit [Group H] in
theorem single (z : α → H) (f : β → ℝ) :
    Family fun x t => Finsupp.single (z x) (f t) := by
  classical
  constructor
  · refine ⟨{z},fun x t y h => ⟨z,by simp,?_⟩⟩
    by_contra he
    exact h (by simp [he])
  · intro y
    convert (Pattern.const (α:=α) f).switch (p:=fun x => z x = y x) (Pattern.const 0) using 1
    funext x t
    simp [Finsupp.single_apply]
    split <;> rfl

omit [Group H] in
theorem add {q : α → β → H →₀ ℝ} (hp : Family p) (hq : Family q) :
    Family fun x t => p x t + q x t := by
  classical
  obtain ⟨s,hs⟩ := hp.covered
  obtain ⟨u,hu⟩ := hq.covered
  refine ⟨⟨s ∪ u,?_⟩,fun y => (hp.pattern y).pair (hq.pattern y) fun f g t => f t + g t⟩
  intro x t y h
  by_cases he : p x t y = 0
  · obtain ⟨a,ha,e⟩ := hu x t y (by simpa [he] using h)
    exact ⟨_,Finset.mem_union_right _ ha,e⟩
  obtain ⟨a,ha,e⟩ := hs x t y he
  exact ⟨_,Finset.mem_union_left _ ha,e⟩

omit [Group H] in
theorem smul (hp : Family p) (f : β → ℝ) : Family fun x t => f t • p x t := by
  obtain ⟨s,hs⟩ := hp.covered
  exact ⟨⟨s,fun x t y h => hs x t y (right_ne_zero_of_mul h)⟩,
    fun y => (hp.pattern y).post fun g t => f t * g t⟩

omit [Group H] in
theorem sub {q : α → β → H →₀ ℝ} (hp : Family p) (hq : Family q) :
    Family fun x t => p x t - q x t := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hp.add (hq.smul fun _ => -1)

theorem sum (s : Finset ℤ) {q : α → β → ℤ → H →₀ ℝ}
    (h : ∀ i, Family fun x t => q x t i) : Family fun x t => ∑ i ∈ s, q x t i := by
  induction s using Finset.induction_on with
  | empty => simpa using (single (α:=α) (fun _ => (1:H)) (fun _ : β => 0))
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

omit [Group H] in
theorem jump (b : α → ℤ → H) (i : ℤ) :
    Family fun x (_ : β) => jmp (b x) i :=
  (single (fun x => b x i) (fun _ => 1)).sub (single (fun x => b x (i+1)) (fun _ => 1))

variable (hb : ∀ x i, b x i ≠ b x (i+1) → i ∈ s)
include hb in
theorem average (E : ℝ → ℝ) (v : β → ℤ → ℝ) (u : β → ℝ) :
    Family fun x t => avg E (v t) (b x) (u t) := by
  have he (x : α) (t : β) : avg E (v t) (b x) (u t) =
      Finsupp.single (bL (b x)) (1:ℝ) - ∑ i ∈ s, E (u t - v t i) • jmp (b x) i := by
    rw [avg,finsum_eq_sum_of_support_subset _ (fun i hi => hb x i (jmp_supp _ _ hi))]
  simp_rw [he]
  exact (single (fun x => bL (b x)) (fun _ => 1)).sub
    (sum s fun i => (jump b i).smul fun t => E (u t - v t i))

end Family

variable {ι γ : Type}
structure Sampled (f : α → β → ι → ℝ) : Prop where
  cover : Covered f
  values : ∀ i : α → ι, Pattern fun x t => f x t (i x)

namespace Sampled
variable {f : α → β → ι → ℝ}

theorem probe {Y : (H →₀ ℝ) → ι → ℝ} (hY : PatternField L Y) (hp : Family p) :
    Sampled fun x t => Y (p x t) :=
  let h := hY (probes_of_support L hp.covered hp.pattern)
  ⟨h.1,h.2⟩

theorem map (hf : Sampled f) (g : (β → ℝ) → γ → ℝ) (h : g 0 = 0) :
    Sampled fun x t i => g (fun u => f x u i) t := by
  obtain ⟨s,hs⟩ := hf.cover
  refine ⟨⟨s,?_⟩,fun i => (hf.values i).post g⟩
  intro x t i hn
  by_contra he
  have hz : (fun u => f x u i) = 0 :=
    funext fun u => Classical.byContradiction fun e => he (hs x u i e)
  exact hn (by change g (fun u => f x u i) t = 0; rw [hz,h]; rfl)

theorem dot {g : α → β → ι → ℝ} (hf : Sampled f) (hg : Sampled g) :
    Pattern fun x t => ∑ᶠ i, f x t i * g x t i := by
  obtain ⟨s,hs⟩ := hf.cover
  exact Pattern.finsum ⟨s,fun x t i h => hs x t i (left_ne_zero_of_mul h)⟩
    fun i => (hf.values i).pair (hg.values i) (fun a b t => a t*b t)

theorem pairing {g : α → β → ι → ℝ} (hf : Sampled f) (hg : Sampled g)
    {K : ι → ι → ℝ} (hk : Pattern fun i : ι × ι => K i.1 i.2) :
    Pattern fun x t => pair K (f x t) (g x t) := by
  obtain ⟨s,hs⟩ := hf.cover
  obtain ⟨u,hu⟩ := hg.cover
  unfold pair
  refine Pattern.finsum ⟨s,?_⟩ fun i => Pattern.finsum ⟨u,?_⟩ fun j =>
    ((hk.pre (fun x => (i x,j x))).pair (hf.values i) fun z a t => z * a t).pair
      (hg.values j) (fun a b t => a t * b t)
  · intro x t i hh
    exact hs x t i (fun he => hh (by simp [he]))
  · intro x t j hh
    exact hu x t j (right_ne_zero_of_mul hh)

end Sampled

variable (hb : ∀ x i, b x i ≠ b x (i+1) → i ∈ s) {F : SmoothField H}
  (hF : PatternField L F.Y)
include hb hF

theorem sampleD (E : ℝ → ℝ) (v : β → ℤ → ℝ) (u : β → ℝ) (i : ℤ) :
    Sampled fun x t => dY F E (v t) (b x) i (u t) := by
  have h : Family fun x (z : β × ℝ) =>
      avg E (v z.1) (b x) (u z.1) + z.2 • jmp (b x) i :=
    (Family.average hb E (fun z : β × ℝ => v z.1) (fun z => u z.1)).add
      ((Family.jump (β:=β × ℝ) b i).smul Prod.snd)
  exact (Sampled.probe hF h).map
    (fun f t => deriv E (u t - v t i) * deriv (fun z => f (t,z)) 0) (by ext; simp)

theorem sampleT (E : ℝ → ℝ) (v : β → ℤ → ℝ) (u : β → ℝ) :
    Sampled fun x t => tY F E (v t) (b x) (u t) :=
  (Sampled.probe hF (Family.average hb E (fun z : β × ℝ => v z.1) Prod.snd)).map
    (fun f t => deriv (fun z => f (t,z)) (u t)) (by ext; simp)

theorem pattern_cen (E : ℝ → ℝ) (i : ℤ) :
    Pattern fun x (z : (ℤ → ℝ) × ℝ) => cen F E z.1 (b x) z.2 i :=
  (sampleT hb hF E Prod.fst fun z => z.2-1/2).dot
    (sampleD hb hF E Prod.fst (fun z => z.2-1/2) i)

theorem pattern_lay {K : F.Lab → F.Lab → ℝ}
    (hk : Pattern fun i : F.Lab × F.Lab => K i.1 i.2) (E : ℝ → ℝ) (d : ℝ) (i : ℤ) :
    Pattern fun x (z : (ℤ → ℝ) × ℝ) => lay F K E d z.1 (b x) z.2 i := by
  let T := ((ℤ → ℝ) × ℝ) × ℝ × ℝ
  have h := sampleD hb hF E (fun z : T => z.1.1) (fun z => z.1.2+z.2.1) i
  have g := Sampled.probe hF (Family.average hb E (fun z : T => z.1.1) (fun z => z.1.2+z.2.2))
  exact (h.pairing g hk).post fun f z =>
    -(1/2) * ∫ p : ℝ × ℝ, psi p.1 * psi p.2 * U d (p.2 - p.1) * f (z,p)

omit hF in
theorem pattern_raw (L : WordLen H) {r : ℕ} (hr : 0 < r) (d : ℝ) (i : ℤ) :
    Pattern fun x (z : (ℤ → ℝ) × ℝ) => raw L r d z.1 (b x) z.2 i := by
  have hk (j k : ℤ) : Pattern fun x => K0 L r (b x j) (b x k) :=
    Pattern.tent_len L hr _
  have h (m : ℤ) : Pattern fun x => K0J L r (b x) i m :=
    ((hk i m).pair (hk i (m+1)) (· - ·)).pair
      ((hk (i+1) m).pair (hk (i+1) (m+1)) (· - ·)) (· - ·)
  have he (x : α) (v : ℤ → ℝ) (u : ℝ) :
      raw L r d v (b x) u i =
      -(1/2)*psi (v i-u)*∑ m ∈ s, K0J L r (b x) i m *
        Hs d ((m-i).sign:ℝ) (v i-u) (v m-u) := by
    unfold raw
    rw [finsum_eq_sum_of_support_subset _ (s:=s) ?_]
    intro m hm
    exact hb x m fun e => hm (by simp [K0J,e])
  simp_rw [he]

  have hc := Pattern.sum (F:= fun x m (z : (ℤ → ℝ) × ℝ) => K0J L r (b x) i m *
      Hs d ((m-i).sign:ℝ) (z.1 i-z.2) (z.1 m-z.2)) s (fun m _ =>
        (h m).post fun a (z : (ℤ → ℝ) × ℝ) => a * Hs d ((m-i).sign:ℝ) (z.1 i-z.2) (z.1 m-z.2))
  have hq : Pattern fun x z => ∑ m ∈ s, K0J L r (b x) i m *
      Hs d ((m-i).sign:ℝ) ((z : (ℤ → ℝ) × ℝ).1 i-z.2) (z.1 m-z.2) := by
    convert hc using 1
    funext x z
    simp only [Finset.sum_apply]
  exact hq.post fun f z => -(1/2)*psi (z.1 i-z.2)*f z

omit hb hF in
theorem Par.Adm.patterns {f : Fix} {p : Par L f} {n : ℕ} (hn : p.Adm n) :
    hn.conn.FinitePatterns := by
  intro α b s hb i
  have ht (x : α) : Tame (b x) := s.finite_toSet.subset (fun j hj => hb x j hj)
  have hr := pattern_raw hb L (r := p.R) (by have := p.R_ge; omega) (p.dl n 0) i
  have hc := pattern_cen hb (F := p.cF) p.cf.patterns (p.E n (p.lev n)) i
  have hd (j : ℕ) := pattern_lay hb (F := (p.chan j).toSmoothField) (p.chan j).patterns
    (p.chan j).K_patterns (p.E n j) (p.dl n (j+1)) i
  have hs := Pattern.sum (F := fun x j (z : (ℤ → ℝ) × ℝ) =>
    lay (p.chan j).toSmoothField (p.chan j).K (p.E n j) (p.dl n (j+1)) z.1 (b x) z.2 i)
    (Finset.range (p.lev n)) (fun j _ => hd j)
  convert (hr.pair hs fun a q z => n * a z + n * q z).pair hc
    (fun a c z => a z - (n:ℝ) ^ (9/8:ℝ) * c z) using 1
  funext x z
  simp only [conn,co,ht,ite_true,Finset.sum_apply]

end Bost.An.Cn
