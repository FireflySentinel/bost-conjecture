module

public import Bost.Connection.Transport
public import Bost.An.Channel.Pattern
public import Bost.An.Rows.Plots

@[expose] public section

noncomputable section
open Set Metric Function
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

universe u

variable {G : Type u} {X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [IsIsometricSMul G X] [htrans : MulAction.IsPretransitive G X]
variable (o : X)

private def moveTo (x : X) : G := (MulAction.exists_smul_eq G o x).choose

omit [PseudoMetricSpace X] [IsIsometricSMul G X] in
private theorem moveTo_smul (x : X) : moveTo (G:=G) o x • o = x :=
  (MulAction.exists_smul_eq G o x).choose_spec

include G in
private theorem dist_pattern {R : ℝ} (hR : (ball o R).Finite) :
    Pattern (fun p : X × X => if dist p.1 p.2 < R then some (dist p.1 p.2) else none) := by
  refine ((hR.image (fun t => some (dist t o))).insert none).subset ?_
  rintro _ ⟨⟨x,y⟩,rfl⟩
  let g := moveTo (G:=G) o y
  have he : dist (g⁻¹ • x) o = dist x y := calc
    _ = dist (g • (g⁻¹ • x)) (g • o) := ((isometry_smul X g).dist_eq _ _).symm
    _ = _ := by rw [smul_inv_smul,show g • o = y from moveTo_smul o y]
  by_cases h : dist x y < R
  · exact Or.inr ⟨g⁻¹ • x,Metric.mem_ball.mpr (he.trans_lt h),by simp [he,h]⟩
  · simp [h]

include G in
private theorem centreWindow_pattern {r : ℝ} (hr : 0 < r) (hR : (ball o (2*r)).Finite) :
    Pattern (fun p : X × X => centreWindow r p.1 p.2) := by
  let f : Option ℝ → ℝ := fun z => z.elim 0 (fun d => min 1 (max 0 (2-d/r)))
  convert (dist_pattern (G:=G) o hR).post f using 1
  funext p
  by_cases h : dist p.1 p.2 < 2*r
  · simp [f,h,centreWindow]
  · simp [f,h,centreWindow_zero hr (le_of_not_gt h)]

include G o in
private theorem nearCover {ι : Type*} (L : Finset (ι → X)) {R : ℝ}
    (hR : ∀ x : X, (ball x R).Finite) :
    ∃ U : Finset (ι → X), ∀ a y, (∃ z ∈ L, dist y (z a) < R) → ∃ y' ∈ U, y' a = y := by
  let U := L.biUnion fun z => (hR o).toFinset.image (fun p a => moveTo (G:=G) o (z a) • p)
  refine ⟨U,fun a y ⟨z,hz,hy⟩ => ?_⟩
  let g := moveTo (G:=G) o (z a)
  have h : g⁻¹ • y ∈ (hR o).toFinset := (hR o).mem_toFinset.mpr <| Metric.mem_ball.mpr <| by
    calc
      dist (g⁻¹ • y) o = dist (g • (g⁻¹ • y)) (g • o) :=
        ((isometry_smul X g).dist_eq _ _).symm
      _ = dist y (z a) := by rw [smul_inv_smul,show g • o = z a from moveTo_smul o (z a)]
      _ < R := hy
  exact ⟨fun a' => moveTo (G:=G) o (z a') • (g⁻¹ • y),
    Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨g⁻¹ • y,h,rfl⟩⟩,smul_inv_smul g y⟩

include G o in
private theorem score_cover {ι β : Type*} {P : ι → β → X →₀ ℝ} (hP : Covered fun a t x => P a t x)
    {r : ℝ} (hr : 0 < r) (h₂ : ∀ x : X, (ball x (2*r)).Finite) :
    Covered fun a t y => centreScore r (P a t) y := by
  obtain ⟨L,hL⟩ := hP
  obtain ⟨U,hU⟩ := nearCover (G:=G) o L h₂
  refine ⟨U,fun a t y hy => hU a y ?_⟩
  by_contra h
  apply hy
  apply centreScore_eq_zero_of_far hr
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hL a t x (Finsupp.mem_support_iff.mp hx)
  exact le_of_not_gt fun hxy => h ⟨z,hz,by rwa [dist_comm]⟩

include G o in
private theorem score_patterns {ι β : Type*} {P : ι → β → X →₀ ℝ}
    (hP : Covered fun a t x => P a t x) (hvalues : ∀ y : ι → X, Pattern fun a t => P a t (y a))
    {r : ℝ} (hr : 0 < r) (h₂ : ∀ x : X, (ball x (2*r)).Finite) (y : ι → X) :
    Pattern fun a t => centreScore r (P a t) (y a) := by
  have hc : Covered fun a t x => P a t x * centreWindow r x (y a) := by
    obtain ⟨L,hL⟩ := hP
    exact ⟨L,fun a t x h => hL a t x (left_ne_zero_of_mul h)⟩
  rw [show (fun a t => centreScore r (P a t) (y a)) =
      fun a t => ∑ᶠ x, P a t x * centreWindow r x (y a) from by
    funext a t
    unfold centreScore Finsupp.sum
    exact (finsum_eq_sum_of_support_subset (fun x => P a t x * centreWindow r x (y a))
      (fun x hx => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hx))).symm]
  exact Pattern.finsum hc (fun z => (hvalues z).pair
    ((centreWindow_pattern (G:=G) o hr (h₂ o)).pre (fun a => (z a,y a))) (fun f c t => f t*c))

private structure SampledFamily {ι β Y : Type*} (f : ι → β → Y → ℝ) : Prop where
  cover : Covered f
  values : ∀ y : ι → Y, Pattern fun a t => f a t (y a)

include G o in
private theorem sampled_scores {ι β : Type*} {P : ι → β → X →₀ ℝ}
    (hP : SampledFamily fun a t x => P a t x) {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ x : X, (ball x (2*r)).Finite) :
    SampledFamily fun a t y => centreScore r (P a t) y :=
  ⟨score_cover (G:=G) o hP.cover hr h₂,score_patterns (G:=G) o hP.cover hP.values hr h₂⟩

private theorem terminal_samples {ι β : Type*} {P : ι → β → X →₀ ℝ}
    {r : ℝ} (hP : SampledFamily fun a t y => centreScore r (P a t) y) :
    SampledFamily fun a t y => centreSelect r (P a t) y := by
  have hn : SampledFamily fun a t y => centreNumerator r (P a t) y := by
    refine ⟨?_,fun y => (hP.values y).post fun f t => Real.smoothTransition ((f t-0.58)/0.11)^2⟩
    obtain ⟨L,hL⟩ := hP.cover
    exact ⟨L,fun a t y hy => hL a t y (fun h => hy (centreNumerator_zero (by rw [show centreScore r (P a t) y = 0 from h]; norm_num)))⟩
  refine ⟨?_,fun y => (hn.values y).pair (Pattern.finsum hn.cover hn.values)
    (fun f h t => f t/(h t+Real.smoothTransition (2-2*h t)))⟩
  obtain ⟨L,hL⟩ := hP.cover
  exact ⟨L,fun a t y hy => hL a t y (fun h => hy (centreSelect_zero (by rw [show centreScore r (P a t) y = 0 from h]; norm_num)))⟩

private theorem gibbs_samples {ι β : Type*} {P : ι → β → X →₀ ℝ}
    {r Λ a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hP : SampledFamily fun i t y => centreScore r (P i t) y) :
    SampledFamily fun i t y => cosetGibbs r Λ a b c (P i t) y := by
  have hn : SampledFamily fun i t y => cosetWeight r Λ a b c (P i t) y := by
    refine ⟨?_,fun y => (hP.values y).post fun f t => (scoreCutoff a b (f t))^2*Real.exp (Λ*(f t-c))⟩
    obtain ⟨L,hL⟩ := hP.cover
    exact ⟨L,fun i t y hy => hL i t y (fun h => hy (cosetWeight_zero hab (by rw [show centreScore r (P i t) y = 0 from h]; exact ha)))⟩
  refine ⟨?_,fun y => (hn.values y).pair (Pattern.finsum hn.cover hn.values)
    (fun f h t => f t/(1+h t))⟩
  obtain ⟨L,hL⟩ := hn.cover
  exact ⟨L,fun i t y hy => hL i t y (fun h => hy (by simp [cosetGibbs,h]))⟩

include G o in
private theorem fit_patterns {ι β : Type*} {P : ι → β → X →₀ ℝ}
    {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (hP : SampledFamily fun a t y => centreScore r (P a t) y) (z : ι → X) (x : ι → Option X) :
    Pattern fun a t => cosetFitCoordinate hr Λ h₄ h₆ (P a t) (z a) (x a) := by
  let g (a : ι) := moveTo (G:=G) o (z a)
  let B₄ := finiteScoreBall h₄ o
  let B₆ := finiteScoreBall h₆ o
  let : Fact (0 < 4*r) := ⟨by positivity⟩
  let q (a : ι) (t : β) (j : B₄) := centreScore r (P a t) (g a • j.val)
  let select : Option X → Option (Option B₆)
    | none => some none
    | some y => if h : y ∈ B₆ then some (some ⟨y,h⟩) else none
  have hq : Pattern (fun a (j : B₄) t => q a t j) :=
    Pattern.pi fun j => hP.values (fun a => g a • j.val)
  have hsel : Pattern (fun a => select ((g a)⁻¹ • x a)) := Set.toFinite _
  convert hq.pair hsel (fun f sel t => sel.elim 0 fun j =>
    entropyMinimizer Λ (scoreTable r B₄ B₆) (fun i => f i t) j) using 1
  funext a t
  let Q := (P a t).mapDomain ((g a)⁻¹ • ·)
  have hQ : Q.mapDomain (g a • ·) = P a t := by
    dsimp only [Q]
    rw [← Finsupp.mapDomain_comp]
    have eq : (g a • ·) ∘ ((g a)⁻¹ • ·) = (id : X → X) := funext (smul_inv_smul (g a))
    rw [eq,Finsupp.mapDomain_id]
  have hfit := cosetFitCoordinate_smul hr hΛ h₄ h₆ (g a) Q o ((g a)⁻¹ • x a)
  rw [hQ,smul_inv_smul,show g a • o = z a from moveTo_smul o _] at hfit
  have hscore : (fun j : B₄ => centreScore r Q j.val) = q a t := by
    funext j
    rw [← centreScore_smul (G:=G) r (g a) Q j.val,hQ]
  rw [hfit]
  generalize (g a)⁻¹ • x a = y
  cases y with
  | none =>
    simp only [select,Option.elim_some,cosetFitCoordinate,cosetLocalFit]
    change entropyMinimizer Λ (scoreTable r B₄ B₆) (fun j : B₄ => centreScore r Q j.val) none = _
    rw [hscore]
  | some y =>
    by_cases h : y ∈ B₆
    · have hb : y ∈ finiteScoreBall h₆ o := h
      simp only [select,dite_eq_left h,dite_eq_left hb,Option.elim_some,cosetFitCoordinate,cosetLocalFit]
      change entropyMinimizer Λ (scoreTable r B₄ B₆) (fun j : B₄ => centreScore r Q j.val)
        (some ⟨y,h⟩) = _
      rw [hscore]
    · have hb : y ∉ finiteScoreBall h₆ o := h
      simp only [select,dite_eq_right h,dite_eq_right hb,Option.elim_none,cosetFitCoordinate]


include G o in
private theorem intermediate_samples {ι β : Type*} {P : ι → β → X →₀ ℝ}
    {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (hP : SampledFamily fun a t y => centreScore r (P a t) y) :
    SampledFamily fun a t => (CosetSpatialField.intermediateField (G:=G) hr hΛ h₂ h₄ h₆).field (P a t) := by
  have hU := gibbs_samples (Λ:=Λ) (c:=0.80) (by norm_num : 0 ≤ (0.70:ℝ)) (by norm_num : (0.70:ℝ)<0.75) hP
  have hL := gibbs_samples (Λ:=Λ) (c:=0.65) (by norm_num : 0 ≤ (0.55:ℝ)) (by norm_num : (0.55:ℝ)<0.60) hP
  constructor
  · obtain ⟨U,hU⟩ := hU.cover
    obtain ⟨L,hL⟩ := hL.cover
    obtain ⟨B,hB⟩ := nearCover (G:=G) o L h₆
    let O : Finset (ι → Option X) := insert (fun _ => none) (B.image fun x a => some (x a))
    let S : Finset (ι → X ⊕ (X × Option X)) := (U.image fun y a => Sum.inl (y a)) ∪ ((L ×ˢ O).image fun p a => Sum.inr (p.1 a,p.2 a))
    refine ⟨S,fun a t j hj => ?_⟩
    cases j with
    | inl y =>
      obtain ⟨y',hy',ey⟩ := hU a t y hj
      exact ⟨fun a' => Sum.inl (y' a'),Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨y',hy',rfl⟩),congrArg Sum.inl ey⟩
    | inr j =>
      rcases j with ⟨z,x⟩
      change cosetGibbs r Λ 0.55 0.60 0.65 (P a t) z * cosetFitCoordinate hr Λ h₄ h₆ (P a t) z x ≠ 0 at hj
      obtain ⟨z',hz',ez⟩ := hL a t z (left_ne_zero_of_mul hj)
      have hx : ∃ x' ∈ O, x' a = x := by
        cases x with
        | none => exact ⟨fun _ => none,Finset.mem_insert_self _ _,rfl⟩
        | some x =>
          have he : x ∈ finiteScoreBall h₆ z := by
            by_contra hh
            exact right_ne_zero_of_mul hj (by simp [cosetFitCoordinate,hh])
          obtain ⟨x',hx',ex⟩ := hB a x ⟨z',hz',by rw [ez]; exact (mem_finiteScoreBall h₆ z x).mp he⟩
          exact ⟨fun a' => some (x' a'),Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨x',hx',rfl⟩),congrArg some ex⟩
      obtain ⟨x',hx',ex⟩ := hx
      exact ⟨fun a' => Sum.inr (z' a',x' a'),Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(z',x'),Finset.mem_product.mpr ⟨hz',hx'⟩,rfl⟩),by change Sum.inr (z' a,x' a) = _; rw [ez,ex]⟩
  · intro j
    let y (a : ι) := (j a).elim id (fun _ => o)
    let z (a : ι) := (j a).elim (fun _ => o) Prod.fst
    let x (a : ι) := (j a).elim (fun _ => none) Prod.snd
    have hfit := fit_patterns (G:=G) o hr hΛ h₄ h₆ hP z x
    have hl := (hL.values z).pair hfit (fun f g t => f t*g t)
    convert (hU.values y).switch (p:=fun a => (j a).isLeft = true) hl using 1
    funext a t
    cases e : j a <;> simp [y,z,x,e,CosetSpatialField.intermediateField]

include G o in
private theorem spatialPair_patterns {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite) :
    Pattern (fun p : (X ⊕ X × Option X) × (X ⊕ X × Option X) => cosetSpatialPair r p.1 p.2) := by
  have h := (centreWindow_pattern (G:=G) o hr (h₂ o)).post (fun t => t/2)
  refine (h.insert 0).subset ?_
  rintro _ ⟨⟨x,y⟩,rfl⟩
  have hx (a b : X) (t : Option X) : spatialCrossTerm r a b t ∈
      insert 0 (range fun p : X × X => centreWindow r p.1 p.2/2) := by
    cases t with
    | none => exact mem_insert _ _
    | some t =>
      by_cases ht : dist a b < 4*r
      · exact Or.inr ⟨(t,a),by simp [spatialCrossTerm,ht]⟩
      · simp [spatialCrossTerm,ht]
  cases x <;> cases y <;> first | exact mem_insert _ _ | exact hx _ _ _


namespace SampledFamily

variable {ι β Y : Type*} {P Q : ι → β → Y →₀ ℝ}

private theorem single (y : ι → Y) (f : β → ℝ) :
    SampledFamily fun a t x => Finsupp.single (y a) (f t) x := by
  constructor
  · refine ⟨{y},fun a t x hx => ⟨y,Finset.mem_singleton_self _,?_⟩⟩
    by_contra he
    exact hx (Finsupp.single_eq_of_ne (fun h => he h.symm))
  · intro q
    convert (Pattern.const (α:=ι) f).switch (p:=fun a => y a = q a) (Pattern.const 0) using 1
    funext a t
    by_cases he : y a = q a
    · simp [he]
    · simp [he]

private theorem add (hP : SampledFamily fun a t x => P a t x)
    (hQ : SampledFamily fun a t x => Q a t x) :
    SampledFamily fun a t x => (P a t+Q a t) x := by
  obtain ⟨L,hL⟩ := hP.cover
  obtain ⟨M,hM⟩ := hQ.cover
  refine ⟨⟨L ∪ M,?_⟩,fun y => (hP.values y).pair (hQ.values y) fun p q t => p t+q t⟩
  intro a t x h
  by_cases he : P a t x = 0
  · obtain ⟨y,hy,ey⟩ := hM a t x (by simpa [Finsupp.add_apply,he] using h)
    exact ⟨y,Finset.mem_union_right _ hy,ey⟩
  obtain ⟨y,hy,ey⟩ := hL a t x he
  exact ⟨y,Finset.mem_union_left _ hy,ey⟩

private theorem smul (hP : SampledFamily fun a t x => P a t x) (c : β → ℝ) :
    SampledFamily fun a t x => (c t • P a t) x := by
  obtain ⟨L,hL⟩ := hP.cover
  exact ⟨⟨L,fun a t x h => hL a t x (right_ne_zero_of_mul h)⟩,
    fun y => (hP.values y).post fun f t => c t*f t⟩

private theorem sub (hP : SampledFamily fun a t x => P a t x)
    (hQ : SampledFamily fun a t x => Q a t x) :
    SampledFamily fun a t x => (P a t-Q a t) x := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hP.add (hQ.smul fun _ => -1)

private theorem finsetSum {J : Type*} (s : Finset J) (p : J → ι → β → Y →₀ ℝ)
    (hp : ∀ j ∈ s, SampledFamily fun a t x => p j a t x) :
    SampledFamily fun a t x => (∑ j ∈ s, p j a t) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finsupp.zero_apply]
    exact ⟨⟨∅,fun _ _ _ h => (h rfl).elim⟩,fun _ => Pattern.const 0⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hp j (Finset.mem_insert_self _ _)).add (ih fun k hk => hp k (Finset.mem_insert_of_mem hk))

end SampledFamily

private theorem jump_samples {ι β Y : Type*} (b : ι → ℤ → Y) (j : ℤ) :
    SampledFamily fun a (_ : β) x => jmp (b a) j x :=
  (SampledFamily.single (fun a => b a j) (fun _ => 1)).sub
    (SampledFamily.single (fun a => b a (j+1)) (fun _ => 1))

private theorem average_samples {ι β Y : Type*} (b : ι → ℤ → Y) (s : Finset ℤ)
    (hb : ∀ a j, b a j ≠ b a (j+1) → j ∈ s) (E : ℝ → ℝ)
    (v : β → ℤ → ℝ) (u : β → ℝ) :
    SampledFamily fun a t x => avg E (v t) (b a) (u t) x := by
  have he (a : ι) (t : β) : avg E (v t) (b a) (u t) =
      Finsupp.single (bL (b a)) 1 - ∑ j ∈ s, E (u t-v t j) • jmp (b a) j := by
    rw [avg,finsum_eq_sum_of_support_subset _ (fun j hj => hb a j (jmp_supp _ _ hj))]
  simp_rw [he]
  exact (SampledFamily.single (fun a => bL (b a)) (fun _ => 1)).sub
    (SampledFamily.finsetSum s _ (fun j _ => (jump_samples b j).smul fun t => E (u t-v t j)))


private theorem sampled_pair {ι β Lab : Type*} {f g : ι → β → Lab → ℝ} {K : Lab → Lab → ℝ}
    (hf : SampledFamily f) (hg : SampledFamily g) (hK : Pattern fun p : Lab × Lab => K p.1 p.2) :
    Pattern fun a t => pair K (f a t) (g a t) := by
  obtain ⟨L,hL⟩ := hf.cover
  obtain ⟨M,hM⟩ := hg.cover
  unfold pair
  refine Pattern.finsum ⟨L,?_⟩ fun y => Pattern.finsum ⟨M,?_⟩ fun z =>
    (((hK.pre (fun a => (y a,z a))).pair (hf.values y) fun c p t => c*p t).pair
      (hg.values z) fun p q t => p t*q t)
  · intro a t y h
    exact hL a t y (fun he => h (by simp [he]))
  · intro a t z h
    exact hM a t z (right_ne_zero_of_mul h)

private theorem sampled_deriv {ι Lab : Type*} {β : Type} {f : ι → β × ℝ → Lab → ℝ}
    (hf : SampledFamily f) (c : β → ℝ) :
    SampledFamily fun a t y => c t * deriv (fun s => f a (t,s) y) 0 := by
  obtain ⟨L,hL⟩ := hf.cover
  refine ⟨⟨L,?_⟩,fun y => (hf.values y).post (fun g t => c t * deriv (fun s => g (t,s)) 0)⟩
  intro a t y hy
  by_contra h
  have hz : (fun s : ℝ => f a (t,s) y) = 0 := funext fun s =>
    Classical.byContradiction (fun he => h (hL a (t,s) y he))
  apply hy
  change c t * deriv (fun s => f a (t,s) y) 0 = 0
  rw [hz]
  simp

omit [PseudoMetricSpace X] [IsIsometricSMul G X] htrans in
private theorem sampledLayer_patterns {Lab : Type*} [MulAction G Lab]
    (F : CosetSpatialField G X Lab) (K : Lab → Lab → ℝ)
    (hF : ∀ {ι : Type u} {β : Type} {P : ι → β → X →₀ ℝ},
      SampledFamily (fun a t x => P a t x) → SampledFamily (fun a t => F.field (P a t)))
    (hK : Pattern fun p : Lab × Lab => K p.1 p.2)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) {r : ℝ} (hE : Dist E r) (hr : r < 1/8) :
    (sampledLayerConnection (F.pullback o) K hKg hd ds hds hsize E hs hE hr).FinitePatterns := by
  intro ι b s hb i
  let c : ι → ℤ → X := fun a j => b a j • o
  have ht (a : ι) : Tame (b a) := s.finite_toSet.subset (fun j hj => hb a j hj)
  have hc (a : ι) (j : ℤ) (hj : c a j ≠ c a (j+1)) : j ∈ s :=
    hb a j (fun h => hj (congrArg (fun g : G => g • o) h))
  let Z := ((ℤ → ℝ) × ℝ) × (ℝ × ℝ)
  let v : Z → ℤ → ℝ := fun z => z.1.1
  let u₁ : Z → ℝ := fun z => z.1.2 + z.2.1
  let u₂ : Z → ℝ := fun z => z.1.2 + z.2.2
  have hA := average_samples c s hc E v u₂
  have hD := (average_samples c s hc E (v ∘ Prod.fst : Z × ℝ → ℤ → ℝ) (u₁ ∘ Prod.fst)).add
    ((jump_samples (β:=Z × ℝ) c i).smul Prod.snd)
  have hpair := sampled_pair (sampled_deriv (hF hD) (fun z : Z => deriv E (u₁ z - v z i)))
    (hF hA) hK
  let σ := timeCentreChain (-1/2) ds
  convert hpair.post (fun f (z : (ℤ → ℝ) × ℝ) => -(∫ p, sampledTimeWeight d σ p * f (z,p))) using 1
  funext a z
  simp only [sampledLayerConnection,cosetLayerConnection,ht,ite_true,cosetLayerCoefficient]
  congr 2
  funext p
  have hder : dY (F.pullback o) E z.1 (b a) i (z.2+p.1) = fun y =>
      deriv E (z.2+p.1-z.1 i) * Dd (jmp (c a) i) (fun P => F.field P y)
        (avg E z.1 (c a) (z.2+p.1)) :=
    funext (CosetSpatialField.pullback_dY F o (ht a) E z.1 i (z.2+p.1))
  simp only [layF]
  rw [hder]
  simp only [Dd,CosetSpatialField.pullback,mapDomain_avg (· • o) (ht a),
    σ,v,u₁,u₂,c,Function.comp_def]


include G o in
private theorem terminalConnection_patterns {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) :
    (cosetTerminalConnection (G:=G) hr h₂ o δ hδ hρ htotal).FinitePatterns := by
  have hK : Pattern (fun p : X × X => terminalPair p.1 p.2) := by
    unfold terminalPair
    exact (Pattern.const (α:=X × X) (1:ℝ)).switch (p:=fun p => p.1=p.2) (Pattern.const 0)
  unfold cosetTerminalConnection
  apply sampledLayer_patterns o _ _ ?_ hK
  intro ι β P h
  exact terminal_samples (sampled_scores (G:=G) o h hr h₂)

include G o in
private theorem intermediateConnection_patterns {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (Λ : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {ρ : ℝ} (hρ : 0 < ρ) {l : ℕ}
    (htotal : ρ+(∑ i ∈ Finset.range (l+1), δ i) < 1/8) (j : Fin l) :
    (cosetIntermediateConnection (G:=G) hr Λ hΛ h₂ h₄ h₆ o δ hδ hρ htotal j).FinitePatterns := by
  unfold cosetIntermediateConnection
  apply sampledLayer_patterns o _ _ ?_ (spatialPair_patterns (G:=G) o hr h₂)
  intro ι β P h
  exact intermediate_samples (G:=G) o hr (hΛ j) h₂ h₄ h₆ (sampled_scores (G:=G) o h hr h₂)

include htrans in
theorem transportForm_finitePatterns {C₀ : ℝ} (hX : GrowthBound X C₀)
    {L n ρ εstar : ℝ} (hL : 1 ≤ L) (hn : 0 < n) (l : ℕ) (hl : dyadicTimeScale L n l ≤ 1/32)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hεstar : 0 < εstar) (τ ν : ℝ) :
    (transportForm (G:=G) hX o hL hn l hl hρ hρ' hεstar τ ν).FinitePatterns := by
  let δ := dyadicTimeScale L n
  have hδ := dyadicTimeScale_pos (zero_lt_one.trans_le hL) hn
  have htotal := dyadicTimeScale_total (zero_lt_one.trans_le hL) hn l hl hρ'
  let ε := fun j : ℕ => εstar/((j:ℝ)+2)^2
  have hε : ∀ j, 0 < ε j := fun j => div_pos hεstar (by positivity)
  have hr : 1 ≤ L^2 := one_le_pow₀ hL
  have h₂ : ∀ z : X, (ball z (2*L^2)).Finite := hX.ball_finite (by linarith)
  have h₄ : ∀ z : X, (ball z (4*L^2)).Finite := hX.ball_finite (by linarith)
  have h₆ : ∀ z : X, (ball z (6*L^2)).Finite := hX.ball_finite (by linarith)
  let Cj := pairingConnection (G := G) hX hr ε hε o δ hδ hρ htotal
  let Cf := cosetTerminalConnection (G := G) (zero_lt_one.trans_le hr) h₂ o δ hδ hρ htotal
  have hj (j : Fin l) : (Cj j).FinitePatterns :=
    intermediateConnection_patterns (G:=G) o (zero_lt_one.trans_le hr) h₂ h₄ h₆
      (fun j => pairingRate C₀ (L^2) (ε j)) (fun j => pairingRate_pos C₀ (zero_lt_one.trans_le hr) (hε j))
      δ hδ hρ htotal j
  have hf : Cf.FinitePatterns := terminalConnection_patterns (G:=G) o (zero_lt_one.trans_le hr) h₂ δ hδ hρ htotal
  let C : Option (Fin l) → Conn G := fun j => j.elim Cf Cj
  let w : Option (Fin l) → ℝ := fun j => τ*(j.elim (n^(1+ν)) (fun _ => n))
  have hC (j : Option (Fin l)) : (C j).FinitePatterns := by
    cases j with | none => exact hf | some j => exact hj j
  intro ι b s hb i
  change Pattern fun a (z : (ℤ → ℝ) × ℝ) => ∑ j, w j * (C j).a z.1 (b a) z.2 i
  convert Pattern.sum (F:=fun a j (z : (ℤ → ℝ) × ℝ) => w j * (C j).a z.1 (b a) z.2 i)
    Finset.univ (fun j _ => (hC j b s hb i).post fun f z => w j*f z) using 1
  funext a z
  simp only [Finset.sum_apply]


end Bost.LocallyCompact
