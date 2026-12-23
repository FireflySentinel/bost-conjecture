module

public import Bost.Criterion.ComplexificationTriangle
public import Bost.KK.CliffordTower.Chi

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Filter Topology Set
open scoped ZeroAtInfty unitInterval

namespace Bost.Criterion

open KK KK.Complexify KK.Existence KK.Bott11 KK.CliffordTower Analytic Statement MeyerNest

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

def halfPath (f : sub X) (p : ℝ × I) : Cx X :=
  if (p.2 : ℝ) = 0 then 0 else f.1 (p.1, (1 - (p.2 : ℝ)) / p.2)

theorem continuous_halfPath (f : sub X) : Continuous (halfPath X f) := by
  have hs : Continuous fun p : ℝ × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  by_cases h₀ : (p₀.2 : ℝ) = 0
  · have hv : halfPath X f p₀ = 0 := ite_eq_left h₀
    rw [ContinuousAt, hv, Metric.tendsto_nhds]
    intro ε hε
    have hf : ∀ᶠ q in cocompact (ℝ × ℝ), ‖f.1 q‖ < ε := by
      have h := (show Tendsto (fun q => f.1 q) (cocompact (ℝ × ℝ)) (𝓝 0) from
        f.1.zero_at_infty').norm
      rw [norm_zero] at h
      exact h.eventually (gt_mem_nhds hε)
    obtain ⟨K, hK, hKf⟩ := hasBasis_cocompact.eventually_iff.mp hf
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
    have hsmall : ∀ᶠ p in 𝓝 p₀, (p.2 : ℝ) < (R + 1)⁻¹ :=
      (hs.tendsto p₀).eventually (gt_mem_nhds (by rw [h₀]; positivity))
    filter_upwards [hsmall] with p hp
    rw [dist_zero_right]
    by_cases h : (p.2 : ℝ) = 0
    · rw [halfPath, ite_eq_left h, norm_zero]
      exact hε
    · rw [halfPath, ite_eq_right h]
      refine hKf fun hmem => ?_
      have hpos : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2.1 (Ne.symm h)
      have h₁ : R < (1 - (p.2 : ℝ)) / p.2 := by
        rw [lt_div_iff₀ hpos]
        have h₂ := mul_lt_mul_of_pos_right hp (show 0 < R + 1 by positivity)
        rw [inv_mul_cancel₀ (show R + 1 ≠ 0 by positivity)] at h₂
        nlinarith
      have h₃ : ‖(1 - (p.2 : ℝ)) / p.2‖ ≤ R := (norm_snd_le _).trans (hKR _ hmem)
      rw [Real.norm_eq_abs] at h₃
      exact absurd h₁ (not_lt.2 ((le_abs_self _).trans h₃))
  · have hev : halfPath X f =ᶠ[𝓝 p₀] fun p => f.1 (p.1, (1 - (p.2 : ℝ)) / p.2) := by
      filter_upwards [(hs.tendsto p₀).eventually_ne h₀] with p hp
      exact ite_eq_right hp
    refine (ContinuousAt.congr ?_ hev.symm)
    exact f.1.continuous.continuousAt.comp (continuousAt_fst.prodMk
      ((continuousAt_const.sub hs.continuousAt).div hs.continuousAt h₀))

def halfCurry (f : sub X) : C(ℝ, C(I, Cx X)) :=
  (ContinuousMap.mk (halfPath X f) (continuous_halfPath X f)).curry

theorem halfCurry_apply (f : sub X) (x : ℝ) (s : I) :
    halfCurry X f x s = halfPath X f (x, s) := rfl

theorem halfCurry_zero (f : sub X) (x : ℝ) : halfCurry X f x 0 = 0 :=
  ite_eq_left (show ((0 : I) : ℝ) = 0 from rfl)

theorem halfCurry_one (f : sub X) (x : ℝ) : halfCurry X f x 1 = f.1 (x, 0) := by
  have h : ((1 : I) : ℝ) ≠ 0 := by norm_num
  refine (ite_eq_right h).trans ?_
  change f.1 (x, (1 - 1) / 1) = f.1 (x, 0)
  rw [sub_self, zero_div]

theorem tendsto_halfCurry (f : sub X) :
    Tendsto (halfCurry X f) (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf : ∀ᶠ q in cocompact (ℝ × ℝ), ‖f.1 q‖ < ε / 2 := by
    have h := (show Tendsto (fun q => f.1 q) (cocompact (ℝ × ℝ)) (𝓝 0) from
      f.1.zero_at_infty').norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨K, hK, hKf⟩ := hasBasis_cocompact.eventually_iff.mp hf
  refine hasBasis_cocompact.eventually_iff.mpr ⟨Prod.fst '' K, hK.image continuous_fst, ?_⟩
  intro x hx
  rw [dist_zero_right]
  refine ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun s => ?_).trans_lt (half_lt_self hε)
  rw [halfCurry_apply, halfPath]
  split
  · rw [norm_zero]
    exact (half_pos hε).le
  · exact (hKf fun h => hx ⟨_, h, rfl⟩).le

abbrev coneObj : Obj.{u} ℝ G := KKCone.obj (complexificationHom X)

def coneFst (z : (coneObj X).alg.carrier) : X.alg.carrier :=
  (show Cone.sub (KKCone.hom (complexificationHom X)) from z).1.1

def coneSnd (z : (coneObj X).alg.carrier) : C(I, Cx X) :=
  (show Cone.sub (KKCone.hom (complexificationHom X)) from z).1.2

theorem coneSnd_zero (z : (coneObj X).alg.carrier) : coneSnd X z 0 = 0 :=
  (show Cone.sub (KKCone.hom (complexificationHom X)) from z).2.1

theorem coneSnd_one (z : (coneObj X).alg.carrier) : coneSnd X z 1 = (form X).ι (coneFst X z) :=
  (show Cone.sub (KKCone.hom (complexificationHom X)) from z).2.2

theorem norm_coneSnd_le (z : (coneObj X).alg.carrier) : ‖coneSnd X z‖ ≤ ‖z‖ :=
  norm_snd_le (show Cone.sub (KKCone.hom (complexificationHom X)) from z).1

theorem continuous_coneSnd : Continuous (coneSnd X) :=
  continuous_snd.comp
    (continuous_subtype_val (p := fun p => p ∈ Cone.sub (KKCone.hom (complexificationHom X))))

theorem cone_ext {z w : (coneObj X).alg.carrier} (h₁ : coneFst X z = coneFst X w)
    (h₂ : coneSnd X z = coneSnd X w) : z = w :=
  show (show Cone.sub (KKCone.hom (complexificationHom X)) from z) =
      (show Cone.sub (KKCone.hom (complexificationHom X)) from w) from
    Subtype.ext (Prod.ext h₁ h₂)

def conePoint (f : (planeObj X).alg.carrier) (t : openCube 1) : (coneObj X).alg.carrier :=
  ⟨(evalFun X f t, halfCurry X (show sub X from f) (line t)),
    halfCurry_zero X _ _,
    (halfCurry_one X _ _).trans (evalFun_ι X f t).symm⟩

def coneFun (f : (planeObj X).alg.carrier) : C₀(openCube 1, (coneObj X).alg.carrier) where
  toFun := conePoint X f
  continuous_toFun :=
    ((evalFun X f).continuous.prodMk
      ((halfCurry X (show sub X from f)).continuous.comp line.continuous)).subtype_mk _
  zero_at_infty' := by
    refine tendsto_subtype_rng.2 ?_
    change Tendsto (fun t => (evalFun X f t, halfCurry X (show sub X from f) (line t)))
      (cocompact (openCube 1)) (𝓝 (0, 0))
    exact (ZeroAtInftyContinuousMapClass.zero_at_infty (evalFun X f)).prodMk_nhds
      ((tendsto_halfCurry X (show sub X from f)).comp line.toCocompactMap.cocompact_tendsto')

theorem halfPath_hom {f g h : sub X} {op : Cx X → Cx X → Cx X} (h₀ : op 0 0 = 0)
    (e : ∀ p, h.1 p = op (f.1 p) (g.1 p)) (p : ℝ × I) :
    halfPath X h p = op (halfPath X f p) (halfPath X g p) := by
  unfold halfPath
  split
  · exact h₀.symm
  · exact e _

def planeToCone : EquivHom (planeObj X) (coneObj X).susp where
  toHom :=
    { toFun := fun f => coneFun X f
      map_smul' := fun r f => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
        Subtype.ext (Prod.ext (evalFun_smul X r f t) (ContinuousMap.ext fun s => by
          change halfPath X (show sub X from r • f) (line t, s) =
            r • halfPath X (show sub X from f) (line t, s)
          unfold halfPath
          split
          · exact (smul_zero r).symm
          · rfl))
      map_zero' := ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
        Subtype.ext (Prod.ext (evalFun_zero X t) (ContinuousMap.ext fun s => by
          change halfPath X (show sub X from (0 : (planeObj X).alg.carrier)) (line t, s) = 0
          unfold halfPath
          split <;> rfl))
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
        Subtype.ext (Prod.ext (evalFun_add X f g t) (ContinuousMap.ext fun s =>
          halfPath_hom X (f := show sub X from f) (g := show sub X from g)
            (h := show sub X from f + g) (op := (· + ·)) (add_zero 0) (fun _ => rfl) (line t, s)))
      map_mul' := fun f g => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
        Subtype.ext (Prod.ext (evalFun_mul X f g t) (ContinuousMap.ext fun s =>
          halfPath_hom X (f := show sub X from f) (g := show sub X from g)
            (h := show sub X from f * g) (op := (· * ·)) (mul_zero 0) (fun _ => rfl) (line t, s)))
      map_star' := fun f => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
        Subtype.ext (Prod.ext (evalFun_star X f t) (ContinuousMap.ext fun s => by
          change halfPath X (show sub X from star f) (line t, s) =
            star (halfPath X (show sub X from f) (line t, s))
          unfold halfPath
          split
          · exact (star_zero _).symm
          · rfl)) }
  equivariant g f := ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t =>
    Subtype.ext (Prod.ext
      (show evalFun X ((planeObj X).alg.action g f) t = X.alg.action g (evalFun X f t) from
        congrArg (fun k : C₀(openCube 1, X.alg.carrier) => k t) ((evalHom X).equivariant g f))
      (ContinuousMap.ext fun s => by
        change halfPath X (show sub X from (planeObj X).alg.action g f) (line t, s) =
          (Realify.obj (Complexify.obj X)).alg.action g
            (halfPath X (show sub X from f) (line t, s))
        unfold halfPath
        split
        · exact (map_zero ((Realify.obj (Complexify.obj X)).alg.action g)).symm
        · rfl))

theorem planeToCone_injective : Function.Injective (planeToCone X).toHom := by
  intro f g h
  have hp (x : ℝ) (s : I) : halfPath X (show sub X from f) (x, s) =
      halfPath X (show sub X from g) (x, s) := by
    have h₁ := congrArg (fun k : C₀(openCube 1, (coneObj X).alg.carrier) =>
      (k (line.symm x)).1.2 s) h
    change halfPath X (show sub X from f) (line (line.symm x), s) =
      halfPath X (show sub X from g) (line (line.symm x), s) at h₁
    rwa [line.apply_symm_apply] at h₁
  have hup (x y : ℝ) (hy : 0 ≤ y) :
      (show sub X from f).1 (x, y) = (show sub X from g).1 (x, y) := by
    have hd : (0 : ℝ) < 1 + y := by positivity
    have hs : (1 + y)⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.2 hd.le, inv_le_one_of_one_le₀ (by linarith)⟩
    have h₁ := hp x ⟨_, hs⟩
    have hne : (1 + y)⁻¹ ≠ 0 := inv_ne_zero hd.ne'
    have he : (1 - (1 + y)⁻¹) / (1 + y)⁻¹ = y := by
      field_simp
      ring
    unfold halfPath at h₁
    rw [ite_eq_right hne, ite_eq_right hne] at h₁
    change (show sub X from f).1 (x, (1 - (1 + y)⁻¹) / (1 + y)⁻¹) =
      (show sub X from g).1 (x, (1 - (1 + y)⁻¹) / (1 + y)⁻¹) at h₁
    rwa [he] at h₁
  refine show (show sub X from f) = (show sub X from g) from
    Subtype.ext (ZeroAtInftyContinuousMap.ext fun ⟨x, y⟩ => ?_)
  rcases le_total 0 y with hy | hy
  · exact hup x y hy
  · have h₁ := (show sub X from f).2 x (-y)
    have h₂ := (show sub X from g).2 x (-y)
    rw [neg_neg] at h₁ h₂
    rw [h₁, h₂, hup x (-y) (neg_nonneg.2 hy)]

def height (y : ℝ) : I :=
  ⟨(1 + |y|)⁻¹, inv_nonneg.2 (by positivity),
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg y))⟩

theorem continuous_height : Continuous height :=
  ((continuous_const.add continuous_abs).inv₀ fun y =>
    ne_of_gt (show (0 : ℝ) < 1 + |y| by positivity)).subtype_mk _

theorem tendsto_height : Tendsto height (cocompact ℝ) (𝓝 0) := by
  refine tendsto_subtype_rng.2 ?_
  change Tendsto (fun y : ℝ => (1 + |y|)⁻¹) (cocompact ℝ) (𝓝 0)
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 ?_)
  exact (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun y => Real.norm_eq_abs y

def glue (k : ℝ → C(I, Cx X)) (p : ℝ × ℝ) : Cx X :=
  if 0 ≤ p.2 then k p.1 (height p.2) else conjugation X (k p.1 (height p.2))

theorem glue_of_nonneg (k : ℝ → C(I, Cx X)) (x y : ℝ) (h : 0 ≤ y) :
    glue X k (x, y) = k x (height y) := ite_eq_left h

theorem glue_of_neg (k : ℝ → C(I, Cx X)) (x y : ℝ) (h : ¬0 ≤ y) :
    glue X k (x, y) = conjugation X (k x (height y)) := ite_eq_right h

theorem height_zero : height 0 = 1 := Subtype.ext (by simp [height])

theorem height_neg (y : ℝ) : height (-y) = height y := Subtype.ext (by simp [height])

theorem continuous_glue (k : ℝ → C(I, Cx X)) (hk : Continuous k)
    (hfix : ∀ x, conjugation X (k x 1) = k x 1) : Continuous (glue X k) := by
  have hkk : Continuous fun p : ℝ × ℝ => k p.1 (height p.2) :=
    continuous_eval.comp ((hk.comp continuous_fst).prodMk (continuous_height.comp continuous_snd))
  refine Continuous.if_le hkk ((continuous_conjugation X).comp hkk) continuous_const
    continuous_snd fun p hp => ?_
  rw [← hp, height_zero]
  exact (hfix p.1).symm

theorem norm_glue (k : ℝ → C(I, Cx X)) (p : ℝ × ℝ) : ‖glue X k p‖ = ‖k p.1 (height p.2)‖ := by
  by_cases h : 0 ≤ p.2
  · rw [show glue X k p = k p.1 (height p.2) from ite_eq_left h]
  · rw [show glue X k p = conjugation X (k p.1 (height p.2)) from ite_eq_right h]
    exact (form X).norm_conj _

theorem tendsto_glue (k : ℝ → C(I, Cx X)) (hk : Continuous k) (hk0 : ∀ x, k x 0 = 0)
    (hz : Tendsto k (cocompact ℝ) (𝓝 0)) : Tendsto (glue X k) (cocompact (ℝ × ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hF : ∀ᶠ x in cocompact ℝ, ‖k x‖ < ε := by
    have h := hz.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds hε)
  obtain ⟨K, hK, hKF⟩ := hasBasis_cocompact.eventually_iff.mp hF
  have hopen : IsOpen {p : ℝ × I | ‖k p.1 p.2‖ < ε} :=
    isOpen_lt (continuous_norm.comp (continuous_eval.comp
      ((hk.comp continuous_fst).prodMk continuous_snd))) continuous_const
  have hsub : K ×ˢ ({0} : Set I) ⊆ {p : ℝ × I | ‖k p.1 p.2‖ < ε} := by
    rintro ⟨x, s⟩ ⟨_, hs⟩
    change s = 0 at hs
    change ‖k x s‖ < ε
    rw [hs, hk0, norm_zero]
    exact hε
  obtain ⟨U, V, _, hV, hKU, h0V, hUV⟩ := generalized_tube_lemma hK isCompact_singleton hopen hsub
  have hy : ∀ᶠ y in cocompact ℝ, height y ∈ V := tendsto_height.eventually (hV.mem_nhds (h0V rfl))
  obtain ⟨L, hL, hLV⟩ := hasBasis_cocompact.eventually_iff.mp hy
  refine hasBasis_cocompact.eventually_iff.mpr ⟨K ×ˢ L, hK.prod hL, fun p hp => ?_⟩
  rw [dist_zero_right, norm_glue]
  by_cases hx : p.1 ∈ K
  · exact hUV (show (p.1, height p.2) ∈ U ×ˢ V from
      ⟨hKU hx, hLV fun hy => hp ⟨hx, hy⟩⟩)
  · exact ((k p.1).norm_coe_le_norm _).trans_lt (hKF hx)

theorem glue_reflect (k : ℝ → C(I, Cx X)) (hfix : ∀ x, conjugation X (k x 1) = k x 1) (x y : ℝ) :
    glue X k (x, -y) = conjugation X (glue X k (x, y)) := by
  have hinv (z : Cx X) : conjugation X (conjugation X z) = z := (form X).conj_conj z
  rcases lt_trichotomy y 0 with h | h | h
  · rw [glue_of_nonneg X k x (-y) (neg_pos.2 h).le, glue_of_neg X k x y (not_le.2 h), height_neg,
      hinv]
  · subst h
    rw [neg_zero, glue_of_nonneg X k x 0 le_rfl, height_zero, hfix]
  · rw [glue_of_neg X k x (-y) (not_le.2 (neg_neg_iff_pos.2 h)), glue_of_nonneg X k x y h.le,
      height_neg]

theorem glue_half (k : ℝ → C(I, Cx X)) (hk0 : ∀ x, k x 0 = 0) (f : sub X)
    (hf : ∀ p, f.1 p = glue X k p) (x : ℝ) : halfCurry X f x = k x := by
  refine ContinuousMap.ext fun s => ?_
  change halfPath X f (x, s) = k x s
  unfold halfPath
  split
  · rename_i hs
    have h : s = 0 := Subtype.ext hs
    rw [h, hk0]
  · rename_i hs
    have hpos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
    have hy : 0 ≤ (1 - (s : ℝ)) / s := div_nonneg (sub_nonneg.2 s.2.2) hpos.le
    have h : height ((1 - (s : ℝ)) / s) = s := Subtype.ext (by
      change (1 + |(1 - (s : ℝ)) / s|)⁻¹ = s
      rw [abs_of_nonneg hy]
      field_simp
      ring)
    rw [hf, glue_of_nonneg X k x _ hy, h]

theorem planeToCone_surjective : Function.Surjective (planeToCone X).toHom := by
  intro F
  let F' : C₀(openCube 1, (coneObj X).alg.carrier) := F
  let k : ℝ → C(I, Cx X) := fun x => coneSnd X (F' (line.symm x))
  have hk0 (x : ℝ) : k x 0 = 0 := coneSnd_zero X _
  have hk1 (x : ℝ) : k x 1 = (form X).ι (coneFst X (F' (line.symm x))) := coneSnd_one X _
  have hfix (x : ℝ) : conjugation X (k x 1) = k x 1 := by
    rw [hk1]
    exact (form X).conj_ι _
  have hkc : Continuous k :=
    (continuous_coneSnd X).comp (F'.continuous.comp line.symm.continuous)
  have hkz : Tendsto k (cocompact ℝ) (𝓝 0) := by
    have h₁ : Tendsto (fun x => F' (line.symm x)) (cocompact ℝ) (𝓝 0) :=
      (ZeroAtInftyContinuousMapClass.zero_at_infty F').comp
        line.symm.toCocompactMap.cocompact_tendsto'
    have h₂ := h₁.norm
    rw [norm_zero] at h₂
    exact squeeze_zero_norm (fun x => norm_coneSnd_le X (F' (line.symm x))) h₂
  have hmem : (⟨⟨glue X k, continuous_glue X k hkc hfix⟩, tendsto_glue X k hkc hk0 hkz⟩ : Amb X) ∈
      sub X := fun x y => glue_reflect X k hfix x y
  let f₀ : sub X := ⟨_, hmem⟩
  let f : (planeObj X).alg.carrier := f₀
  refine ⟨f, ZeroAtInftyContinuousMap.ext (α := openCube 1) fun t => ?_⟩
  have h₂ : halfCurry X f₀ (line t) = k (line t) := glue_half X k hk0 f₀ (fun _ => rfl) (line t)
  have hx : line.symm (line t) = t := line.symm_apply_apply t
  have hk : k (line t) = coneSnd X (F' t) := congrArg (fun u => coneSnd X (F' u)) hx
  have h₁ : evalFun X f t = coneFst X (F' t) := (form X).ι_injective (by
    refine (evalFun_ι X f t).trans ?_
    change glue X k (line t, 0) = _
    rw [glue_of_nonneg X k (line t) 0 le_rfl, height_zero, hk, coneSnd_one])
  change conePoint X f t = F' t
  exact cone_ext X h₁ (h₂.trans hk)

theorem planeToCone_proj :
    (planeToCone X).comp (KKCone.proj (complexificationHom X)).susp = evalHom X :=
  EquivHom.ext fun _ => ZeroAtInftyContinuousMap.ext (α := openCube 1) fun _ => rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def planeConeIso : planeObj X ≅ (coneObj X).susp :=
  KKCone.isoOfBijective (planeToCone X) ⟨planeToCone_injective X, planeToCone_surjective X⟩

theorem planeConeIso_proj :
    (planeConeIso X).hom ≫ KK.suspClasses (KK.ofHom (KKCone.proj (complexificationHom X))) =
      KK.ofHom (evalHom X) := by
  rw [KK.suspClasses_ofHom, ← planeToCone_proj, KK.ofHom_comp]
  rfl

theorem chi_eq_cone :
    chi X = (bottClass X ≫ (planeConeIso X).hom) ≫
      KK.suspClasses (KK.ofHom (KKCone.proj (complexificationHom X))) := by
  change bottClass X ≫ KK.ofHom (evalHom X) = _
  rw [← planeConeIso_proj]
  exact (KK.comp_assoc' _ _ _).symm

end Bost.Criterion
