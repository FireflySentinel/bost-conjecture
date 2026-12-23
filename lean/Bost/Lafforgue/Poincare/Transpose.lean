module

public import Bost.Lafforgue.Poincare.Equivariant
public import Bost.Lafforgue.Poincare.TransposeGraph
public import Bost.Lafforgue.Poincare.TransposeActions

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def EhatLA (t α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] : Submodule ℂ ((ℂ × C.wLp (-t) q) × (ℂ × C.wLp (-t) q)) :=
  C.hatDualGraph (q := q) (C.EhatA t α p)

open Classical in
noncomputable def JAtop (t α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    (ℂ × C.wLp (-t) q) →L[ℂ] (ℂ × C.wLp (-t) q) :=
  if hz : C.regionA t α p then C.hatTranspose hz.2.2.1 hz.2.2.2.1 (C.JAop t α p) else 0

open Classical in
noncomputable def JAtAmb (t α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (y : ℂ × C.Amb) : ℂ × C.Amb :=
  if hy : y.2 ∈ C.wLp (-t) q then C.hatEmbed (-t) q (C.JAtop t α p q (y.1, ⟨y.2, hy⟩)) else 0

theorem JAtAmb_apply {t α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (y : ℂ × C.wLp (-t) q) : C.JAtAmb t α p q (C.hatEmbed (-t) q y) =
      C.hatEmbed (-t) q (C.JAtop t α p q y) := by
  have hy : ((C.hatEmbed (-t) q y).2) ∈ C.wLp (-t) q := y.2.2
  unfold JAtAmb
  exact dite_eq_left hy

theorem JAtop_eq {t α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.regionA t α p) : C.JAtop t α p q = C.hatTranspose hz.2.2.1 hz.2.2.2.1 (C.JAop t α p) := by
  unfold JAtop
  exact dite_eq_left hz

theorem JAtop_pair {t α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.regionA t α p) (y : ℂ × C.wLp (-t) q) (x : ℂ × C.wLp t p) :
    C.hatPair (C.JAtop t α p q y) x = C.hatPair y (C.JAop t α p x) := by
  exact (congrArg (fun T : (ℂ × C.wLp (-t) q) →L[ℂ] (ℂ × C.wLp (-t) q) => C.hatPair (T y) x) (C.JAtop_eq hz)).trans
    (C.hatTranspose_pair hz.2.2.1 hz.2.2.2.1 (C.JAop t α p) y x)

theorem JAtop_bound (K : Set (ℝ × ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.regionA z.1 z.2.1 z.2.2) :
    ∃ M : ℝ, ∀ z ∈ K, ∀ (q : ℝ≥0∞) (_ : Fact (1 ≤ z.2.2)) (_ : Fact (1 ≤ q)) (_ : z.2.2.HolderConjugate q)
      (y : ℂ × C.wLp (-z.1) q), ‖C.JAtop z.1 z.2.1 z.2.2 q y‖ ≤ M * ‖y‖ := by
  obtain ⟨M, hM⟩ := C.JAop_bound K hK hKr
  refine ⟨2 * |M|, fun z hz q hp hq hconj y => ?_⟩
  obtain hr := hKr z hz
  refine C.hatPair_norm_of_bound hr.2.2.1 hr.2.2.2.1 _ _ fun x => ?_
  rw [C.JAtop_pair hr]
  refine (C.norm_hatPair_le y _).trans ?_
  calc 2 * ‖y‖ * ‖C.JAop z.1 z.2.1 z.2.2 x‖ ≤ 2 * ‖y‖ * (|M| * ‖x‖) :=
    mul_le_mul_of_nonneg_left ((hM z hz hp x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) (by positivity)
    _ = _ := by ring

theorem JAtop_mem_EhatLA {t α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.regionA t α p) (y : (ℂ × C.wLp (-t) q) × (ℂ × C.wLp (-t) q))
    (hy : y ∈ C.EhatLA t α p q) :
    (C.JAtop t α p q y.1, y.1 - C.JAtop t α p q y.2) ∈ C.EhatLA t α p q := by
  intro x hx
  have hy' := hy (C.JAop t α p x.1, x.1 - C.JAop t α p x.2) (C.JAop_mem_EhatA hz x hx)
  change C.hatPair y.2 (C.JAop t α p x.1) = C.hatPair y.1 (x.1 - C.JAop t α p x.2) at hy'
  change C.hatPair (y.1 - C.JAtop t α p q y.2) x.1 = C.hatPair (C.JAtop t α p q y.1) x.2
  rw [C.hatPair_sub_left, C.JAtop_pair hz, C.JAtop_pair hz, hy']
  rw [C.hatPair_sub_right]
  abel

theorem mem_EhatLA_d {t α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.regionA t α p) (y : (ℂ × C.wLp (-t) q) × (ℂ × C.wLp (-t) q))
    (hy : y ∈ C.EhatLA t α p q) : (y.2, 0) ∈ C.EhatLA t α p q := by
  intro x hx
  have hy' := hy (x.2, 0) (C.mem_EhatA_d hz x hx)
  change C.hatPair y.2 x.2 = C.hatPair y.1 (0 : ℂ × C.wLp t p) at hy'
  change C.hatPair (0 : ℂ × C.wLp (-t) q) x.1 = C.hatPair y.2 x.2
  rw [C.hatPair_zero_left, hy']
  exact (map_zero (C.hatPairCLM (p := p) y.1).toLinearMap).symm

theorem pairHat_dA {t α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (y : (ℂ × C.wLp (-t) q) × (ℂ × C.wLp (-t) q))
    (hy : y ∈ C.EhatLA t α p q) (x : (ℂ × C.wLp t p) × (ℂ × C.wLp t p)) (hx : x ∈ C.EhatA t α p) :
    C.hatPair y.2 x.1 = C.hatPair y.1 x.2 := hy x hx

theorem graphLift_aux {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (e : X → A) (he : Function.Injective e)
    (R : X → A) (T : X → X) (hT : ∀ x, e (T x) = R x) (δ : ℝ)
    (h : ∀ x ∈ D, ∃ w ∈ D, ∃ v : X, e w.1 = R x.1 ∧ e v = R x.2 ∧ ‖w.2 + v‖ ≤ δ * ‖x.1‖) :
    ∀ x ∈ D, ∃ w ∈ D, w.1 = T x.1 ∧ ‖w.2 + T x.2‖ ≤ δ * ‖x.1‖ := by
  intro x hx
  obtain ⟨w,hw,v,h1,h2,hn⟩ := h x hx
  have hw1 : w.1 = T x.1 := he (h1.trans (hT x.1).symm)
  have hv : v = T x.2 := he (h2.trans (hT x.2).symm)
  exact ⟨w,hw,hw1,hv ▸ hn⟩

theorem EquivariantApproxAt_transpose {s α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hr : C.regionA s α p) (g : Q) (δ : ℝ) (hδ : 0 ≤ δ) {N : ℕ}
    (a b : Fin N → ℂ × (V → Lam V)) (c : Fin N → ℂ)
    (ha : ∀ i, C.IsTestF (a i).2) (hb : ∀ i, C.IsTestF (b i).2)
    (hpr : C.EquivariantApproxAt s p (C.EhatA s α p) (C.JAAmb α) g δ (fun i => c i • a i) b) :
    C.EquivariantApproxAt (-s) q (C.EhatLA s α p q) (C.JAtAmb s α p q) g (2*δ) (fun i => c i • b i) a := by
  obtain ⟨h1,h2⟩ := hpr
  let X := ℂ × C.wLp s p
  let Y := ℂ × C.wLp (-s) q
  let A : Fin N → X := fun i => C.hatTest s p (a i) (ha i)
  let B₀ : Fin N → Y := fun i => C.hatTest (-s) q (b i) (hb i)
  let R : X → ℂ × C.Amb := fun x => C.conjOp (C.JAAmb α) g (C.hatEmbed s p x) -
    C.JAAmb α (C.hatEmbed s p x) - C.finRankOp (fun i => c i • a i) b (C.hatEmbed s p x)
  let Rt : Y → ℂ × C.Amb := fun y => C.conjOp (C.JAtAmb s α p q) g (C.hatEmbed (-s) q y) -
    C.JAtAmb s α p q (C.hatEmbed (-s) q y) - C.finRankOp (fun i => c i • b i) a (C.hatEmbed (-s) q y)
  let J := C.JAop s α p
  let Jt := C.JAtop s α p q
  let S : X →ₗ[ℂ] X := (C.hatAct s p g).comp (J.toLinearMap.comp (C.hatAct s p g⁻¹)) -
    J.toLinearMap - C.hatRankLin A B₀ c
  let St : Y →ₗ[ℂ] Y := (C.hatAct (-s) q g).comp (Jt.toLinearMap.comp (C.hatAct (-s) q g⁻¹)) -
    Jt.toLinearMap - C.hatRankDualLin A B₀ c
  have hJ (x : X) : C.hatEmbed s p (J x) = C.JAAmb α (C.hatEmbed s p x) := by
    exact Prod.ext (C.JAop_apply hr x).1 (C.JAop_apply hr x).2
  have hJt (y : Y) : C.hatEmbed (-s) q (Jt y) = C.JAtAmb s α p q (C.hatEmbed (-s) q y) :=
    (C.JAtAmb_apply y).symm
  have heS (x : X) : C.hatEmbed s p (S x) = R x := by
    simp only [R, S, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, ContinuousLinearMap.coe_coe,
      hJ, A, B₀, C.hatRankLin_embed a b ha hb]
    exact congrArg (fun w => w - C.JAAmb α (C.hatEmbed s p x) -
      C.finRankOp (fun i => c i • a i) b (C.hatEmbed s p x))
      (C.hatConjEmbed J.toLinearMap (C.JAAmb α) hJ g x)
  have heSt (y : Y) : C.hatEmbed (-s) q (St y) = Rt y := by
    simp only [Rt, St, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, ContinuousLinearMap.coe_coe,
      hJt, A, B₀, C.hatRankDualLin_embed a b ha hb]
    exact congrArg (fun w => w - C.JAtAmb s α p q (C.hatEmbed (-s) q y) -
      C.finRankOp (fun i => c i • b i) a (C.hatEmbed (-s) q y))
      (C.hatConjEmbed Jt.toLinearMap (C.JAtAmb s α p q) hJt g y)
  have hS (x : X) : ‖S x‖ ≤ δ * ‖x‖ := by
    obtain ⟨y,hy,hn⟩ := h1 x
    have eq : S x = y := C.hatEmbed_injective s p ((heS x).trans hy.symm)
    rw [eq]
    exact hn
  let T : X →L[ℂ] X := S.mkContinuous δ hS
  have ht : ∀ x : X, T x = S x := fun _ => rfl
  have hpair (y : Y) (x : X) : C.hatPair (St y) x = C.hatPair y (T x) := by
    rw [ht]
    simp only [St, S, LinearMap.sub_apply, LinearMap.comp_apply, C.hatPair_sub_left,
      ContinuousLinearMap.coe_coe]
    simp only [C.hatPair_sub_right]
    have hcj := C.hatConj_pair (s := s) (p := p) (q := q) J Jt (C.JAtop_pair hr) g y x
    have hrk := C.hatRankLin_pair A B₀ c x y
    rw [hcj, C.JAtop_pair hr, ← hrk]
  have hnSt (y : Y) : ‖St y‖ ≤ (2*δ) * ‖y‖ := by
    refine C.hatPair_norm_of_bound (s := s) (p := p) (q := q) hr.2.2.1 hr.2.2.2.1 (St y) ((2*δ)*‖y‖) fun x => ?_
    calc ‖C.hatPair (St y) x‖ = ‖C.hatPair y (S x)‖ := congrArg norm ((hpair y x).trans (congrArg (C.hatPair y) (ht x)))
      _ ≤ 2 * ‖y‖ * ‖S x‖ := C.norm_hatPair_le y (S x)
      _ ≤ 2 * ‖y‖ * (δ * ‖x‖) := mul_le_mul_of_nonneg_left (hS x) (by positivity)
      _ = (2*δ) * ‖y‖ * ‖x‖ := by ring
  constructor
  · intro y
    exact ⟨St y, heSt y, hnSt y⟩
  · intro y hy
    have hTembed (x : X) : C.hatEmbed s p (T x) = R x :=
      (congrArg (C.hatEmbed s p) (ht x)).trans (heS x)
    have hgraph := graphLift_aux (C.EhatA s α p) (C.hatEmbed s p) (C.hatEmbed_injective s p) R T hTembed δ h2
    let Tt : Y →L[ℂ] Y := St.mkContinuous (2*δ) hnSt
    have hpair' (u : Y) (v : X) : C.hatPairCLM (Tt u) v = C.hatPairCLM u (T v) := hpair u v
    have hy' : ∀ x ∈ C.EhatA s α p, C.hatPairCLM y.2 x.1 = C.hatPairCLM y.1 x.2 := hy
    obtain ⟨w,hw,hw1,hw2⟩ := transpose_graph_bound_aux (X := X) (Y := Y)
      (C.hatPairCLM (s := s) (p := p) (q := q)) (C.hatPair_sub_left) (C.norm_hatPair_le)
      (C.exists_hatDualRep hr.2.2.1 hr.2.2.2.1) (C.hatPair_norm_of_bound hr.2.2.1 hr.2.2.2.1)
      (C.EhatA s α p) T Tt hpair' δ hδ hgraph y hy'
    change w.1 = St y.1 at hw1
    change ‖w.2 + St y.2‖ ≤ 2 * δ * ‖y.1‖ at hw2
    refine ⟨w,hw,St y.2,?_,heSt y.2,?_⟩
    · rw [hw1]
      exact heSt y.1
    · exact hw2



theorem JA_almost_equivariant_tr (K : Set (ℝ × ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.regionA z.1 z.2.1 z.2.2) (g : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (a b : Fin N → ℂ × (V → Lam V)) (c : Fin N → ℝ × ℝ × ℝ≥0∞ → ℂ),
      (∀ i, C.IsTestF (a i).2 ∧ C.IsTestF (b i).2) ∧ (∀ i, ContinuousOn (c i) K) ∧
      ∃ U ∈ 𝓝 g, ∀ g' ∈ U, ∀ z ∈ K, ∀ (_ : Fact (1 ≤ z.2.2)),
        C.EquivariantApproxAt z.1 z.2.2 (C.EhatA z.1 z.2.1 z.2.2) (C.JAAmb z.2.1) g' ε (fun i => c i z • a i) b ∧
        ∀ (q : ℝ≥0∞) (_ : Fact (1 ≤ q)) (_ : z.2.2.HolderConjugate q),
          C.EquivariantApproxAt (-z.1) q (C.EhatLA z.1 z.2.1 z.2.2 q) (C.JAtAmb z.1 z.2.1 z.2.2 q) g' ε (fun i => c i z • b i) a := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨N, a, b, c, hab, hc, U, hU, hpr⟩ := C.JA_almost_equivariant K hK hKr g δ hδ
  refine ⟨N, a, b, c, hab, hc, U, hU, fun g' hg' z hz hf => ?_⟩
  have h := hpr g' hg' z hz hf
  have hδε : δ ≤ ε := (half_lt_self hε).le
  constructor
  · obtain ⟨h1,h2⟩ := h
    constructor
    · intro x
      obtain ⟨y,hy,hy'⟩ := h1 x
      exact ⟨y,hy,hy'.trans (mul_le_mul_of_nonneg_right hδε (norm_nonneg _))⟩
    · intro x hx
      obtain ⟨y,hy,v,hy1,hv,hn⟩ := h2 x hx
      exact ⟨y,hy,v,hy1,hv,hn.trans (mul_le_mul_of_nonneg_right hδε (norm_nonneg _))⟩
  · intro q hq hconj
    have hu := C.EquivariantApproxAt_transpose (q := q) (hKr z hz) g' δ hδ.le a b (fun i => c i z) (fun i => (hab i).1) (fun i => (hab i).2) h
    have h2δ : 2*δ = ε := by dsimp [δ]; ring
    rw [h2δ] at hu
    exact hu

theorem graphApprox_bound_aux {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (e : X → A) (he : Function.Injective e) (F : X → A)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h1 : ∀ x : X, ∃ u : X, e u = F x ∧ ‖u‖ ≤ ε * ‖x‖)
    (h2 : ∀ x ∈ D, ∃ w ∈ D, ∃ v : X, e w.1 = F x.1 ∧ e v = F x.2 ∧ ‖w.2 + v‖ ≤ ε * ‖x.1‖) :
    ∀ x ∈ D, ∃ w ∈ D, e w.1 = F x.1 ∧ ‖w‖ ≤ 2 * ε * ‖x‖ := by
  intro x hx
  obtain ⟨w,hw,v,hw1,hv,hv2⟩ := h2 x hx
  obtain ⟨u,hu,hnu⟩ := h1 x.1
  obtain ⟨u',hu',hnu'⟩ := h1 x.2
  have huw : u = w.1 := he (hu.trans hw1.symm)
  have huv : u' = v := he (hu'.trans hv.symm)
  refine ⟨w,hw,hw1,?_⟩
  rw [huw] at hnu
  rw [huv] at hnu'
  have hF : ‖w.1‖ ≤ 2 * ε * ‖x‖ := by
    calc ‖w.1‖ ≤ ε * ‖x.1‖ := hnu
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) hε
      _ ≤ _ := by linarith [mul_nonneg hε (norm_nonneg x)]
  have hS : ‖w.2‖ ≤ 2 * ε * ‖x‖ := by
    have hv3 : ‖w.2‖ ≤ ‖w.2 + v‖ + ‖v‖ := by simpa using norm_sub_le (w.2 + v) v
    calc ‖w.2‖ ≤ ε * ‖x.1‖ + ε * ‖x.2‖ := hv3.trans (add_le_add hv2 hnu')
      _ ≤ ε * ‖x‖ + ε * ‖x‖ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hε)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hε)
      _ = _ := by ring
  exact max_le hF hS

def EquivariantGraphApproxAt (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : Submodule ℂ ((ℂ × C.wLp s p) × (ℂ × C.wLp s p))) (T : ℂ × C.Amb → ℂ × C.Amb)
    (g : Q) (ε : ℝ) {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) : Prop :=
    ∀ x ∈ D, ∃ w ∈ D, C.hatEmbed s p w.1 = C.conjOp T g (C.hatEmbed s p x.1) -
      T (C.hatEmbed s p x.1) - C.finRankOp a b (C.hatEmbed s p x.1) ∧ ‖w‖ ≤ ε * ‖x‖

theorem EquivariantApproxAt_graph {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : Submodule ℂ ((ℂ × C.wLp s p) × (ℂ × C.wLp s p))) (T : ℂ × C.Amb → ℂ × C.Amb)
    (g : Q) (ε : ℝ) (hε : 0 ≤ ε) {N : ℕ} (a b : Fin N → ℂ × (V → Lam V))
    (h : C.EquivariantApproxAt s p D T g ε a b) : C.EquivariantGraphApproxAt s p D T g (2*ε) a b := by
  exact graphApprox_bound_aux D (C.hatEmbed s p) (C.hatEmbed_injective s p)
    (fun x => C.conjOp T g (C.hatEmbed s p x) - T (C.hatEmbed s p x) - C.finRankOp a b (C.hatEmbed s p x)) ε hε h.1 h.2

theorem JA_compact_pair (K : Set (ℝ × ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.regionA z.1 z.2.1 z.2.2) (g : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (a b : Fin N → ℂ × (V → Lam V)) (c : Fin N → ℝ × ℝ × ℝ≥0∞ → ℂ),
      (∀ i, C.IsTestF (a i).2 ∧ C.IsTestF (b i).2) ∧ (∀ i, ContinuousOn (c i) K) ∧
      ∃ U ∈ 𝓝 g, ∀ g' ∈ U, ∀ z ∈ K, ∀ (_ : Fact (1 ≤ z.2.2)),
        C.EquivariantGraphApproxAt z.1 z.2.2 (C.EhatA z.1 z.2.1 z.2.2) (C.JAAmb z.2.1) g' (2*ε) (fun i => c i z • a i) b ∧
        ∀ (q : ℝ≥0∞) (_ : Fact (1 ≤ q)) (_ : z.2.2.HolderConjugate q),
          C.EquivariantGraphApproxAt (-z.1) q (C.EhatLA z.1 z.2.1 z.2.2 q) (C.JAtAmb z.1 z.2.1 z.2.2 q) g' (2*ε) (fun i => c i z • b i) a := by
  obtain ⟨N, a, b, c, hab, hc, U, hU, hr⟩ := C.JA_almost_equivariant_tr K hK hKr g ε hε
  refine ⟨N, a, b, c, hab, hc, U, hU, fun g' hg' z hz hp => ?_⟩
  obtain ⟨h1,h2⟩ := hr g' hg' z hz hp
  exact ⟨C.EquivariantApproxAt_graph _ _ _ _ hε.le _ _ h1, fun q hq hpq =>
    C.EquivariantApproxAt_graph _ _ _ _ hε.le _ _ (h2 q hq hpq)⟩

end Chart

end Bost.Lafforgue
