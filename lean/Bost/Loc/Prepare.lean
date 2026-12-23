module

public import Bost.Loc.Join
public import Bost.Loc.Compact
public import Bost.KStable

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

structure Prepared (a : Fam 𝕜 G (EFin G) V ι) (b : Fam 𝕜 G Pt V κ)
    (H : Fam 𝕜 G Pt (V × I) (ι ⊕ κ)) (P : Set (Mat 𝕜 G (ι ⊕ κ))) (s : Finset G) : Prop where
  compact : IsCompact P
  idem : ∀ p ∈ P, p * p = p
  size : ∀ i z, (a.lab i z).1.support ⊆ s
  deg : b.p = b.q
  last : ∀ z, H.p (z,1) = H.q (z,1)
  p : ∀ z, H.p (z,0) = Matrix.fromBlocks (a.p z) 0 0 (b.p z)
  memp : ∀ z, H.p z ∈ P
  q : ∀ z, H.q (z,0) = Matrix.fromBlocks (a.q z) 0 0 (b.q z)
  memq : ∀ z, H.q z ∈ P

omit [DecidableEq ι] in
theorem prepare {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
    (c : Fam 𝕜 G (EFin G) U ι) (h0 : forgetLab 𝕜 G _ c.cls = 0) :
    ∃ (a : Fam 𝕜 G (EFin G) U ι) (n : ℕ) (b : Fam 𝕜 G Pt U (Fin n))
      (H : Fam 𝕜 G Pt (U × I) (ι ⊕ Fin n)), ∃ P s, a.cls = c.cls ∧ Prepared a b H P s := by
  let c₀ := c.map (fun _ => (default : Pt)) continuous_const (fun _ _ => rfl)
  have hc₀ : c₀.cls = 0 := (Fam.cls_map _ _ _ c).trans h0
  obtain ⟨n,b,H,hb,hH,h1⟩ := c₀.exists_htpy_of_cls_eq_zero hc₀
  obtain ⟨R,hR,hr⟩ := H.exists_radius_cyl
  obtain ⟨S,hS,hs⟩ := c.exists_radius
  let L := max R S
  have hL : 0 < L := lt_of_lt_of_le hR (le_max_left _ _)
  have h' : ∀ v, L ≤ ‖v‖ → c.p v = c.q v :=
    fun v hv => hs v ((le_max_right _ _).trans hv)
  let B := Metric.closedBall (0 : U) L
  have hc : IsCompact B := isCompact_closedBall _ _
  have hK : IsCompact (⋃ i, c.lab i '' B) := isCompact_iUnion fun i => hc.image (c.cont_lab i)
  obtain ⟨a,s,ha,hb',he,hf⟩ := (c.cap hL h').finite_labels hK
    (fun i z => Set.mem_iUnion.mpr ⟨i,_,ret_mem hL z,rfl⟩)
  let d := b.cap hL (fun z _ => congrFun hb z)
  let F := H.capCyl hL (fun v t hv => hr v t ((le_max_left _ _).trans hv))
  let P := matrices H (B ×ˢ Set.univ)
  refine ⟨a,n,d,F,P,s,he.trans (c.cls_ret hL h'), compact_matrices H (hc.prod isCompact_univ),
    idem_matrices H _,hf,funext (fun z => congrFun hb (ret L z)),fun z => congrFun h1 (ret L z),
    ?_,?_,?_,?_⟩
  · intro z
    rw [ha]
    exact congrArg (fun D => D.p (ret L z)) hH
  · exact fun z => Or.inl ⟨(ret L z.1,z.2),⟨ret_mem hL _,trivial⟩,rfl⟩
  · intro z
    rw [hb']
    exact congrArg (fun D => D.q (ret L z)) hH
  · exact fun z => Or.inr ⟨(ret L z.1,z.2),⟨ret_mem hL _,trivial⟩,rfl⟩

def quotients (s : Finset G) : Finset G := open Classical in
  (s ×ˢ s).image (fun x => x.1 * x.2⁻¹)

omit [BottData 𝕜] [Fintype ι] [DecidableEq ι] in
theorem supported {D s : Finset G} (hD : quotients s ⊆ D)
    {l : ι → EFin G} (hl : ∀ i, (l i).1.support ⊆ s)
    {p : Mat 𝕜 G ι} (hc : Ctrl l p) : ∀ i j g, g ∉ D → p i j g = 0 := by
  classical
  intro i j g hg
  by_contra hn
  obtain ⟨x,hx⟩ := (l j).exists_pos
  have hy : (l i).1 (g*x) ≠ 0 := by
    rw [hc i j g hn, EFin.smul_apply, inv_mul_cancel_left]
    exact hx.ne'
  apply hg
  apply hD
  exact Finset.mem_image.mpr ⟨(g*x,x), Finset.mem_product.mpr ⟨hl i hy, hl j hx.ne'⟩,
    by simp⟩

end Bost.Loc
