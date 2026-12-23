module

public import Bost.RealComplex.Clutch

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {M : Type}

def lam (t : I) : ℝ := ramp (-(2 * (2 * (t : ℝ) - 1)))

theorem continuous_lam : Continuous lam := by
  unfold lam ramp
  fun_prop

theorem lam_zero : lam 0 = 1 := by norm_num [lam, ramp]

theorem lam_one : lam 1 = 0 := by norm_num [lam, ramp]

def bd (g gi : Matrix J J ℂ) (l : ℝ) : Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  cl (1 + (l : ℂ) • (g - 1)) (1 + (l : ℂ) • (gi - 1))

theorem bd_one (l : ℝ) : bd (1 : Matrix J J ℂ) 1 l = base J ℂ := by
  have h : (1 : Matrix J J ℂ) + (l : ℂ) • (1 - 1) = 1 := by simp
  rw [bd, h]
  exact cl_one (Matrix.one_mul _) (Matrix.one_mul _)

theorem bd_end {g gi : Matrix J J ℂ} (h : g * gi = 1) (h' : gi * g = 1) {l : ℝ}
    (hl : l = 0 ∨ l = 1) : bd g gi l = base J ℂ := by
  rcases hl with rfl | rfl
  · simp only [bd, Complex.ofReal_zero, zero_smul, add_zero]
    exact cl_one (Matrix.one_mul _) (Matrix.one_mul _)
  · simp only [bd, Complex.ofReal_one, one_smul, add_sub_cancel]
    exact cl_one h h'

theorem continuous_bd {Z : Type*} [TopologicalSpace Z] {g gi : Z → Matrix J J ℂ} {l : Z → ℝ}
    (hg : Continuous g) (hgi : Continuous gi) (hl : Continuous l) :
    Continuous fun z => bd (g z) (gi z) (l z) := by
  have h : Continuous fun z => ((l z : ℝ) : ℂ) := Complex.continuous_ofReal.comp hl
  exact continuous_cl (continuous_const.add (h.smul (hg.sub continuous_const)))
    (continuous_const.add (h.smul (hgi.sub continuous_const)))

abbrev Gm (J : Type) [Fintype J] [DecidableEq J] := (Matrix J J ℂ)ˣ

theorem continuous_val {Z : Type*} [TopologicalSpace Z] {g : Z → Gm J} (hg : Continuous g) :
    Continuous fun z => (g z).val := Units.continuous_val.comp hg

theorem continuous_inv_val {Z : Type*} [TopologicalSpace Z] {g : Z → Gm J} (hg : Continuous g) :
    Continuous fun z => (g z)⁻¹.val := Units.continuous_coe_inv.comp hg

def bm {Z : Type*} [TopologicalSpace Z] (g : C(Z, Gm J)) (t : C(Z, I)) :
    C(Z, Matrix (J ⊕ J) (J ⊕ J) ℂ) :=
  ⟨fun z => bd (g z).val (g z)⁻¹.val (lam (t z)),
    continuous_bd (continuous_val g.continuous) (continuous_inv_val g.continuous)
      (continuous_lam.comp t.continuous)⟩

theorem bm_idem {Z : Type*} [TopologicalSpace Z] (g : C(Z, Gm J)) (t : C(Z, I)) (z : Z) :
    bm g t z * bm g t z = bm g t z := cl_idem _ _

def fstCoords : C((M ⊕ Unit → I), (M → I)) :=
  ⟨fun x i => x (.inl i), continuous_pi fun _ => continuous_apply _⟩

def lastCoord : C((M ⊕ Unit → I), I) := ⟨fun x => x (.inr ()), continuous_apply _⟩

def bmc (g : C((M → I), Gm J)) : C((M ⊕ Unit → I), Matrix (J ⊕ J) (J ⊕ J) ℂ) :=
  bm (g.comp fstCoords) lastCoord

theorem bmc_boundary (g h : C((M → I), Gm J)) (hgh : ∀ x ∈ Cube.boundary M, g x = h x)
    (x : M ⊕ Unit → I) (hx : x ∈ Cube.boundary (M ⊕ Unit)) : bmc g x = bmc h x := by
  obtain ⟨i | ⟨⟩, hi⟩ := hx
  · change bd (g (fstCoords x)).val (g (fstCoords x))⁻¹.val _ =
      bd (h (fstCoords x)).val (h (fstCoords x))⁻¹.val _
    rw [hgh (fstCoords x) ⟨i, hi⟩]
  · have hl : lam (x (.inr ())) = 0 ∨ lam (x (.inr ())) = 1 := by
      rcases hi with hi | hi
      · rw [hi]
        exact .inr lam_zero
      · rw [hi]
        exact .inl lam_one
    exact (bd_end (Units.mul_inv _) (Units.inv_mul _) hl).trans
      (bd_end (Units.mul_inv _) (Units.inv_mul _) hl).symm

theorem bmc_one (x : M ⊕ Unit → I) : bmc (1 : C((M → I), Gm J)) x = base J ℂ := bd_one _

def dcube (g : C((M → I), Gm J)) (hg : ∀ x ∈ Cube.boundary M, g x = 1) :
    Cubes ℂ J (M ⊕ Unit) :=
  ⟨⟨fun x => ⟨bmc g x, bm_idem _ _ x⟩, (bmc g).continuous.subtype_mk _⟩, fun x hx =>
    Subtype.ext ((bmc_boundary g 1 hg x hx).trans (bmc_one x))⟩

def delta (g h : C((M → I), Gm J)) (hgh : ∀ x ∈ Cube.boundary M, g x = h x) :
    Cubes ℂ (J ⊕ J) (M ⊕ Unit) :=
  diffCube (bmc g) (bmc h) (bm_idem _ _) (bm_idem _ _) (bmc_boundary g h hgh)

def timeCoords : C(I × (M ⊕ Unit → I), I × (M → I)) :=
  ⟨fun z => (z.1, fstCoords z.2), continuous_fst.prodMk (fstCoords.continuous.comp continuous_snd)⟩

def bmt (G : C(I × (M → I), Gm J)) : C(I × (M ⊕ Unit → I), Matrix (J ⊕ J) (J ⊕ J) ℂ) :=
  bm (G.comp timeCoords) (lastCoord.comp ContinuousMap.snd)

theorem dcube_hom {g h : C((M → I), Gm J)} (hg : ∀ x ∈ Cube.boundary M, g x = 1)
    (hh : ∀ x ∈ Cube.boundary M, h x = 1) (H : g.HomotopicRel h (Cube.boundary M)) :
    GenLoop.Homotopic (dcube g hg) (dcube h hh) := by
  obtain ⟨F⟩ := H
  let G : C(I × (M → I), Gm J) := F.toContinuousMap
  have hG (t : I) (x : M → I) (hx : x ∈ Cube.boundary M) : G (t, x) = 1 :=
    (F.eq_fst t hx).trans (hg x hx)
  refine post_hom (fun z => ⟨bmt G z, bm_idem _ _ z⟩) ((bmt G).continuous.subtype_mk _)
    (fun x => ?_) (fun x => ?_) (fun t x hx => ?_)
  · apply Subtype.ext
    have h0 : G (0, fstCoords x) = g (fstCoords x) := F.apply_zero _
    change bd (G (0, fstCoords x)).val (G (0, fstCoords x))⁻¹.val _ = _
    rw [h0]
    rfl
  · apply Subtype.ext
    have h1 : G (1, fstCoords x) = h (fstCoords x) := F.apply_one _
    change bd (G (1, fstCoords x)).val (G (1, fstCoords x))⁻¹.val _ = _
    rw [h1]
    rfl
  · apply Subtype.ext
    let c : C((M → I), Gm J) := G.comp (ContinuousMap.prodMk (ContinuousMap.const _ t)
      (ContinuousMap.id _))
    exact (bmc_boundary c 1 (hG t) x hx).trans (bmc_one x)

theorem delta_hom (G H : C(I × (M → I), Gm J))
    (hGH : ∀ t x, x ∈ Cube.boundary M → G (t, x) = H (t, x))
    {p q : Cubes ℂ (J ⊕ J) (M ⊕ Unit)}
    (hp : ∀ x, (p x).val = difference (bmt G (0, x)) (bmt H (0, x)))
    (hq : ∀ x, (q x).val = difference (bmt G (1, x)) (bmt H (1, x))) :
    GenLoop.Homotopic p q := by
  refine diffCube_hom (bmt G) (bmt H) (bm_idem _ _) (bm_idem _ _) (fun t x hx => ?_) hp hq
  let c (F : C(I × (M → I), Gm J)) : C((M → I), Gm J) :=
    F.comp (ContinuousMap.prodMk (ContinuousMap.const _ t) (ContinuousMap.id _))
  exact bmc_boundary (c G) (c H) (hGH t) x hx

def blockUnit (a : Gm J) (b : Gm K) : Gm (J ⊕ K) where
  val := fromBlocks a.val 0 0 b.val
  inv := fromBlocks a⁻¹.val 0 0 b⁻¹.val
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

theorem continuous_blockUnit {Z : Type*} [TopologicalSpace Z] {a : Z → Gm J} {b : Z → Gm K}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun z => blockUnit (a z) (b z) :=
  Units.continuous_iff.mpr
    ⟨(continuous_val ha).matrix_fromBlocks continuous_const continuous_const (continuous_val hb),
      (continuous_inv_val ha).matrix_fromBlocks continuous_const continuous_const
        (continuous_inv_val hb)⟩

def blockMap (g : C((M → I), Gm J)) (v : C((M → I), Gm K)) : C((M → I), Gm (J ⊕ K)) :=
  ⟨fun x => blockUnit (g x) (v x), continuous_blockUnit g.continuous v.continuous⟩

theorem bd_block (a ai : Matrix J J ℂ) (b bi : Matrix K K ℂ) (l : ℝ) :
    bd (fromBlocks a 0 0 b) (fromBlocks ai 0 0 bi) l =
      (fromBlocks (bd a ai l) 0 0 (bd b bi l)).submatrix (interleave J K) (interleave J K) := by
  have h (c : Matrix J J ℂ) (d : Matrix K K ℂ) :
      1 + (l : ℂ) • (fromBlocks c 0 0 d - 1) =
        fromBlocks (1 + (l : ℂ) • (c - 1)) 0 0 (1 + (l : ℂ) • (d - 1)) := by
    rw [← fromBlocks_one]
    simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_smul, neg_zero,
      add_zero, smul_zero]
  rw [bd, h, h, cl_blocks]
  rfl

theorem delta_sum (g h : C((M → I), Gm J)) (v : C((M → I), Gm K))
    (hgh : ∀ x ∈ Cube.boundary M, g x = h x)
    (H : ∀ x ∈ Cube.boundary M, blockMap g v x = blockMap h v x) :
    Stably (delta (blockMap g v) (blockMap h v) H) (delta g h hgh) := by
  have e : delta (blockMap g v) (blockMap h v) H =
      Cubes.inCoords (Equiv.sumSumSumComm J J K K)
        (Cubes.right (K ⊕ K) (delta g h hgh)) := by
    refine GenLoop.ext _ _ fun x => Subtype.ext ?_
    let a := bmc g x
    let b := bmc h x
    let c := bmc v x
    have hc : c * c = c := bm_idem _ _ _
    change difference (bd (fromBlocks _ 0 0 _) (fromBlocks _ 0 0 _) _)
      (bd (fromBlocks _ 0 0 _) (fromBlocks _ 0 0 _) _) = _
    rw [bd_block, bd_block]
    change difference ((fromBlocks a 0 0 c).submatrix (interleave J K) (interleave J K))
      ((fromBlocks b 0 0 c).submatrix (interleave J K) (interleave J K)) = _
    rw [difference_reindex, difference_blocks, difference_self c hc]
    apply Matrix.ext
    rintro (((i | i) | (i | i)) | ((i | i) | (i | i)))
      (((j | j) | (j | j)) | ((j | j) | (j | j))) <;> rfl
  rw [e]
  exact (Stably.of_expands ⟨Equiv.sumSumSumComm J J K K, rfl⟩).symm

end Bost.RealComplex
