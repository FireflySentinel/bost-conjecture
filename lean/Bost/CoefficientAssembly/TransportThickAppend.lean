module

public import Bost.CoefficientAssembly.TransportNerveAppend
public import Bost.CoefficientAssembly.TransportThickNerve

@[expose] public section

noncomputable section
open scoped Classical Topology unitInterval BigOperators
open CategoryTheory CategoryTheory.Idempotents Finset
open Bost.CoefficientAssembly

namespace Bost.CrossedProduct.TransportThickNerve

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} {X : Type*} [MulAction G X] [TopologicalSpace X]

def appendWeights {q : ℕ} (w : Weights q) (t : I) : Weights (q+1) := by
  let c := (t : ℝ)
  refine ⟨Fin.snoc (fun i => (1-c) * w.val i) c, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using t.property.1
    · simpa [sub_nonneg.mpr t.property.2] using mul_nonneg (sub_nonneg.mpr t.property.2) (w.property.1 j)
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← mul_sum, w.property.2, mul_one]
    ring

theorem continuous_appendWeights (q : ℕ) :
    Continuous fun p : I × Weights q => appendWeights p.2 p.1 := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [appendWeights] using (continuous_fst.subtype_val :
      Continuous fun p : I × Weights q => (p.1 : ℝ))
  · change Continuous fun p : I × Weights q =>
      Fin.snoc (α := fun _ : Fin (q+2) => ℝ)
        (fun i => (1 - (p.1 : ℝ)) * p.2.val i) (p.1 : ℝ) j.castSucc
    simp only [Fin.snoc_castSucc]
    exact ((continuous_const.sub continuous_fst.subtype_val).mul
      ((continuous_apply j).comp continuous_snd.subtype_val) :
        Continuous fun p : I × Weights q => (1-(p.1 : ℝ)) * p.2.val j)

def appendFace {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) : Fin (r+2) ↪o Fin (s+2) := by
  let g : Fin (r+2) → Fin (s+2) := Fin.snoc (fun i => (f i).castSucc) (Fin.last (s+1))
  refine OrderEmbedding.ofStrictMono g ?_
  intro i j
  induction i using Fin.lastCases with
  | last =>
    intro h
    exact (not_lt_of_ge (Fin.le_last j) h).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      intro _
      simp [g]
    | cast j =>
      intro h
      simpa [g] using f.strictMono (Fin.castSucc_lt_castSucc_iff.mp h)

@[simp] theorem appendFace_last {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) :
    appendFace f (Fin.last (r+1)) = Fin.last (s+1) := by
  change Fin.snoc (α := fun _ : Fin (r+2) => Fin (s+2)) (fun i => (f i).castSucc)
    (Fin.last (s+1)) (Fin.last (r+1)) = Fin.last (s+1)
  simp

@[simp] theorem appendFace_castSucc {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) (i : Fin (r+1)) :
    appendFace f i.castSucc = (f i).castSucc := by
  change Fin.snoc (α := fun _ : Fin (r+2) => Fin (s+2)) (fun i => (f i).castSucc)
    (Fin.last (s+1)) i.castSucc = (f i).castSucc
  simp

theorem appendWeights_push {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) (w : Weights r) (t : I) :
    appendWeights (pushWeights f w) t = pushWeights (appendFace f) (appendWeights w t) := by
  apply Subtype.ext
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp only [appendWeights, pushWeights, Fin.snoc_last]
    rw [Fin.sum_univ_castSucc]
    simp [ne_of_lt (Fin.castSucc_lt_last _)]
  | cast j =>
    change Fin.snoc (α := fun _ : Fin (s+2) => ℝ)
      (fun k => (1-(t : ℝ)) * (∑ i : Fin (r+1), if f i = k then w.val i else 0)) (t : ℝ) j.castSucc =
        ∑ i : Fin (r+2), if appendFace f i = j.castSucc then (appendWeights w t).val i else 0
    rw [Fin.snoc_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [mul_sum]
    simp only [appendFace_last, appendFace_castSucc, Fin.castSucc_inj, appendWeights, Fin.snoc_castSucc, Fin.snoc_last,
      ne_of_gt (Fin.castSucc_lt_last j), ite_false, add_zero]
    exact sum_congr rfl fun i _ => by split <;> simp_all

def terminalFace (q : ℕ) : Fin 1 ↪o Fin (q+2) :=
  OrderEmbedding.ofStrictMono (fun _ => Fin.last (q+1)) fun i j hij => by
    exact (lt_irrefl i ((Subsingleton.elim j i) ▸ hij)).elim

theorem terminalFace_apply (q : ℕ) (i : Fin 1) : terminalFace q i = Fin.last (q+1) := rfl

def singletonWeights : Weights 0 := ⟨1, by simp, by simp⟩

theorem appendWeights_zero {q : ℕ} (w : Weights q) :
    appendWeights w 0 = pushWeights Fin.castSuccOrderEmb w := by
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [appendWeights, pushWeights, ne_of_lt (Fin.castSucc_lt_last _)]
  · simp [appendWeights, pushWeights, Fin.castSucc_inj]

theorem appendWeights_one {q : ℕ} (w : Weights q) :
    appendWeights w 1 = pushWeights (terminalFace q) singletonWeights := by
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [appendWeights, pushWeights, terminalFace_apply, singletonWeights]
  · simp [appendWeights, pushWeights, terminalFace_apply, ne_of_gt (Fin.castSucc_lt_last _)]

def lastOption (q : ℕ) : Fin (q+2) → Option (Fin (q+1)) := Fin.snoc some none

private theorem lastOption_appendFace {r s : ℕ} (f : Fin (r+1) ↪o Fin (s+1)) :
    lastOption s ∘ appendFace f = Option.map f ∘ lastOption r := by
  funext i
  induction i using Fin.lastCases <;> simp [lastOption]

private theorem lastOption_faces (q : ℕ) :
    lastOption q ∘ Fin.castSuccOrderEmb = some := by
  funext i
  change lastOption q i.castSucc = some i
  simp [lastOption]

private theorem lastOption_terminal (q : ℕ) :
    lastOption q ∘ terminalFace q = (fun _ => none) := by
  funext i
  change lastOption q (Fin.last (q+1)) = none
  simp [lastOption]

def parameterize {K : Type} {n : K → ℕ} (p : NerveCoordinates X n α)
    {q : ℕ} (e : Fin (q+1) → K) (w : Weights q) : Pieces α X :=
  ⟨q, n ∘ e, p.precomp e, w⟩

private theorem parameterize_cast {K : Type} {n m : K → ℕ} (h : n = m) (p : NerveCoordinates X n α)
    {q : ℕ} (e : Fin (q+1) → K) (w : Weights q) :
    parameterize (NerveCoordinates.castSizes h p) e w = parameterize p e w := by
  subst m
  rfl

variable {q : ℕ} {n : Fin (q+1) → ℕ} {p : NerveCoordinates X n α}
  {v : TransportIdempotents α X} (F : p.Cone v)

def appendPoint (w : Weights q) (t : I) : Realization α X :=
  realize (parameterize (F.append 0) (lastOption q) (appendWeights w t))

theorem continuous_appendPoint (w : Weights q) : Continuous (appendPoint F w) := by
  have hw := (continuous_appendWeights q).comp (continuous_id.prodMk (continuous_const (y := w)))
  exact continuous_quot_mk.comp ((continuous_sigmaMk (i := q+1)).comp
    ((continuous_sigmaMk (i := _ ∘ lastOption q)).comp (continuous_const.prodMk hw)))

@[simp] theorem appendPoint_zero (w : Weights q) :
    appendPoint F w 0 = realize ⟨q,n,p,w⟩ := by
  unfold appendPoint
  rw [appendWeights_zero]
  have hf := (face_realize Fin.castSuccOrderEmb ((F.append 0).precomp (lastOption q)) w).symm
  change _ = realize (parameterize p id w)
  exact hf.trans (congrArg realize (show parameterize (F.append 0) (lastOption q ∘ Fin.castSuccOrderEmb) w =
      parameterize p id w by rw [lastOption_faces]; exact congrArg (fun V : NerveCoordinates X n α =>
        (⟨q,n,V,w⟩ : Pieces α X)) (F.append_precomp_some 0)))

@[simp] theorem appendPoint_one (w : Weights q) :
    appendPoint F w 1 = vertex (transportIdempotentEquiv v).2 := by
  unfold appendPoint
  rw [appendWeights_one]
  have hf := (face_realize (terminalFace q) ((F.append 0).precomp (lastOption q)) singletonWeights).symm
  exact hf.trans (congrArg realize (show parameterize (F.append 0) (lastOption q ∘ terminalFace q) singletonWeights =
      vertexPiece (transportIdempotentEquiv v).2 by
    rw [lastOption_terminal]
    exact congrArg (fun V : NerveCoordinates X (fun _ : Fin 1 => v.of.X.size) α =>
      (⟨0, (fun _ => v.of.X.size), V, singletonWeights⟩ : Pieces α X)) (F.append_precomp_none 0)))

theorem appendPoint_face {r : ℕ} (f : Fin (r+1) ↪o Fin (q+1)) (w : Weights r) (t : I) :
    appendPoint (F.restrict f) w t = appendPoint F (pushWeights f w) t := by
  unfold appendPoint
  rw [appendWeights_push]
  have hf := face_realize (appendFace f) ((F.append 0).precomp (lastOption q)) (appendWeights w t)
  refine (congrArg realize ?_).trans hf
  change parameterize ((F.restrict f).append 0) (lastOption r) (appendWeights w t) =
    parameterize (F.append 0) (lastOption q ∘ appendFace f) (appendWeights w t)
  rw [lastOption_appendFace, ← F.append_restrict f 0, parameterize_cast, F.append_independent (f 0) 0]
  rfl

def arrowPath (p q : TransportIdempotents α X) (u : p ⟶ q) :
    Path (vertex (transportIdempotentEquiv p).2) (vertex (transportIdempotentEquiv q).2) := by
  let c : (NerveCoordinates.constant (K := Fin 1) p).Cone q :=
    ⟨fun _ => u, fun i j => by
      have hij : j = i := Subsingleton.elim _ _
      subst j
      rw [(NerveCoordinates.constant p).id_transition]
      exact Category.id_comp u⟩
  refine ⟨⟨appendPoint c singletonWeights, continuous_appendPoint c singletonWeights⟩, ?_,
    appendPoint_one c singletonWeights⟩
  exact appendPoint_zero c singletonWeights

end Bost.CrossedProduct.TransportThickNerve
