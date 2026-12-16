import Bost.TopK.Swing
import Bost.TopK.BottBlocks
import Bost.TopK.Limit
import Bost.Telescope.Smash

/-! # Loops of idempotent matrices of an arbitrary finite size -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope GenLoop
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α τ ρ : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
    {N : Type} {A : Type*} [NormedRing A]

/-- Based cubes in the space of idempotents with index set ι ⊕ ι. -/
abbrev Cubes (A : Type*) [NormedRing A] (ι : Type) [Fintype ι] [DecidableEq ι] (N : Type) :=
  Ω^ N (Proj A ι) (reference A ι)

namespace Cubes

def inCoords (e : ι ≃ κ) (p : Cubes A ι N) : Cubes A κ N :=
  post (relabel e) (continuous_relabel e) (relabel_ref e) p

def right (κ : Type) [Fintype κ] [DecidableEq κ] (p : Cubes A ι N) : Cubes A (ι ⊕ κ) N :=
  post (fun x => blockSum x (reference A κ)) (continuous_blockSum continuous_id continuous_const)
    blockSum_ref p

def left (κ : Type) [Fintype κ] [DecidableEq κ] (p : Cubes A ι N) : Cubes A (κ ⊕ ι) N :=
  post (fun x => blockSum (reference A κ) x) (continuous_blockSum continuous_const continuous_id)
    blockSum_ref p

/-- Adjoin a reference block and choose coordinates on the sum. -/
def place (e : ι ⊕ α ≃ κ) (p : Cubes A ι N) : Cubes A κ N := inCoords e (right α p)

theorem inCoords_trans (e : ι ≃ κ) (f : κ ≃ α) (p : Cubes A ι N) :
    inCoords f (inCoords e p) = inCoords (e.trans f) p :=
  GenLoop.ext _ _ fun x => relabel_trans e f (p x)

theorem inCoords_refl (p : Cubes A ι N) : inCoords (Equiv.refl ι) p = p :=
  GenLoop.ext _ _ fun x => relabel_refl (p x)

theorem inCoords_right (e : ι ≃ κ) (f : α ≃ τ) (p : Cubes A ι N) :
    inCoords (Equiv.sumCongr e f) (right α p) = right τ (inCoords e p) :=
  GenLoop.ext _ _ fun x => (relabel_sum e f (p x) (reference A α)).trans
    (congrArg (blockSum (relabel e (p x))) (relabel_ref f))

theorem inCoords_left (e : ι ≃ κ) (f : α ≃ τ) (p : Cubes A ι N) :
    inCoords (Equiv.sumCongr f e) (left α p) = left τ (inCoords e p) :=
  GenLoop.ext _ _ fun x => (relabel_sum f e (reference A α) (p x)).trans
    (congrArg (fun y => blockSum y (relabel e (p x))) (relabel_ref f))

theorem place_assoc (p : Cubes A ι N) :
    place (Equiv.sumAssoc ι κ α).symm p = right α (right κ p) :=
  GenLoop.ext _ _ fun x => (congrArg (fun y => relabel (Equiv.sumAssoc ι κ α).symm (blockSum (p x) y))
    (blockSum_ref (A:=A) (ι:=κ) (κ:=α)).symm).trans (relabel_assoc (p x) _ _)

theorem place_empty (p : Cubes A ι N) : place (Equiv.sumEmpty ι Empty) p = p :=
  GenLoop.ext _ _ fun x => relabel_empty (p x) _

theorem right_hom {p q : Cubes A ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (right κ p) (right κ q) := post_congr _ _ _ h

theorem inCoords_hom (e : ι ≃ κ) {p q : Cubes A ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (inCoords e p) (inCoords e q) := post_congr _ _ _ h

theorem place_hom (e : ι ⊕ α ≃ κ) {p q : Cubes A ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (place e p) (place e q) := inCoords_hom e (right_hom h)

theorem place_trans [DecidableEq N] (e : ι ⊕ α ≃ κ) (i : N) (p q : Cubes A ι N) :
    place e (transAt i p q) = transAt i (place e p) (place e q) := by
  apply GenLoop.ext
  intro x
  change relabel e (blockSum (transAt i p q x) (reference A α)) = _
  simp only [transAt,GenLoop.coe_copy]
  split <;> rfl

section
variable (𝕜) [NormedAlgebra 𝕜 A]
omit [BottData 𝕜]

include 𝕜 in
/-- The two positions of a block next to a reference block of the same size. -/
theorem interchange (p : Cubes A ι N) : GenLoop.Homotopic (right ι p) (left ι p) := by
  refine post_hom (p:=right ι p) (q:=left ι p)
    (fun z => swing 𝕜 z.1 (p z.2) (reference A ι))
    (continuous_swing 𝕜 continuous_fst (p.val.continuous.comp continuous_snd) continuous_const)
    (fun x => swing_zero 𝕜 (p x) _) (fun x => swing_one 𝕜 (p x) _) ?_
  intro t x hx
  rw [show p x = reference A ι from p.property x hx,swing_self,blockSum_ref]

include 𝕜 in
/-- A permutation of the coordinates is homotopic to the identity after one reference block. -/
theorem permuted (e : κ ≃ κ) (p : Cubes A κ N) :
    GenLoop.Homotopic (right κ (inCoords e p)) (right κ p) := by
  have h : inCoords (Equiv.sumCongr (Equiv.refl κ) e) (right κ p) = right κ p := by
    apply GenLoop.ext
    intro x
    refine (relabel_sum (Equiv.refl κ) e (p x) (reference A κ)).trans ?_
    rw [relabel_refl,relabel_ref]
    rfl
  have h' := inCoords_hom (Equiv.sumCongr (Equiv.refl κ) e) (interchange 𝕜 p)
  rw [h,inCoords_left] at h'
  exact (interchange 𝕜 (inCoords e p)).trans h'.symm

end

/-- q is p with a reference block adjoined, in some coordinates. -/
inductive Expands (p : Cubes A ι N) (q : Cubes A κ N) : Prop where
  | mk {α : Type} [Fintype α] [DecidableEq α] (e : ι ⊕ α ≃ κ) (he : place e p = q)

namespace Expands
variable {p : Cubes A ι N} {q : Cubes A κ N} {r : Cubes A ρ N}

theorem refl (p : Cubes A ι N) : Expands p p := ⟨_,place_empty p⟩

theorem right_block (p : Cubes A ι N) : Expands p (right κ p) :=
  ⟨Equiv.refl _,inCoords_refl _⟩

theorem trans (hp : Expands p q) (hq : Expands q r) : Expands p r := by
  obtain ⟨e,rfl⟩ := hp
  obtain ⟨f,rfl⟩ := hq
  rename_i α _ _ τ _ _
  refine ⟨((Equiv.sumAssoc ι α τ).symm.trans (Equiv.sumCongr e (Equiv.refl τ))).trans f,?_⟩
  unfold place
  rw [← inCoords_trans,← inCoords_trans,← show place (Equiv.sumAssoc ι α τ).symm p =
      inCoords (Equiv.sumAssoc ι α τ).symm (right (α ⊕ τ) p) from rfl,
    place_assoc,inCoords_right]

theorem size (h : Expands p q) : Fintype.card ι ≤ Fintype.card κ := by
  obtain ⟨e,-⟩ := h
  rw [← Fintype.card_congr e,Fintype.card_sum]
  exact Nat.le_add_right _ _

theorem permute {q' : Cubes A κ N} (h : Expands p q) (h' : Expands p q') :
    ∃ e : κ ≃ κ, inCoords e q = q' := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨f,rfl⟩ := h'
  rename_i α _ _ τ _ _
  have he := Fintype.card_congr e
  have hf := Fintype.card_congr f
  rw [Fintype.card_sum] at he hf
  let d := Fintype.equivOfCardEq (show Fintype.card α = Fintype.card τ by omega)
  use (e.symm.trans (Equiv.sumCongr (Equiv.refl ι) d)).trans f
  unfold place
  rw [← inCoords_trans,← inCoords_trans,inCoords_trans e e.symm,Equiv.self_trans_symm,
    inCoords_refl,inCoords_right,inCoords_refl]

include 𝕜 in
omit [BottData 𝕜] in
theorem padded [NormedAlgebra 𝕜 A] {q' : Cubes A κ N} (h : Expands p q) (h' : Expands p q') :
    GenLoop.Homotopic (right κ q) (right κ q') := by
  obtain ⟨e,rfl⟩ := h.permute h'
  exact (permuted 𝕜 e q).symm

end Expands

/-! ## Multiplication by the Bott class -/

variable [NormedAlgebra 𝕜 A]

def susp (p : Cubes A ι N) : Cubes A (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  Strict.smash (𝕜:=𝕜) bott (continuous_bott continuous_snd continuous_fst) bott_ref bott_outer p

theorem advance_eq {j : ℤ} {a : ℕ} (p : Family 𝕜 A j a) :
    advance p = right (Next 𝕜 (Width 𝕜 a)) (susp (𝕜:=𝕜) p) := rfl

theorem susp_hom {p q : Cubes A ι N} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (susp (𝕜:=𝕜) p) (susp q) :=
  Strict.smash_hom (𝕜:=𝕜) bott (continuous_bott continuous_snd continuous_fst) bott_ref bott_outer h

theorem susp_trans [DecidableEq N] (i : N) (p q : Cubes A ι N) :
    susp (𝕜:=𝕜) (transAt i p q) = transAt (.inl i) (susp p) (susp q) :=
  Strict.smash_trans (𝕜:=𝕜) bott (continuous_bott continuous_snd continuous_fst)
    bott_ref bott_outer i p q

theorem susp_inCoords (e : ι ≃ κ) (p : Cubes A ι N) :
    susp (inCoords e p) = inCoords (nextEquiv 𝕜 e) (susp p) :=
  GenLoop.ext _ _ fun x => bott_relabel (expand 1 (fun i : B 𝕜 => x (.inr i))) e
    (p (fun i => x (.inl i)))

theorem susp_right (p : Cubes A ι N) :
    susp (right κ p) = inCoords (distribute 𝕜 ι κ).symm (right (Next 𝕜 κ) (susp p)) := by
  apply GenLoop.ext
  intro x
  let v := expand 1 (fun i : B 𝕜 => x (.inr i))
  refine (bott_sum v (p (fun i => x (.inl i))) (reference A κ)).trans ?_
  rw [bott_ref]
  rfl

theorem Expands.suspend {p : Cubes A ι N} {q : Cubes A κ N} (h : Expands p q) :
    Expands (susp (𝕜:=𝕜) p) (susp q) := by
  obtain ⟨e,rfl⟩ := h
  rename_i α _ _
  refine ⟨(distribute 𝕜 ι α).symm.trans (nextEquiv 𝕜 e),?_⟩
  unfold place
  rw [susp_inCoords,susp_right,inCoords_trans]

end Cubes

end Bost.TopK
