module
public import Bost.Almost.DeRhamCorrectedBounds
public import Bost.Almost.DeRhamLocalTranspose
@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (D : Submodule ℂ (X × X)) (B : Y →L[ℂ] X →L[ℂ] ℂ)

theorem oddTranspose_graph_mem
    (K M : X →L[ℂ] X) (K' M' : Y →L[ℂ] Y)
    (hK : ∀ y x, B (K' y) x = B y (K x)) (hM : ∀ y x, B (M' y) x = B y (M x))
    (h : ∀ x ∈ D, (K x.1,M x.1-K x.2) ∈ D)
    (y : Y × Y) (hy : y ∈ pairingDualGraph B D) :
    (K' y.1,M' y.1-K' y.2) ∈ pairingDualGraph B D := by
  intro x hx
  have he := hy _ (h x hx)
  change B y.2 (K x.1) = B y.1 (M x.1-K x.2) at he
  change B (M' y.1-K' y.2) x.1=B (K' y.1) x.2
  rw [map_sub,sub_apply,hM,hK,hK,he,map_sub]
  abel

theorem wedgeTranspose_graph_mem (W : X →L[ℂ] X) (W' : Y →L[ℂ] Y)
    (hW : ∀ y x, B (W' y) x = B y (W x))
    (h : ∀ x ∈ D, (W x.1,-W (x.2+W x.1)) ∈ D)
    (y : Y × Y) (hy : y ∈ pairingDualGraph B D) :
    (W' y.1,-W' (y.2+W' y.1)) ∈ pairingDualGraph B D := by
  intro x hx
  have he := hy _ (h x hx)
  change B y.2 (W x.1) = B y.1 (-W (x.2+W x.1)) at he
  change B (-W' (y.2+W' y.1)) x.1 = B (W' y.1) x.2
  simp only [map_neg,map_add,neg_apply,add_apply] at he ⊢
  simp only [hW,he]
  abel

variable (E : Submodule ℂ (Y × Y))

def oddDualRestrict (K M : Y →L[ℂ] Y) (h : ∀ y ∈ E, (K y.1,y.1-M y.1-K y.2) ∈ E) : E →L[ℂ] E :=
  graphMatrixRestrict E K (1-M) (-1) (fun y hy => by
    have he : graphMatrix K (1-M) (-1) y = (K y.1,y.1-M y.1-K y.2) :=
      Prod.ext rfl (by
        change y.1-M y.1+(-1:ℂ) • K y.2 = y.1-M y.1-K y.2
        rw [neg_one_smul,← sub_eq_add_neg])
    rw [he]
    exact h y hy)

theorem oddDualRestrict_val (K M : Y →L[ℂ] Y) (h : ∀ y ∈ E, (K y.1,y.1-M y.1-K y.2) ∈ E) (y : E) :
    (oddDualRestrict E K M h y).val = (K y.val.1,y.val.1-M y.val.1-K y.val.2) :=
  Prod.ext rfl (by
    change y.val.1-M y.val.1+(-1:ℂ) • K y.val.2 = y.val.1-M y.val.1-K y.val.2
    rw [neg_one_smul,← sub_eq_add_neg])

def wedgeDualRestrict (W : Y →L[ℂ] Y) (h : ∀ y ∈ E, (W y.1,-W (y.2+W y.1)) ∈ E) : E →L[ℂ] E :=
  graphMatrixRestrict E W (-(W*W)) (-1) (fun y hy => by
    have he : graphMatrix W (-(W*W)) (-1) y = (W y.1,-W (y.2+W y.1)) :=
      Prod.ext rfl (by
        change -W (W y.1)+(-1:ℂ) • W y.2 = -W (y.2+W y.1)
        rw [neg_one_smul,map_add,neg_add,add_comm])
    rw [he]
    exact h y hy)

theorem wedgeDualRestrict_val (W : Y →L[ℂ] Y) (h : ∀ y ∈ E, (W y.1,-W (y.2+W y.1)) ∈ E) (y : E) :
    (wedgeDualRestrict E W h y).val = (W y.val.1,-W (y.val.2+W y.val.1)) :=
  Prod.ext rfl (by
    change -W (W y.val.1)+(-1:ℂ) • W y.val.2 = -W (y.val.2+W y.val.1)
    rw [neg_one_smul,map_add,neg_add,add_comm])

end Abstract

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp₁ : 1 < p) (hp : p ≠ ∞)

local notation "Y" => C.wLp (-s) q
local notation "B" => C.formBilinear (s := s) (p := p) (q := q)
local notation "D" => C.EdomDual (s := s) (p := p) (q := q)
local notation "k" => C.KOp (s := s) hp
local notation "e" => C.EOp (s := s) hp
local notation "kt" => C.formTranspose (q := q) hp₁ hp k
local notation "et" => C.formTranspose (q := q) hp₁ hp e
local notation "w" => C.rhoWedgeOp s p
local notation "wt'" => C.formTranspose (q := q) hp₁ hp w

theorem localKDualGraph_mem (y : Y × Y) (hy : y ∈ D) :
    (kt y.1,y.1-et y.1-kt y.2) ∈ D :=
  oddTranspose_graph_mem (C.Edom s p) B k (1-e) kt (1-et)
    (C.formTranspose_pair hp₁ hp k) (fun y x => by
      change B (y-et y) x=B y (x-e x)
      rw [map_sub,sub_apply,map_sub,C.formTranspose_pair]) (C.localKGraph_mem hp) y hy

def localKDualGraph : D →L[ℂ] D :=
  oddDualRestrict D kt et (C.localKDualGraph_mem hp₁ hp)

theorem localKDualGraph_val (y : D) : (C.localKDualGraph hp₁ hp y).val =
    (kt y.val.1,y.val.1-et y.val.1-kt y.val.2) :=
  oddDualRestrict_val D kt et (C.localKDualGraph_mem hp₁ hp) y

theorem localKDualGraph_norm : ‖C.localKDualGraph (s := s) (q := q) hp₁ hp‖ ≤ 1+‖e‖+2*‖k‖ := by
  have h := localKGraph_norm_aux D kt et (C.localKDualGraph hp₁ hp) (C.localKDualGraph_val hp₁ hp)
  exact h.trans (add_le_add (add_le_add_right (C.formTranspose_norm hp₁ hp e) 1)
    (mul_le_mul_of_nonneg_left (C.formTranspose_norm hp₁ hp k) (by norm_num)))

theorem wedgeDualGraph_mem (y : Y × Y) (hy : y ∈ D) :
    (wt' y.1,-wt' (y.2+wt' y.1)) ∈ D :=
  wedgeTranspose_graph_mem (C.Edom s p) B w wt' (C.formTranspose_pair hp₁ hp w) (fun x hx => by
    have h := (C.rhoWedgeGraph (t := s) (p := p) ⟨x,hx⟩).property
    rw [C.rhoWedgeGraph_val] at h
    exact h) y hy

def wedgeDualGraph : D →L[ℂ] D :=
  wedgeDualRestrict D wt' (C.wedgeDualGraph_mem hp₁ hp)

theorem wedgeDualGraph_val (y : D) : (C.wedgeDualGraph hp₁ hp y).val =
    (wt' y.val.1,-wt' (y.val.2+wt' y.val.1)) :=
  wedgeDualRestrict_val D wt' (C.wedgeDualGraph_mem hp₁ hp) y

theorem wedgeDualGraph_norm : ‖C.wedgeDualGraph (s := s) (q := q) hp₁ hp‖ ≤ C.rhoWedgeBound*(1+C.rhoWedgeBound) :=
  graphWedge_norm_aux D wt' (C.wedgeDualGraph hp₁ hp) C.rhoWedgeBound C.rhoWedgeBound_nonneg
    ((C.formTranspose_norm hp₁ hp w).trans C.rhoWedgeOp_norm) (C.wedgeDualGraph_val hp₁ hp)

end Chart
end Bost.Lafforgue
