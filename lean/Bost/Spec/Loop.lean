import Bost.Spec.Cube
open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

section
variable (𝕜 G X ι)

/-- Idempotent matrices over the ℓ¹ transport groupoid of the `G`-set `X`. Every index carries a label
in `X`, and the coefficient at `g` of the entry from `j` to `i` vanishes unless `l i = g • l j`. -/
abbrev Idems := { y : ((ι ⊕ ι → X) × Matrix (ι ⊕ ι) (ι ⊕ ι) (Ell1 G 𝕜)) //
    y.2 * y.2 = y.2 ∧ Ctrl y.1 y.2 }


variable [Center X]
def origin : Idems 𝕜 G X ι := ⟨(fun _ => Center.pt,base ι _),base_mul,ctrl_base _⟩
abbrev Loops (N : Type) := Ω^ N (Idems 𝕜 G X ι) (origin 𝕜 G X ι)
abbrev PiN (N : Type) := HomotopyGroup N (Idems 𝕜 G X ι) (origin 𝕜 G X ι)
end
variable [Center X]

def family (y : V → Idems 𝕜 G X ι) (h : Continuous y)
    (hc : ∃ K : Set V, IsCompact K ∧ ∀ z, z ∉ K → y z = origin _ _ _ _) :
    Std 𝕜 G X V where
  idx := ι
  f := {
    p := fun z => (y z).val.2
    q := fun _ => base ι _
    lab := fun i z => (y z).val.1 i
    cont_p := h.subtype_val.snd
    cont_q := continuous_const
    cont_lab := fun i => (continuous_apply i).comp h.subtype_val.fst
    idem_p := fun z => (y z).property.1
    idem_q := fun _ => base_mul
    ctrl_p := fun z => (y z).property.2
    ctrl_q := fun _ => ctrl_base _
    agree := by
      obtain ⟨K,hK,e⟩ := hc
      exact ⟨K,hK,fun z hz => congrArg (fun a => a.val.2) (e z hz)⟩ }
  fixed := fun _ => rfl

def fromLoop (p : Loops 𝕜 G X ι N) : Std 𝕜 G X (Euclid N) :=
  family (fun v => p (encode v)) (p.val.continuous.comp continuous_encode) (by
    refine ⟨Metric.closedBall 0 1,isCompact_closedBall _ _,fun v hv => p.property _ (encode_boundary ?_)⟩
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hv
    exact hv.le)

theorem fromLoop_homotopic {p q : Loops 𝕜 G X ι N} (h : GenLoop.Homotopic p q) :
    (fromLoop p).cls = (fromLoop q).cls := by
  obtain ⟨H⟩ := h
  let F := family (fun z : Euclid N × I => H (z.2,encode z.1))
    (H.continuous.comp (continuous_snd.prodMk (continuous_encode.comp continuous_fst))) (by
      refine ⟨Metric.closedBall 0 1 ×ˢ Set.univ,(isCompact_closedBall _ _).prod isCompact_univ,
        fun z hz => ?_⟩
      have hb : encode z.1 ∈ Cube.boundary N := encode_boundary (by
        by_contra! e
        exact hz ⟨by simpa using e.le,Set.mem_univ _⟩)
      exact (H.prop' z.2 _ hb).trans (p.property _ hb))
  have e0 : (F.at' 0).cls = (fromLoop p).cls := Std.cls_iso
    ⟨Equiv.refl (ι ⊕ ι), fun z i j => congrArg (fun a => a.val.2 i j) (H.apply_zero (encode z)),
      fun _ _ _ => rfl, fun z i => congrArg (fun a => a.val.1 i) (H.apply_zero (encode z))⟩
  have e1 : (F.at' 1).cls = (fromLoop q).cls := Std.cls_iso
    ⟨Equiv.refl (ι ⊕ ι), fun z i j => congrArg (fun a => a.val.2 i j) (H.apply_one (encode z)),
      fun _ _ _ => rfl, fun z i => congrArg (fun a => a.val.1 i) (H.apply_one (encode z))⟩
  rw [← e0,← e1]
  exact Std.cls_htpy F

def evalPi : PiN 𝕜 G X ι N → Std.K 𝕜 G X (Euclid N) :=
  Quotient.lift (fun p => (fromLoop p).cls) (fun _ _ h => fromLoop_homotopic h)

end Bost.Spec
