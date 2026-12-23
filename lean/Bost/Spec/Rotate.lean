module

public import Bost.Spec.Stable

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

def rot (p q : Mat 𝕜 G ι) (s : ℝ) : Mat 𝕜 G (ι ⊕ ι) :=
  turn (s • (1 : Mat 𝕜 G ι)) * fromBlocks p 0 0 q * turn (-(s • (1 : Mat 𝕜 G ι)))

theorem rot_zero (p q : Mat 𝕜 G ι) : rot p q 0 = fromBlocks p 0 0 q := by simp [rot]
theorem rot_one (p q : Mat 𝕜 G ι) : rot p q 1 = fromBlocks q 0 0 p := by
  simp [rot,turn,upper,lower,fromBlocks_multiply]

theorem rot_self (p : Mat 𝕜 G ι) (s : ℝ) : rot p p s = fromBlocks p 0 0 p := by
  let z : Mat 𝕜 G ι := s • (1 : Mat 𝕜 G ι)
  let d := fromBlocks p (0 : Mat 𝕜 G ι) 0 p
  have e : z*p = p*z := by simp [z]
  have hu : upper (-z) * d = d * upper (-z) := by simp [upper,d,fromBlocks_multiply,e]
  have hl : lower z * d = d * lower z := by simp [lower,d,fromBlocks_multiply,e]
  have ht : turn z * d = d * turn z := by
    unfold turn
    rw [mul_assoc,hu,← mul_assoc,mul_assoc _ (lower z) d,hl,← mul_assoc,hu]
    simp only [mul_assoc]
  change turn z * d * turn (-z) = d
  rw [ht,mul_assoc,turn_cancel,mul_one]

theorem rot_idem {p q : Mat 𝕜 G ι} (hp : p*p=p) (hq : q*q=q) (s : ℝ) :
    rot p q s * rot p q s = rot p q s := by
  let z : Mat 𝕜 G ι := s • (1 : Mat 𝕜 G ι)
  let m := fromBlocks p (0 : Mat 𝕜 G ι) 0 q
  have hm : m * m = m := by simp [m,fromBlocks_multiply,hp,hq]
  have ht := turn_cancel (-z)
  rw [neg_neg] at ht
  change turn z * m * turn (-z) * (turn z * m * turn (-z)) = _
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (turn (-z)),ht,mul_one,mul_assoc (turn z) m m,hm]
  rfl

omit [TopologicalSpace X] in
theorem rot_ctrl {l : ι → X} {p q : Mat 𝕜 G ι} (hp : Ctrl l p) (hq : Ctrl l q) (s : ℝ) :
    Ctrl (Sum.elim l l) (rot p q s) := by
  have h := (Ctrl.one (G := G) (R := 𝕜) l).smul s
  exact ((ctrl_turn h).mul (hp.fromBlocks hq)).mul (ctrl_turn h.neg)

theorem rot_cont {p q : V → Mat 𝕜 G ι} {s : V → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hs : Continuous s) : Continuous fun z => rot (p z) (q z) (s z) := by
  have h : Continuous fun z => s z • (1 : Mat 𝕜 G ι) := hs.smul continuous_const
  exact ((cont_turn h).mul (hp.matrix_fromBlocks continuous_const continuous_const hq)).mul
    (cont_turn h.neg)

end Bost.Spec
