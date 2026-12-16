import Bost.DL.Orbit
import Bost.KRadial

/-!
# The flag resolution of the balanced product

A decreasing flag of transporter diagrams with barycentric parameters is
encoded by the heights of its arrows. At a positive height the arrows at or
above that height form a diagram. In a fibre over an idempotent pair the
support lies in every diagram of the flag.
-/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


abbrev Arrow (G : Type*) (ι : Type) := ι × G × ι
abbrev Heights (G : Type*) (ι : Type) := Arrow G ι → ℝ

structure Flag (w : Heights G ι) : Prop where
  nonneg : ∀ a, 0 ≤ w a
  le_one : ∀ a, w a ≤ 1
  id : ∀ i, 1 ≤ w (i,1,i)
  inv : ∀ i g j, w (i,g,j) ≤ w (j,g⁻¹,i)
  comp : ∀ i g j h k, min (w (i,g,j)) (w (j,h,k)) ≤ w (i,g*h,k)

namespace Flag
variable {v w : Heights G ι}

def level (hw : Flag w) (t : I) : Diagram G ι where
  arrows := {a | (t : ℝ) ≤ w a}
  id i := le_trans t.2.2 (hw.id i)
  inv i g j h := le_trans h (hw.inv i g j)
  comp i g j h k u v := le_trans (le_min u v) (hw.comp i g j h k)

omit [Fintype ι] in
theorem cut (hw : Flag w) (hv : Flag v) (s : I) :
    Flag (fun a => min (w a) (max (s : ℝ) (v a))) where
  nonneg a := le_min (hw.nonneg _) (le_max_of_le_left s.2.1)
  le_one a := le_trans (min_le_left _ _) (hw.le_one _)
  id i := le_min (hw.id i) (le_max_of_le_right (hv.id i))
  inv i g j := min_le_min (hw.inv _ _ _) (max_le_max le_rfl (hv.inv _ _ _))
  comp i g j h k := by
    refine le_min (le_trans (min_le_min (min_le_left _ _) (min_le_left _ _))
      (hw.comp i g j h k)) ?_
    apply le_trans (min_le_min (min_le_right _ _) (min_le_right _ _))
    rw [← max_min_distrib_left]
    exact max_le_max le_rfl (hv.comp i g j h k)

end Flag

def Admits (x : Point 𝕜 G X ι) (w : Heights G ι) : Prop :=
  Flag w ∧ (∀ a ∈ supp x.1.2, 1 ≤ w a) ∧ (∀ a, 0 < w a → a ∈ (diagram G x.1.1).arrows)

abbrev Bar (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] :=
  {p : Point 𝕜 G X ι × Heights G ι // Admits p.1 p.2}

omit [TopologicalSpace X] in
theorem Admits.cut {x : Point 𝕜 G X ι} {v w : Heights G ι}
    (hw : Admits x w) (hv : Admits x v) (s : I) :
    Admits x (fun a => min (w a) (max (s : ℝ) (v a))) :=
  ⟨hw.1.cut hv.1 s,fun _ h => le_min (hw.2.1 _ h) (le_max_of_le_right (hv.2.1 _ h)),
    fun a h => hw.2.2 a (lt_of_lt_of_le h (min_le_left _ _))⟩

def fiberPath {x : Point 𝕜 G X ι} (u v : {w | Admits x w}) :
    Path (⟨fun a => min (u.1 a) (v.1 a),by
      have h : (fun a => min (u.1 a) (max ((0 : I) : ℝ) (v.1 a))) =
          fun a => min (u.1 a) (v.1 a) := funext fun a => by simp [max_eq_right (v.2.1.nonneg a)]
      rw [← h]
      exact u.2.cut v.2 0⟩ : {w | Admits x w}) u where
  toFun s := ⟨_,u.2.cut v.2 s⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    exact continuous_const.min (continuous_subtype_val.max continuous_const)
  source' := Subtype.ext (funext fun a => by simp [max_eq_right (v.2.1.nonneg a)])
  target' := Subtype.ext (funext fun a => by
    simp [max_eq_left (v.2.1.le_one a),min_eq_left (u.2.1.le_one a)])

end Bost.DL
