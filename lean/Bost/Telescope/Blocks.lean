module

public import Bost.Telescope.Reindex

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]

def relabel (e : ι ≃ κ) (p : OrbitLoop 𝕜 G X ι N) : OrbitLoop 𝕜 G X κ N :=
  rename (coordinates 𝕜 G e) p

def place (e : ι ⊕ α ≃ κ) (p : OrbitLoop 𝕜 G X ι N) : OrbitLoop 𝕜 G X κ N :=
  relabel e (right α p)

omit [TopologicalSpace X] [Nonempty X] [BottData 𝕜] in
theorem change_trans (e : ι ≃ κ) (f : κ ≃ α) (y : Idems 𝕜 G X ι) :
    change f (change e y) = change (e.trans f) y := by
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) (Matrix.ext fun i k => ?_)
  · cases i <;> rfl
  · cases i <;> cases k <;> rfl

omit [Fintype N] in
theorem relabel_trans (e : ι ≃ κ) (f : κ ≃ α) (p : OrbitLoop 𝕜 G X ι N) :
    relabel f (relabel e p) = relabel (e.trans f) p := by
  apply GenLoop.ext
  intro x
  change (changeIndex (coordinates 𝕜 G f)).act ((changeIndex (coordinates 𝕜 G e)).act (p x)) =
    (changeIndex (coordinates 𝕜 G (e.trans f))).act (p x)
  obtain ⟨T,w,y,h⟩ := fromOrbit_surj (p x)
  rw [h]
  exact congrArg (fun z => cell w (reduce z)) (change_trans e f y)

omit [Fintype N] in
theorem relabel_refl (p : OrbitLoop 𝕜 G X ι N) : relabel (Equiv.refl ι) p = p := by
  apply GenLoop.ext
  intro x
  change (changeIndex (coordinates 𝕜 G (Equiv.refl ι))).act (p x) = p x
  obtain ⟨T,w,y,h⟩ := fromOrbit_surj (p x)
  rw [h]
  apply congrArg (fun z => cell w (reduce z))
  change change (Equiv.refl ι) y = y
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) (Matrix.ext fun i k => ?_)
  · cases i <;> rfl
  · cases i <;> cases k <;> rfl

omit [Fintype N] in
theorem relabel_right (e : ι ≃ κ) (f : α ≃ τ) (p : OrbitLoop 𝕜 G X ι N) :
    relabel (Equiv.sumCongr e f) (right α p) = right τ (relabel e p) := by
  apply GenLoop.ext
  intro x
  change (changeIndex (coordinates 𝕜 G (Equiv.sumCongr e f))).act ((padR 𝕜 G ι α).act (p x)) =
    (padR 𝕜 G κ τ).act ((changeIndex (coordinates 𝕜 G e)).act (p x))
  obtain ⟨T,w,y,h⟩ := fromOrbit_surj (p x)
  rw [h]
  let t := Classical.arbitrary T.T
  have he := change_sum e f y (idle 𝕜 G α t)
  rw [change_idle] at he
  exact congrArg (fun z => cell w (reduce z)) he

omit [Fintype N] in
theorem place_left (p : OrbitLoop 𝕜 G X ι N) :
    place (Equiv.sumComm ι κ) p = left κ p := by
  apply GenLoop.ext
  intro x
  change (changeIndex (coordinates 𝕜 G (Equiv.sumComm ι κ))).act ((padR 𝕜 G ι κ).act (p x)) =
    (padL 𝕜 G ι κ).act (p x)
  obtain ⟨T,w,y,h⟩ := fromOrbit_surj (p x)
  rw [h]
  exact congrArg (fun z => cell w (reduce z)) (change_swap y (idle 𝕜 G κ (Classical.arbitrary T.T)))

omit [Fintype N] in
theorem place_assoc (p : OrbitLoop 𝕜 G X ι N) :
    place (Equiv.sumAssoc ι κ α).symm p = right α (right κ p) := by
  apply GenLoop.ext
  intro x
  change (changeIndex (coordinates 𝕜 G (Equiv.sumAssoc ι κ α).symm)).act
    ((padR 𝕜 G ι (κ ⊕ α)).act (p x)) =
    (padR 𝕜 G (ι ⊕ κ) α).act ((padR 𝕜 G ι κ).act (p x))
  obtain ⟨T,w,y,h⟩ := fromOrbit_surj (p x)
  rw [h]
  let t := Classical.arbitrary T.T
  have he := change_assoc y (idle 𝕜 G κ t) (idle 𝕜 G α t)
  rw [block_idle] at he
  exact congrArg (fun z => cell w (reduce z)) he

omit [Fintype N] in
theorem place_empty (p : OrbitLoop 𝕜 G X ι N) :
    place (Equiv.sumEmpty ι Empty) p = p := by
  apply GenLoop.ext
  intro x
  change (changeIndex (coordinates 𝕜 G (Equiv.sumEmpty ι Empty))).act
    ((padR 𝕜 G ι Empty).act (p x)) = p x
  obtain ⟨T,w,y,h⟩ := fromOrbit_surj (p x)
  rw [h]
  exact congrArg (fun z => cell w (reduce z)) (change_empty y (Classical.arbitrary T.T))

end Bost.Telescope
