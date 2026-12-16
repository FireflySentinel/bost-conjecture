import Bost.KDefs

noncomputable section
namespace Bost

open AddCommGroup.DirectLimit

/-- An elementwise criterion for an isomorphism of sequential direct limits. -/
theorem limit_bijective {A B : ℕ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    {f : ∀ i j, i ≤ j → A i →+ A j} {g : ∀ i j, i ≤ j → B i →+ B j}
    [DirectedSystem B fun i j h => g i j h]
    (u : ∀ i, A i →+ B i) (hu : ∀ i j h, (u j).comp (f i j h) = (g i j h).comp (u i))
    (hi : ∀ i x, u i x = 0 → ∃ j h, f i j h x = 0)
    (hs : ∀ i y, ∃ j h x, u j x = g i j h y) :
    Function.Bijective (AddCommGroup.DirectLimit.map u hu) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    induction z using AddCommGroup.DirectLimit.induction_on with
    | _ i x =>
      rw [map_apply_of]
      intro hx
      obtain ⟨j,h,hj⟩ := of.zero_exact i _ hx
      have he : u j (f i j h x) = 0 := (DFunLike.congr_fun (hu i j h) x).trans hj
      obtain ⟨k,h',hk⟩ := hi j _ he
      rw [← of_f (f := f) h x, ← of_f (f := f) h' (f i j h x), hk, map_zero]
  · intro z
    induction z using AddCommGroup.DirectLimit.induction_on with
    | _ i y =>
      obtain ⟨j,h,x,hx⟩ := hs i y
      exact ⟨of A f j x, by rw [map_apply_of, hx, of_f]⟩

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] (U : Type) [TopologicalSpace U]

theorem bott_directed :
    DirectedSystem (fun a => KC 𝕜 G X (U × (Fin a → BR 𝕜)))
      (fun i j h => bottTrans 𝕜 G X U i j h) where
  map_self := by intros; simp
  map_map := by
    intro k j i hij hjk x
    induction k, hjk using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      rw [bottTrans_succ 𝕜 G X U j k h, bottTrans_succ 𝕜 G X U i k (hij.trans h),
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ih]

def forgetLab : KC 𝕜 G (EFin G) U →+ KC 𝕜 G Pt U :=
  KC.map (fun _ => default) continuous_const (fun _ _ => rfl)

def StageInj : Prop :=
  ∀ a (x : KC 𝕜 G (EFin G) (U × (Fin a → BR 𝕜))), forgetLab 𝕜 G _ x = 0 →
    ∃ b h, bottTrans 𝕜 G (EFin G) U a b h x = 0

def StageSurj : Prop :=
  ∀ a (y : KC 𝕜 G Pt (U × (Fin a → BR 𝕜))),
    ∃ b h x, forgetLab 𝕜 G _ x = bottTrans 𝕜 G Pt U a b h y

theorem assembly_of_stages (j : ℤ)
    (hi : StageInj 𝕜 G (Fin (j + (bdim 𝕜 : ℤ) * |j|).toNat → ℝ))
    (hs : StageSurj 𝕜 G (Fin (j + (bdim 𝕜 : ℤ) * |j|).toNat → ℝ)) :
    Function.Bijective (assembly 𝕜 G j) := by
  let := bott_directed 𝕜 G Pt (Fin (j + (bdim 𝕜 : ℤ) * |j|).toNat → ℝ)
  unfold assembly KGeom.map
  exact limit_bijective _ _ hi hs

end Bost
