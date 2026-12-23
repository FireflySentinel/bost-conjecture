module

public import Bost.Strict.Gate

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

def tail (t : ℕ → ℝ) := fun n => t (n+1)
@[fun_prop] theorem continuous_tail : Continuous tail := continuous_pi fun _ => continuous_apply _

def active : List (Patch G) → (ℕ → ℝ) → EFin G → Prop
  | [], _, _ => True
  | P :: ps, t, x => |t 0 - P.coord x| ≤ 1/8 ∧ active ps (tail t) x

def realign : List (Patch G) → (ℕ → ℝ) → EFin G → EFin G
  | [], _, x => x
  | P :: ps, t, x => P.apply (t 0) x (realign ps (tail t) x)

theorem realign_smul (ps : List (Patch G)) (t : ℕ → ℝ) (x : EFin G) (g : G) :
    realign ps t (g • x) = g • realign ps t x := by
  induction ps generalizing t with
  | nil => rfl
  | cons P ps ih => rw [realign,realign,ih,P.smul]

theorem continuous_realign (ps : List (Patch G)) :
    Continuous fun z : (ℕ → ℝ) × EFin G => realign ps z.1 z.2 := by
  induction ps with
  | nil => exact continuous_snd
  | cons P ps ih =>
    exact P.cont_apply.comp (((continuous_apply 0).comp continuous_fst).prodMk
      (continuous_snd.prodMk (ih.comp ((continuous_tail.comp continuous_fst).prodMk continuous_snd))))

theorem active_coord {ps : List (Patch G)} {t : ℕ → ℝ} {x y : EFin G}
    (hx : active ps t x) (hy : active ps t y) (P : Patch G) (hp : P ∈ ps) :
    |P.coord x - P.coord y| ≤ 1/4 := by
  induction ps generalizing t with
  | nil => simp at hp
  | cons Q ps ih =>
    rw [active,abs_le] at hx hy
    rcases List.mem_cons.mp hp with rfl|h
    · rw [abs_le]
      constructor <;> linarith [hx.1,hy.1]
    · exact ih hx.2 hy.2 h

theorem align_prefix (ps qs : List (Patch G)) {t : ℕ → ℝ} {x y : EFin G}
    (hx : active (ps++qs) t x) (hy : active (ps++qs) t y) (g : G)
    (h : ∀ P ∈ ps, dist1 x (g • y) < P.r) (hc : ∃ P ∈ ps, P.coord x < 1/4) :
    realign (ps++qs) t x = g • realign (ps++qs) t y := by
  induction ps generalizing t with
  | nil => simp at hc
  | cons P ps ih =>
    rw [List.cons_append,active] at hx hy
    rw [List.cons_append,realign,realign]
    refine P.match_of_active hx.1 hy.1 g (h _ (by simp)) ?_
    obtain ⟨Q,hQ,e⟩ := hc
    rcases List.mem_cons.mp hQ with rfl|hq
    · exact Or.inr e
    · exact Or.inl (ih hx.2 hy.2 (fun R hr => h R (List.mem_cons_of_mem _ hr)) ⟨Q,hq,e⟩)

end Bost.Strict
