module

public import Bost.TopK.Periodicity
public import Bost.TopK.SizedMap
public import Bost.TopK.Assembly
public import Bost.Period.Formula

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope GenLoop
open Period (changeAxes extend)
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {j k l : ℤ} {r s a b : ℕ} {N : Type}

section
variable {A D : Type*} [NormedRing A] [NormedRing D] [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D]
    (f : A →A[𝕜] D)

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem map_shift (e : axis 𝕜 j r ≃ axis 𝕜 k s) (x : K 𝕜 A j) :
    map f k (shift e x) = shift e (map f j x) := by
  obtain ⟨a,p,rfl⟩ := exists_late r x
  rw [shift_family,map_classOf,shift_family]
  exact map_classAt f (s+a) _

theorem map_periodicity {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m) (x : K 𝕜 A j) :
    map f k (periodicity m h x) = periodicity m h (map f j x) := map_shift f _ x

end

open Strict OrHom
variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]

def matrices (p : OrbitLoop 𝕜 G X ι N) : Cubes (Ell1 G 𝕜) ι N :=
  post forget continuous_forget forget_unit p

omit [TopologicalSpace X] [Nonempty X] in
theorem forget_place (e : ι ⊕ α ≃ κ) (x : Coend 𝕜 G X ι) :
    forget ((changeIndex (coordinates 𝕜 G e)).act ((padR 𝕜 G ι α).act x)) =
      relabel e (blockSum (forget x) (reference _ α)) := by
  obtain ⟨O,v,p,rfl⟩ := fromOrbit_surj x
  rfl

theorem matrices_place (e : ι ⊕ α ≃ κ) (p : OrbitLoop 𝕜 G X ι N) :
    matrices (Telescope.place e p) = Cubes.place e (matrices p) :=
  GenLoop.ext _ _ fun x => forget_place e (p x)

theorem matrices_susp (p : OrbitLoop 𝕜 G X ι N) :
    matrices (OrHom.susp p) = Cubes.susp (𝕜:=𝕜) (matrices p) :=
  GenLoop.ext _ _ fun x => forget_bott (expand 1 (fun i : B 𝕜 => x (.inr i))) (p (fun i => x (.inl i)))

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem evaluate_level (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
    evaluate 𝕜 G X j (comparison.symm (level a (cls p))) = classAt a (matrices p) := by
  suffices ∀ (n : ℕ), Fintype.card ι ≤ (n+1) * Fintype.card (Width 𝕜 a) →
      evaluate 𝕜 G X j (comparison.symm (level a (cls p))) = classAt a (matrices p) from
    this _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))
  intro n hn
  induction n generalizing a ι with
  | zero =>
    have hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a) := by simpa using hn
    have he : level a (cls (Telescope.place (fit hp) p)) = level a (cls p) := by
      unfold Telescope.place Telescope.relabel
      rw [level_rename,level_right]
    rw [← he,← comparison_enter a (Telescope.place (fit hp) p),AddEquiv.symm_apply_apply,
      evaluate_enter,classAt_now a _ hp]
    exact congrArg classOf (matrices_place (fit hp) p)
  | succ n ih =>
    rw [← level_susp a p,← classAt_susp a (matrices p),← matrices_susp]
    exact ih (a+1) (OrHom.susp p) (bound_step hn)

def homologyPeriodicity (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X]
    (m : ℤ) (h : k = j + (bdim 𝕜 : ℤ) * m) : Limit 𝕜 G X j ≃+ Limit 𝕜 G X k :=
  (Telescope.comparison.trans (Period.equivalence (ordered (size_match h)))).trans
    Telescope.comparison.symm

theorem comparison_periodicity {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m) (x : Limit 𝕜 G X j) :
    Telescope.comparison (homologyPeriodicity X m h x) =
      Period.shift (ordered (size_match h)) (Telescope.comparison x) := by
  rw [homologyPeriodicity,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,AddEquiv.trans_apply]
  rfl

theorem induced_periodicity (u : OrHom.Arrow G X Y) {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m)
    (x : Limit 𝕜 G X j) :
    induced 𝕜 k u (homologyPeriodicity X m h x) = homologyPeriodicity Y m h (induced 𝕜 j u x) := by
  apply Telescope.comparison.injective
  rw [Telescope.natural,comparison_periodicity,comparison_periodicity,Telescope.natural]
  exact (DFunLike.congr_fun (Period.natural (ordered (size_match h)) u)
    (Telescope.comparison x)).symm

theorem evaluate_periodicity {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m) (x : Limit 𝕜 G X j) :
    evaluate 𝕜 G X k (homologyPeriodicity X m h x) = periodicity m h (evaluate 𝕜 G X j x) := by
  let e := ordered (size_match h)
  obtain ⟨a,p,rfl⟩ := Telescope.represents x
  let r := k.natAbs + m.toNat
  rw [← enter_later (Nat.le_add_left a r) p,evaluate_enter]
  let q : CubeAt 𝕜 G X j (r+a) := later (Nat.le_add_left a r) p
  change evaluate 𝕜 G X k (Telescope.comparison.symm
    (Period.shift e (Telescope.comparison (enter (r+a) q)))) = shift e (classOf (image q))
  rw [comparison_enter,Period.canonical_high,Period.value,evaluate_level,shift_family]
  rfl

theorem assembly_periodicity {m : ℤ} (h : k = j + (bdim 𝕜 : ℤ) * m)
    (x : Limit 𝕜 G (Proper.Simplex G) j) :
    assembly 𝕜 G k (homologyPeriodicity (Proper.Simplex G) m h x) =
      periodicity m h (assembly 𝕜 G j x) := evaluate_periodicity h x

end Bost.TopK
