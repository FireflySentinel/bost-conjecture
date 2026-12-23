module

public import Bost.Strict.Entry

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

def live (y : Y 𝕜 G ι) (i : Slots ι) :=
  ∃ j, y.val.2 i j ≠ base ι _ i j ∨ y.val.2 j i ≠ base ι _ j i

def Single (y : Y 𝕜 G ι) :=
  ∀ i j, live y i → live y j → ∃ g : G, y.val.1 i = g • y.val.1 j

theorem origin_not_live (i : Slots ι) : ¬live (origin 𝕜 G (EFin G) ι) i :=
  fun ⟨_,h⟩ => h.elim (fun e => e rfl) (fun e => e rfl)

theorem eq_of_dead {y : Y 𝕜 G ι} (h : ∀ i, ¬ live y i) : y.val.2 = base ι _ := by
  exact Matrix.ext fun i j => by_contra fun e => h i ⟨j,Or.inl e⟩

variable [BottData 𝕜]

theorem tensor_control (y : Y 𝕜 G ι) (v : Euclid (B 𝕜)) :
    Ctrl (fun i => y.val.1 (rootIdx i)) (tensor y v) := by
  simpa only [zero_mul,Center.start] using tensor_ctrl y v 0

def together (y : Y 𝕜 G ι) (f : EFin G → Euclid (B 𝕜)) :
    Mat 𝕜 G (Slots (Next 𝕜 ι)) :=
  fun i j => tensor y (f (y.val.1 (rootIdx i))) i j

theorem together_ctrl (y : Y 𝕜 G ι) (f : EFin G → Euclid (B 𝕜)) :
    Ctrl (fun i => y.val.1 (rootIdx i)) (together y f) :=
  fun i j g h => tensor_control y (f (y.val.1 (rootIdx i))) i j g h

theorem together_arg (y : Y 𝕜 G ι) (f : EFin G → Euclid (B 𝕜))
    (hf : ∀ g : G, ∀ x, f (g • x) = f x) {i j : Slots (Next 𝕜 ι)}
    (h : together y f i j ≠ 0) :
    f (y.val.1 (rootIdx i)) = f (y.val.1 (rootIdx j)) := by
  by_contra hn
  apply h
  apply Ell1.ext
  intro g
  by_contra he
  exact hn ((congrArg f (together_ctrl y f i j g he)).trans (hf g _))

theorem together_idem (y : Y 𝕜 G ι) (f : EFin G → Euclid (B 𝕜))
    (hf : ∀ g : G, ∀ x, f (g • x) = f x) :
    together y f * together y f = together y f := by
  apply Matrix.ext
  intro i j
  let v := f (y.val.1 (rootIdx i))
  have e : tensor y v * tensor y v = tensor y v := (structureMap y v).property.1
  refine Eq.trans ?_ (congrArg (fun A => A i j) e)
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  change together y f i k * _ = together y f i k * _
  by_cases h : together y f i k = 0
  · rw [h,zero_mul,zero_mul]
  · have he : v = f (y.val.1 (rootIdx k)) := together_arg y f hf h
    rw [he]
    rfl

def along (y : Y 𝕜 G ι) (f : EFin G → Euclid (B 𝕜))
    (hf : ∀ g : G, ∀ x, f (g • x) = f x) : Y 𝕜 G (Next 𝕜 ι) :=
  ⟨(fun i => y.val.1 (rootIdx i),together y f),together_idem y f hf,together_ctrl y f⟩

theorem along_live {y : Y 𝕜 G ι} {f : EFin G → Euclid (B 𝕜)}
    {hf : ∀ g : G, ∀ x, f (g • x) = f x} {i : Slots (Next 𝕜 ι)} (h : live (along y f hf) i) :
    live y (rootIdx i) ∧ ‖f (y.val.1 (rootIdx i))‖ < 1/2 := by
  obtain ⟨j,hj⟩ := h
  constructor
  · refine ⟨rootIdx j,?_⟩
    rcases hj with hn|hn
    · exact Or.inl fun e => hn (tensor_inactive y _ i j e)
    · exact Or.inr fun e => hn (tensor_inactive y _ j i e)
  · by_contra! he
    rcases hj with hn|hn
    · exact hn (congrArg (fun A => A i j) (tensor_outer y he))
    · have e : f (y.val.1 (rootIdx j)) = f (y.val.1 (rootIdx i)) := by
        by_cases hij : j = i
        · rw [hij]
        · rw [base_off hij] at hn
          exact together_arg y f hf hn
      rw [← e] at he
      exact hn (congrArg (fun A => A j i) (tensor_outer y he))

end Bost.Strict
