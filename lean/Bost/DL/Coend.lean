import Bost.Loc.Compact

/-!
# The balanced product of orbit data with the spaces of idempotent pairs

A finite family of distinguished points in a union of orbits generates the
whole union precisely when its translates exhaust it. Such a marked space
is specified up to unique marked isomorphism by its transporters. A morphism
preserving the marks exists exactly when all transporters are included.
-/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


@[ext] structure Diagram (G : Type*) [Group G] (ι : Type) where
  arrows : Set (ι × G × ι)
  id : ∀ i, (i,1,i) ∈ arrows
  inv : ∀ i g j, (i,g,j) ∈ arrows → (j,g⁻¹,i) ∈ arrows
  comp : ∀ i g j h k, (i,g,j) ∈ arrows → (j,h,k) ∈ arrows → (i,g*h,k) ∈ arrows

instance : LE (Diagram G ι) where le a b := a.arrows ⊆ b.arrows

def diagram (G : Type*) [Group G] [MulAction G X] (l : ι → X) : Diagram G ι where
  arrows := {t | l t.1 = t.2.1 • l t.2.2}
  id i := (one_smul _ _).symm
  inv i g j h := by change l i = g • l j at h; change l j = g⁻¹ • l i; rw [h,inv_smul_smul]
  comp i g j h k h1 h2 := by
    change l i = g • l j at h1
    change l j = h • l k at h2
    exact h1.trans ((congrArg (g • ·) h2).trans (mul_smul g h _).symm)

abbrev Pair (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  {p : Matrix ι ι (Ell1 G 𝕜) × Matrix ι ι (Ell1 G 𝕜) //
    p.1 * p.1 = p.1 ∧ p.2 * p.2 = p.2}

def supp (p : Pair 𝕜 G ι) := {t : ι × G × ι |
  p.1.1 t.1 t.2.2 t.2.1 ≠ 0 ∨ p.1.2 t.1 t.2.2 t.2.1 ≠ 0}

abbrev Weight (X : Type*) [MulAction G X] (D : Diagram G ι) :=
  {l : ι → X // D ≤ diagram G l}
abbrev Coeff (𝕜 : Type) [RCLike 𝕜] (D : Diagram G ι) :=
  {p : Pair 𝕜 G ι // supp p ⊆ D.arrows}
abbrev Raw (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] := Σ D : Diagram G ι, Weight X D × Coeff 𝕜 D

/-- Balancing along maps of marked unions of orbits. -/
def balance (a b : Raw 𝕜 G X ι) : Prop :=
  a.1 ≤ b.1 ∧ a.2.1.1 = b.2.1.1 ∧ a.2.2.1 = b.2.2.1

abbrev Coend (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] := Quot (balance (𝕜 := 𝕜) (G := G) (X := X) (ι := ι))

abbrev Point (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] :=
  {x : (ι → X) × Pair 𝕜 G ι // supp x.2 ⊆ (diagram G x.1).arrows}

def realize (a : Raw 𝕜 G X ι) : Point 𝕜 G X ι :=
  ⟨(a.2.1.1,a.2.2.1), Set.Subset.trans a.2.2.2 a.2.1.2⟩

def eval : Coend 𝕜 G X ι → Point 𝕜 G X ι :=
  Quot.lift realize fun _ _ h => Subtype.ext (Prod.ext h.2.1 h.2.2)

def represent (x : Point 𝕜 G X ι) : Coend 𝕜 G X ι :=
  Quot.mk _ ⟨diagram G x.1.1, ⟨x.1.1,Set.Subset.rfl⟩, ⟨x.1.2,x.2⟩⟩

omit [TopologicalSpace X] in
@[simp] theorem eval_represent (x : Point 𝕜 G X ι) : eval (represent x) = x := rfl

omit [TopologicalSpace X] in
@[simp] theorem represent_eval (x : Coend 𝕜 G X ι) : represent (eval x) = x := by
  induction x using Quot.inductionOn with
  | _ y =>
    symm
    apply Quot.sound
    exact ⟨y.2.1.2,rfl,rfl⟩

theorem continuous_eval : Continuous (eval (𝕜 := 𝕜) (G := G) (X := X) (ι := ι)) := by
  unfold eval
  apply continuous_quot_lift
  refine continuous_sigma_iff.mpr fun D => ?_
  exact ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def chart (D : Diagram G ι) : Set (Point 𝕜 G X ι) :=
  {x | D ≤ diagram G x.1.1 ∧ supp x.1.2 ⊆ D.arrows}

theorem continuousOn_chart (D : Diagram G ι) :
    ContinuousOn represent (chart D : Set (Point 𝕜 G X ι)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : chart D → Weight X D × Coeff 𝕜 D :=
    fun x => (⟨x.1.1.1,x.2.1⟩,⟨x.1.1.2,x.2.2⟩)
  have hf : Continuous f := by
    have hc : Continuous fun x : (chart D : Set (Point 𝕜 G X ι)) => x.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (hc.fst.subtype_mk _).prodMk (hc.snd.subtype_mk _)
  refine (continuous_quot_mk.comp (continuous_sigmaMk.comp hf)).congr ?_
  intro x
  apply Quot.sound
  exact ⟨x.2.1,rfl,rfl⟩

end Bost.DL

