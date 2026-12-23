module

public import Bost.KK.Gluing.Joined

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

open unitInterval

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B : Obj.{u} 𝕜 G} {s t : I}

variable {x y z : A.Cycle B} {w : A.Cycle B.path}

def lower : C(I,I) := ⟨fun t => ⟨(t : ℝ) / 2,
  by constructor <;> linarith [t.2.1,t.2.2]⟩, by fun_prop⟩

def upper : C(I,I) := ⟨fun t => ⟨((t : ℝ) + 1) / 2,
  by constructor <;> linarith [t.2.1,t.2.2]⟩, by fun_prop⟩

theorem lower_zero : lower 0 = 0 := Subtype.ext (show (0:ℝ) / 2 = 0 by norm_num)

theorem upper_one : upper 1 = 1 := Subtype.ext (show ((1:ℝ) + 1) / 2 = 1 by norm_num)

theorem halves (t : I) : t ∈ Set.range lower ∨ t ∈ Set.range upper := by
  rcases le_total (t : ℝ) (1 / 2) with h|h
  · left
    refine ⟨⟨2 * (t : ℝ),by constructor <;> linarith [t.2.1]⟩,Subtype.ext ?_⟩
    change 2 * (t : ℝ) / 2 = (t : ℝ)
    ring
  · right
    refine ⟨⟨2 * (t : ℝ) - 1,by constructor <;> linarith [t.2.2]⟩,Subtype.ext ?_⟩
    change (2 * (t : ℝ) - 1 + 1) / 2 = (t : ℝ)
    ring

theorem paste {E : Type*} [TopologicalSpace E] (a b : C(I,E)) (h : a 1 = b 0) :
    ∃ d : C(I,E), d.comp lower = a ∧ d.comp upper = b := by
  let p : Path (a 0) (a 1) := ⟨a,rfl,rfl⟩
  let q : Path (a 1) (b 1) := ⟨b,h.symm,rfl⟩
  refine ⟨(p.trans q).toContinuousMap,?_,?_⟩
  · apply ContinuousMap.ext
    intro t
    change (p.trans q) (lower t) = a t
    have ht : (lower t : ℝ) ≤ 1 / 2 := by
      change (t : ℝ)/2 ≤ 1/2
      linarith [t.2.2]
    rw [← Path.extend_apply _ (lower t).property,Path.extend_trans_of_le_half _ _ ht]
    rw [show 2 * (lower t : ℝ) = (t : ℝ) from mul_div_cancel₀ _ two_ne_zero,
      Path.extend_apply _ t.property]
    rfl
  · apply ContinuousMap.ext
    intro t
    change (p.trans q) (upper t) = b t
    have ht : 1 / 2 ≤ (upper t : ℝ) := by
      change 1/2 ≤ ((t : ℝ) + 1)/2
      linarith [t.2.1]
    rw [← Path.extend_apply _ (upper t).property,Path.extend_trans_of_half_le _ _ ht]
    have hv : 2 * (upper t : ℝ) - 1 = (t : ℝ) := by
      change 2 * (((t:ℝ) + 1) / 2) - 1 = (t:ℝ)
      ring
    rw [hv,Path.extend_apply _ t.property]
    rfl

def restrictPath (B : Obj.{u} 𝕜 G) (p : C(I,I)) : EquivHom B.path B.path where
  toHom :=
    { toFun := fun b => b.comp p
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  equivariant _ _ := rfl

def pathDiagram (B : Obj.{u} 𝕜 G) : Diagram B.path B.path B.path B where
  l := restrictPath B lower
  r := restrictPath B upper
  f := B.ev 1
  g := B.ev 0
  comm d := congrArg d (Subtype.ext (show (1:ℝ) / 2 = (0+1)/2 by norm_num))
  norm_eq d := by
    apply le_antisymm
    · have hn : 0 ≤ max ‖d.comp lower‖ ‖d.comp upper‖ :=
        le_trans (norm_nonneg _) (le_max_left _ _)
      apply (ContinuousMap.norm_le d hn).mpr
      intro t
      rcases halves t with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact ((d.comp lower).norm_coe_le_norm u).trans (le_max_left _ _)
      · exact ((d.comp upper).norm_coe_le_norm u).trans (le_max_right _ _)
    exact max_le ((restrictPath B lower).norm_le d) ((restrictPath B upper).norm_le d)
  onto a b h := paste a b h

theorem surjective_eval (B : Obj.{u} 𝕜 G) (t : I) : Function.Surjective (B.ev t).toHom :=
  fun b => ⟨ContinuousMap.const I b,rfl⟩

def CycleMap.replace {U V : Obj.{u} 𝕜 G} {a : A.Cycle U} {b : A.Cycle V} {f : EquivHom U V}
    (F : CycleMap f a b) (g : EquivHom U V) (h : ∀ d, f.toHom d = g.toHom d) :
    CycleMap g a b where
  map := F.map
  right d e := by rw [F.right,h]
  inner e e' := by rw [F.inner,h]
  action := F.action
  grading := F.grading
  rep := F.rep
  operator := F.operator

theorem Joined.trans (hxy : Joined x y) (hyz : Joined y z) : Joined x z := by
  obtain ⟨p,hp,a,i,ha,hi⟩ := hxy
  obtain ⟨q,hq,j,b,hj,hb⟩ := hyz
  obtain ⟨d,hd,l,r,-,-,h⟩ := glue (pathDiagram B) i j hp hq hj (surjective_eval B 0)
    (i.full_of_surjective hi)
  have hl : Function.Surjective l.map := by
    intro e
    obtain ⟨e',he'⟩ := hj (i.map e)
    obtain ⟨u,hu,-⟩ := h e e' he'.symm
    exact ⟨u,hu⟩
  have hr : Function.Surjective r.map := by
    intro e'
    obtain ⟨e,he⟩ := hi (j.map e')
    obtain ⟨u,-,hu⟩ := h e e' he
    exact ⟨u,hu⟩
  let a' := (l.comp a).replace (B.ev 0) (fun d => congrArg d lower_zero)
  let b' := (r.comp b).replace (B.ev 1) (fun d => congrArg d upper_one)
  exact ⟨d,hd,a',b',ha.comp hl,hb.comp hr⟩

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem Joined.of_eq (hx : star x.operator = x.operator) (hy : star y.operator = y.operator)
    (h : Uniqueness.cl x = Uniqueness.cl y) : Joined x y := by
  let : Fact (IsCStar 𝕜 A.alg.carrier) := ⟨A.admissible.2.1⟩
  let : Fact (IsCStar 𝕜 B.alg.carrier) := ⟨B.admissible.2.1⟩
  suffices ∀ a b : {c : A.Cycle B // Uniqueness.IsSA c},
      Relation.EqvGen (Uniqueness.SAHomotopic A.alg.action B.alg.action) a b →
        Joined a.val b.val from
    this ⟨x,hx⟩ ⟨y,hy⟩ (Uniqueness.eqvGen_saHomotopic hx hy h)
  intro a b hab
  induction hab with
  | rel a b hr => exact Joined.of_homotopy a.property b.property hr.some
  | refl a => exact Joined.refl a.property
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Bost.KK.Gluing
