module

public import Bost.DL.Resolve

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

open ContinuousMap

def ptResolution : Resolution 𝕜 G Pt ι where
  lift := ⟨fun x => ⟨(x,fun _ => 1),
    ⟨⟨fun _ => zero_le_one,fun _ => le_rfl,fun _ => le_rfl,fun _ _ _ => le_rfl,
      fun _ _ _ _ _ => min_le_left _ _⟩,fun _ _ => le_rfl,fun _ _ => Subsingleton.elim _ _⟩⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  left := sameProj (fun _ => rfl) (fun _ h => h)
  right := HomotopicWith.refl _ (fun _ h => h)

abbrev ProperPoint (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  Point 𝕜 G (EFin G) ι
abbrev ProperBar (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  Bar 𝕜 G (EFin G) ι

namespace Smoothing
variable (S : Smoothing 𝕜 G ι)

def project : C(ProperPoint 𝕜 G ι, FinPair 𝕜 G ι) :=
  ⟨fun x => ⟨x.1.2,(diagram_finite x.1.1).subset x.2⟩,continuous_subtype_val.snd.subtype_mk _⟩

def move (s : I) (x : ProperPoint 𝕜 G ι) : ProperPoint 𝕜 G ι :=
  ⟨(x.1.1,S.slide s (project x)),S.slide_le _ _ _ x.2⟩

theorem continuous_move : Continuous fun z : I × ProperPoint 𝕜 G ι => S.move z.1 z.2 := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).fst.prodMk
    (S.continuous_slide.comp (continuous_fst.prodMk (project.continuous.comp continuous_snd)))

theorem move_zero (x : ProperPoint 𝕜 G ι) : S.move 0 x = x :=
  Subtype.ext (Prod.ext rfl (S.slide_zero _))

def lift : C(ProperPoint 𝕜 G ι, ProperBar 𝕜 G ι) :=
  ⟨fun x => ⟨(S.move 1 x,S.w (project x)),S.flag _, S.slide_full _,
    fun a h => S.bounded _ a h _ x.2⟩,by
    apply Continuous.subtype_mk
    exact (S.continuous_move.comp (continuous_const.prodMk continuous_id)).prodMk
      (S.w.continuous.comp project.continuous)⟩

def carry (s : I) (x : ProperBar 𝕜 G ι) : ProperBar 𝕜 G ι :=
  ⟨(S.move s (forget x),x.1.2),x.2.1,fun _ h =>
    S.slide_le s (project (forget x)) (x.2.1.level 1)
      (fun _ ha => x.2.2.1 _ ha) h,x.2.2.2⟩

theorem continuous_carry : Continuous fun z : I × ProperBar 𝕜 G ι => S.carry z.1 z.2 := by
  apply Continuous.subtype_mk
  exact (S.continuous_move.comp (continuous_fst.prodMk (forget.continuous.comp continuous_snd))).prodMk
    (continuous_subtype_val.comp continuous_snd).snd

def resolution : Resolution 𝕜 G (EFin G) ι where
  lift := S.lift
  left := by
    let f : C(ProperBar 𝕜 G ι,ProperBar 𝕜 G ι) :=
      ⟨_,S.continuous_carry.comp (continuous_const (y := (1 : I)) |>.prodMk continuous_id)⟩
    have h : (ContinuousMap.id _).HomotopicWith f
        (fun F => ∀ x, diag (forget x) → diag (forget (F x))) :=
      ⟨{
        toFun := fun z => S.carry z.1 z.2
        continuous_toFun := S.continuous_carry
        map_zero_left := fun x => Subtype.ext (Prod.ext (S.move_zero _) rfl)
        map_one_left := fun _ => rfl
        prop' := fun t x hx => S.slide_diag t (project (forget x)) hx
      }⟩
    exact h.trans (sameProj (fun _ => rfl) (fun x hx => S.slide_diag 1 (project (forget x)) hx))
  right := ⟨{
    toFun := fun z => S.move z.1 z.2
    continuous_toFun := S.continuous_move
    map_zero_left := S.move_zero
    map_one_left := fun _ => rfl
    prop' := fun t x hx => S.slide_diag t (project x) hx
  }⟩

end Smoothing

def properResolution : Resolution 𝕜 G (EFin G) ι := smoothing.some.resolution

end Bost.DL
