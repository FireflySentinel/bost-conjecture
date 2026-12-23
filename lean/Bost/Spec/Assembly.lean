module

public import Bost.Spec.Limit
public import Bost.DL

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

open Cyc
variable [Center X] [BottData 𝕜]

def forget (y : Idems 𝕜 G X ι) : Idems 𝕜 G Pt ι :=
  ⟨(fun _ => default,y.val.2),y.property.1,fun _ _ _ _ => rfl⟩

omit [DecidableEq ι] [Center X] [BottData 𝕜] in
theorem continuous_forget : Continuous (forget (𝕜 := 𝕜) (G := G) (X := X) (ι := ι)) := by
  unfold forget
  exact (continuous_const.prodMk (continuous_subtype_val.snd)).subtype_mk _

def collapse (p : Loops 𝕜 G X ι N) : Loops 𝕜 G Pt ι N :=
  ⟨⟨fun x => forget (p x),continuous_forget.comp p.val.continuous⟩,fun x hx => by
      change forget (p x) = _
      rw [show p x = origin _ _ _ _ from p.property x hx]
      rfl⟩

omit [BottData 𝕜] in
theorem collapse_cls (p : Loops 𝕜 G X ι N) :
    (fromLoop (collapse p)).f.cls =
      KC.map (fun _ => (default : Pt)) continuous_const (fun _ _ => rfl) (fromLoop p).f.cls :=
  Fam.cls_map (fun _ => (default : Pt)) continuous_const (fun _ _ => rfl) (fromLoop p).f

omit [Fintype N] in
theorem collapse_susp (p : Loops 𝕜 G X ι N) : collapse (suspend p) = suspend (collapse p) := by
  apply GenLoop.ext
  intro x
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) rfl

def incl {j : ℤ} (a : ℕ) : Level 𝕜 G X j a →+ StablePi 𝕜 G X j :=
  AddCommGroup.DirectLimit.of _ _ a

theorem comparison_incl {j : ℤ} (a : ℕ) (x : Level 𝕜 G X j a) :
    comparison j (incl a x) = DL.incl a (levelEquiv j a x) :=
  AddCommGroup.DirectLimit.map_apply_of _
    (fun i k h => AddMonoidHom.ext fun y => transition_equiv j i k h y) _

def assembly (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    StablePi 𝕜 G (EFin G) j →+ StablePi 𝕜 G Pt j :=
  (comparison j).symm.toAddMonoidHom.comp
    ((Bost.assembly 𝕜 G j).comp (comparison j).toAddMonoidHom)

theorem assembly_loop {j : ℤ} (a : ℕ) (p : Loops 𝕜 G (EFin G) ι (axis 𝕜 j a)) :
    assembly 𝕜 G j (incl a (Stage.ofLoop p).cls) =
      incl a (Stage.ofLoop (collapse p)).cls := by
  apply (comparison j).injective
  simp only [assembly,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply,
    comparison_incl]
  have e : ∀ x : KC 𝕜 G (EFin G) (LV 𝕜 j a), Bost.assembly 𝕜 G j (DL.incl a x) =
      DL.incl a (KC.map (fun _ => (default : Pt)) continuous_const (fun _ _ => rfl) x) :=
    fun x => AddCommGroup.DirectLimit.map_apply_of _
      (fun i k h => AddMonoidHom.ext fun y => map_bottTrans 𝕜 G (EFin G)
        (fun _ => (default : Pt)) continuous_const (fun _ _ => rfl) _ i k h y) _
  rw [e]
  simp only [levelEquiv,AddEquiv.trans_apply,Stage.comparison_loop,collapse_cls]
  exact congrArg (DL.incl a) (KC.map_comap (fun _ => (default : Pt))
    continuous_const (fun _ _ => rfl) (chart 𝕜 j a) (chart 𝕜 j a).isProperMap (fromLoop p).f.cls)

theorem assembly_bijective_of_transfer (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (G : Type*) [Group G] (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) (j : ℤ) :
    Function.Bijective (assembly 𝕜 G j) :=
  (comparison j).symm.bijective.comp
    ((Bost.assembly_bijective_of_transfer 𝕜 G hT j).comp (comparison j).bijective)

end Bost.Spec
