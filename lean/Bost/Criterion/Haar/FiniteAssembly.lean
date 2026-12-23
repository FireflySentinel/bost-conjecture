module

public import Bost.Criterion.Haar.AssemblyPair
public import Bost.Criterion.Haar.AssemblyCone
public import Bost.KK.Orbit.FiniteStage

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

universe w'

open KK.Orbit Factorization

variable {V : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w'}}
    {F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}}
    (η : ∀ A, V.obj A →+ F.obj A)
    (hn : ∀ {A B : Obj.{u} 𝕜 G} (f : A ⟶ B) (x : V.obj A), η B (V.map f x) = F.map f (η A x))

def IsAssemblyIso (A : Obj.{u} 𝕜 G) : Prop :=
  ∀ n, Function.Bijective (η ((functorIterate KK.suspension n).obj A))

private theorem iteration_additive (n : ℕ) :
    (functorIterate (suspension : Obj.{u} 𝕜 G ⥤ _) n).Additive := by
  induction n with
  | zero => rw [functorIterate]; infer_instance
  | succ n ih => rw [functorIterate]; infer_instance

variable [V.Additive] [F.Additive]

theorem ConeExact.iterate (h : ConeExact V) (n : ℕ) :
    ConeExact (functorIterate KK.suspension n ⋙ V) := by
  induction n with
  | zero => rw [functorIterate]; exact h
  | succ n ih =>
    have := iteration_additive.{u} (G := G) (𝕜 := 𝕜) n
    rw [functorIterate]
    intro A B f
    exact ih.suspension f

theorem bijective_zero : Function.Bijective (η Obj.zero) := by
  have h : 𝟙 (Obj.zero : Obj.{u} 𝕜 G) = 0 := Subsingleton.elim _ _
  have hz (x : V.obj Obj.zero) : x = 0 :=
    ConcreteCategory.congr_hom ((V.map_id _).symm.trans
      ((congrArg V.map h).trans (V.map_zero _ _))) x
  have hz' (y : F.obj Obj.zero) : y = 0 :=
    ConcreteCategory.congr_hom ((F.map_id _).symm.trans
      ((congrArg F.map h).trans (F.map_zero _ _))) y
  exact ⟨fun a b _ => (hz a).trans (hz b).symm,fun y => ⟨0,(map_zero _).trans (hz' y).symm⟩⟩

include hn in
omit [F.Additive] [V.Additive] in
theorem iso_of_suspended {A : Obj.{u} 𝕜 G} (hs : IsAssemblyIso η A.susp) :
    IsAssemblyIso η A := by
  intro n
  cases n with
  | zero =>
    let e : (functorIterate KK.suspension 8).obj A ≅ A :=
      (suspensionIterateIso 8).symm.app A ≪≫ suspensionPeriodicity.app A
    exact bijective_iso η hn e (hs 7)
  | succ n => exact hs n


inductive FiniteAssemblyStage (P : Obj.{u} 𝕜 G → Prop) : Obj.{u} 𝕜 G → Prop
  | zero : FiniteAssemblyStage P Obj.zero
  | basic {A : Obj.{u} 𝕜 G} : P A → FiniteAssemblyStage P A
  | pair {A B} (h : FiniteAssemblyStage P A) (k : FiniteAssemblyStage P B) :
      FiniteAssemblyStage P (prodObj A B)
  | iso {A B} (e : A ≅ B) (h : FiniteAssemblyStage P A) : FiniteAssemblyStage P B
  | cofiber {A B Q} (f : EquivHom A B) (e : Q.susp ≅ KKCone.obj f)
      (h : FiniteAssemblyStage P A) (k : FiniteAssemblyStage P B) : FiniteAssemblyStage P Q

include hn in
theorem finite_assembly_generated (P : Obj.{u} 𝕜 G → Prop)
    (hV : ConeExact V) (hF : ConeExact F)
    (ho : ∀ (A : Obj.{u} 𝕜 G), P A → IsAssemblyIso η A)
    {A : Obj.{u} 𝕜 G} (hA : FiniteAssemblyStage P A) : IsAssemblyIso η A := by
  induction hA with
  | zero =>
    intro n
    let I := functorIterate (suspension : Obj.{u} 𝕜 G ⥤ _) n
    have : I.Additive := iteration_additive n
    exact bijective_zero (V := I ⋙ V) (F := I ⋙ F) (fun B => η (I.obj B))
  | basic h => exact ho _ h
  | @pair A B _ _ hA hB =>
    intro n
    let I := functorIterate (suspension : Obj.{u} 𝕜 G ⥤ _) n
    have : I.Additive := iteration_additive n
    exact bijective_pair (V := I ⋙ V) (F := I ⋙ F) (fun D => η (I.obj D))
      (fun f => hn (I.map f)) _ _ _ _ (prod_sum A B) (hA n) (hB n)
  | iso e _ h =>
    intro n
    exact bijective_iso η hn ((functorIterate suspension n).mapIso e) (h n)
  | @cofiber A B Q f e _ _ hA hB =>
    apply iso_of_suspended η hn
    intro n
    let I := functorIterate (suspension : Obj.{u} 𝕜 G ⥤ _) n
    have : I.Additive := iteration_additive n
    apply bijective_iso η hn (I.mapIso e.symm)
    exact bijective_cone (V := I ⋙ V) (F := I ⋙ F) (fun D => η (I.obj D))
      (fun a => hn (I.map a)) (hV.iterate n) (hF.iterate n) f (hA n) (hB n)
      (hA (n+1)) (hB (n+1))

include hn in
theorem finite_assembly (hV : ConeExact V) (hF : ConeExact F)
    (ho : ∀ (A : Obj.{u} 𝕜 G) (U : CompactOpenStage G), IsAssemblyIso η (stage A U))
    {A : Obj.{u} 𝕜 G} (hA : FiniteStage A) : IsAssemblyIso η A := by
  let P : Obj.{u} 𝕜 G → Prop := fun D => ∃ X U, D = stage X U
  have hp : FiniteAssemblyStage P A := by
    induction hA with
    | zero => exact .zero
    | orbit X U => exact .basic ⟨X,U,rfl⟩
    | pair _ _ h k => exact .pair h k
    | iso e _ h => exact .iso e h
    | cofiber f e _ _ h k => exact .cofiber f e h k
  exact finite_assembly_generated η hn P hV hF
    (fun D h => by obtain ⟨X,U,rfl⟩ := h; exact ho X U) hp

end Bost.Criterion.Haar
