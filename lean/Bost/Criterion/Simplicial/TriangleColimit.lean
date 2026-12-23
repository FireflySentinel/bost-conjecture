module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.FiveLemma
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

@[expose] public noncomputable section

open CategoryTheory Limits Pretriangulated
open scoped Classical

namespace Bost.Simplicial

universe w v u

variable {ι : Type w} [Preorder ι]

theorem directLimit_exact [IsDirectedOrder ι] [Nonempty ι]
    {A B E : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (E i)]
    (a : ∀ i j, i ≤ j → A i →+ A j) (b : ∀ i j, i ≤ j → B i →+ B j)
    (e : ∀ i j, i ≤ j → E i →+ E j)
    [DirectedSystem B fun i j h => b i j h] [DirectedSystem E fun i j h => e i j h]
    (φ : ∀ i, A i →+ B i) (ψ : ∀ i, B i →+ E i)
    (hφ : ∀ i j h, (φ j).comp (a i j h) = (b i j h).comp (φ i))
    (hψ : ∀ i j h, (ψ j).comp (b i j h) = (e i j h).comp (ψ i))
    (hx : ∀ i, Function.Exact (φ i) (ψ i)) :
    Function.Exact (AddCommGroup.DirectLimit.map φ hφ) (AddCommGroup.DirectLimit.map ψ hψ) := by
  intro y
  constructor
  · induction y using AddCommGroup.DirectLimit.induction_on with
    | ih i y =>
      intro hy
      rw [AddCommGroup.DirectLimit.map_apply_of] at hy
      obtain ⟨j,hij,hz⟩ := AddCommGroup.DirectLimit.of.zero_exact i (ψ i y) hy
      have k : ψ j (b i j hij y) = 0 :=
        (DFunLike.congr_fun (hψ i j hij) y).trans hz
      obtain ⟨x,hxx⟩ := (hx j _).mp k
      refine ⟨AddCommGroup.DirectLimit.of A a j x,?_⟩
      rw [AddCommGroup.DirectLimit.map_apply_of,hxx,AddCommGroup.DirectLimit.of_f]
  · rintro ⟨x,rfl⟩
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      rw [AddCommGroup.DirectLimit.map_apply_of,AddCommGroup.DirectLimit.map_apply_of,
        (hx i).apply_apply_eq_zero,map_zero]

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable (ι C) in
structure InverseSystem where
  obj : ι → C
  map : ∀ i j, i ≤ j → (obj j ⟶ obj i)
  map_self : ∀ i, map i i le_rfl = 𝟙 _
  map_comp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), map j k hjk ≫ map i j hij = map i k (hij.trans hjk)

namespace InverseSystem

variable (F H : InverseSystem ι C)

def precompose (M : C) (i j : ι) (h : i ≤ j) : (F.obj i ⟶ M) →+ (F.obj j ⟶ M) :=
  AddMonoidHom.mk' (fun x => F.map i j h ≫ x) fun _ _ => Preadditive.comp_add _ _ _ _ _ _

abbrev Colim (M : C) := AddCommGroup.DirectLimit (fun i => F.obj i ⟶ M) (F.precompose M)

instance directed (M : C) :
    DirectedSystem (fun i => F.obj i ⟶ M) fun i j h => F.precompose M i j h where
  map_self i x := by
    change F.map i i le_rfl ≫ x = x
    rw [F.map_self,Category.id_comp]
  map_map k j i hij hjk x := by
    change F.map _ _ _ ≫ F.map _ _ _ ≫ x = F.map _ _ _ ≫ x
    rw [← Category.assoc,F.map_comp]

structure Hom where
  app : ∀ i, F.obj i ⟶ H.obj i
  naturality : ∀ i j (h : i ≤ j), F.map i j h ≫ app i = app j ≫ H.map i j h

variable {F H}

def Hom.level (a : Hom F H) (M : C) (i : ι) : (H.obj i ⟶ M) →+ (F.obj i ⟶ M) :=
  AddMonoidHom.mk' (fun x => a.app i ≫ x) fun _ _ => Preadditive.comp_add _ _ _ _ _ _

theorem Hom.level_comm (a : Hom F H) (M : C) (i j : ι) (h : i ≤ j) :
    (a.level M j).comp (H.precompose M i j h) = (F.precompose M i j h).comp (a.level M i) := by
  refine AddMonoidHom.ext fun x => ?_
  change a.app j ≫ H.map i j h ≫ x = F.map i j h ≫ a.app i ≫ x
  rw [← Category.assoc,← Category.assoc,a.naturality]

def Hom.colim (a : Hom F H) (M : C) : H.Colim M →+ F.Colim M :=
  AddCommGroup.DirectLimit.map (a.level M) (a.level_comm M)

theorem Hom.colim_of (a : Hom F H) (M : C) (i : ι) (x : H.obj i ⟶ M) :
    a.colim M (AddCommGroup.DirectLimit.of (fun k => H.obj k ⟶ M) (H.precompose M) i x) =
      AddCommGroup.DirectLimit.of (fun k => F.obj k ⟶ M) (F.precompose M) i (a.app i ≫ x) :=
  AddCommGroup.DirectLimit.map_apply_of _ _ _

variable (F)

def post {M M' : C} (f : M ⟶ M') : F.Colim M →+ F.Colim M' :=
  AddCommGroup.DirectLimit.map
    (fun i => AddMonoidHom.mk' (fun x : F.obj i ⟶ M => x ≫ f) fun _ _ =>
      Preadditive.add_comp _ _ _ _ _ _)
    (fun i j h => AddMonoidHom.ext fun x => Category.assoc (F.map i j h) x f)

theorem post_of {M M' : C} (f : M ⟶ M') (i : ι) (x : F.obj i ⟶ M) :
    F.post f (AddCommGroup.DirectLimit.of (fun k => F.obj k ⟶ M) (F.precompose M) i x) =
      AddCommGroup.DirectLimit.of (fun k => F.obj k ⟶ M') (F.precompose M') i (x ≫ f) :=
  AddCommGroup.DirectLimit.map_apply_of _ _ _

variable [IsDirectedOrder ι] [Nonempty ι]

theorem post_post {M M' M'' : C} (f : M ⟶ M') (g : M' ⟶ M'') (x : F.Colim M) :
    F.post g (F.post f x) = F.post (f ≫ g) x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih i x => rw [post_of,post_of,post_of,Category.assoc]

theorem post_id {M : C} (x : F.Colim M) : F.post (𝟙 M) x = x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih i x => rw [post_of,Category.comp_id]

def postIso {M M' : C} (e : M ≅ M') : F.Colim M ≃+ F.Colim M' where
  toFun := F.post e.hom
  invFun := F.post e.inv
  left_inv x := by rw [post_post,e.hom_inv_id,post_id]
  right_inv x := by rw [post_post,e.inv_hom_id,post_id]
  map_add' := map_add _

end InverseSystem

section Triangles

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

structure TriangleSystem (J A Q : InverseSystem ι C) where
  first : InverseSystem.Hom J A
  second : InverseSystem.Hom A Q
  third : ∀ i, Q.obj i ⟶ (J.obj i)⟦(1 : ℤ)⟧
  naturality : ∀ i j (h : i ≤ j),
    Q.map i j h ≫ third i = third j ≫ (J.map i j h)⟦(1 : ℤ)⟧'
  distinguished : ∀ i,
    Triangle.mk (first.app i) (second.app i) (third i) ∈ distinguishedTriangles

namespace TriangleSystem

variable {J A Q : InverseSystem ι C} (T : TriangleSystem J A Q)

def boundaryLevel (M : C) (i : ι) : (J.obj i ⟶ M) →+ (Q.obj i ⟶ M⟦(1 : ℤ)⟧) :=
  AddMonoidHom.mk' (fun x => T.third i ≫ x⟦(1 : ℤ)⟧') fun x y => by
    rw [Functor.map_add,Preadditive.comp_add]

theorem boundaryLevel_comm (M : C) (i j : ι) (h : i ≤ j) :
    (T.boundaryLevel M j).comp (J.precompose M i j h) =
      (Q.precompose (M⟦(1 : ℤ)⟧) i j h).comp (T.boundaryLevel M i) := by
  refine AddMonoidHom.ext fun x => ?_
  change T.third j ≫ (J.map i j h ≫ x)⟦(1 : ℤ)⟧' = Q.map i j h ≫ T.third i ≫ x⟦(1 : ℤ)⟧'
  rw [Functor.map_comp,← Category.assoc,← Category.assoc,T.naturality]

def boundary (M : C) : J.Colim M →+ Q.Colim (M⟦(1 : ℤ)⟧) :=
  AddCommGroup.DirectLimit.map (T.boundaryLevel M) (T.boundaryLevel_comm M)

theorem level_exact_second_first (M : C) (i : ι) :
    Function.Exact (T.second.level M i) (T.first.level M i) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := Triangle.yoneda_exact₂ _ (T.distinguished i) x hx
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    change T.first.app i ≫ T.second.app i ≫ y = 0
    have h : T.first.app i ≫ T.second.app i = 0 :=
      comp_distTriang_mor_zero₁₂ _ (T.distinguished i)
    rw [← Category.assoc,h,zero_comp]

theorem level_exact_first_boundary (M : C) (i : ι) :
    Function.Exact (T.first.level M i) (T.boundaryLevel M i) := by
  intro x
  constructor
  · intro hx
    obtain ⟨g,hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (T.distinguished i))
      ((shiftFunctor C (1 : ℤ)).map x) hx
    obtain ⟨k,hk⟩ : ∃ k : A.obj i ⟶ M, (shiftFunctor C (1 : ℤ)).map k = g :=
      (shiftFunctor C (1 : ℤ)).map_surjective g
    refine ⟨-k,(shiftFunctor C (1 : ℤ)).map_injective ?_⟩
    have h : (shiftFunctor C (1 : ℤ)).map x =
        (-((shiftFunctor C (1 : ℤ)).map (T.first.app i))) ≫ g := hg
    rw [h,← hk,Preadditive.neg_comp,← Functor.map_comp,← Functor.map_neg]
    exact congrArg (shiftFunctor C (1 : ℤ)).map (Preadditive.comp_neg _ _)
  · rintro ⟨y,rfl⟩
    change T.third i ≫ (T.first.app i ≫ y)⟦(1 : ℤ)⟧' = 0
    have h : T.third i ≫ (T.first.app i)⟦(1 : ℤ)⟧' = 0 :=
      comp_distTriang_mor_zero₃₁ _ (T.distinguished i)
    rw [Functor.map_comp,← Category.assoc,h,zero_comp]

theorem level_exact_boundary_second (M : C) (i : ι) :
    Function.Exact (T.boundaryLevel M i) (T.second.level (M⟦(1 : ℤ)⟧) i) := by
  intro x
  constructor
  · intro hx
    obtain ⟨g,hg⟩ := Triangle.yoneda_exact₃ _ (T.distinguished i) x hx
    obtain ⟨k,hk⟩ := (shiftFunctor C (1 : ℤ)).map_surjective g
    refine ⟨k,?_⟩
    change T.third i ≫ k⟦(1 : ℤ)⟧' = x
    rw [hk,hg]
    rfl
  · rintro ⟨y,rfl⟩
    change T.second.app i ≫ T.third i ≫ y⟦(1 : ℤ)⟧' = 0
    have h : T.second.app i ≫ T.third i = 0 :=
      comp_distTriang_mor_zero₂₃ _ (T.distinguished i)
    rw [← Category.assoc,h,zero_comp]

variable [IsDirectedOrder ι] [Nonempty ι]

theorem exact_second_first (M : C) :
    Function.Exact (T.second.colim M) (T.first.colim M) :=
  directLimit_exact _ _ _ _ _ _ _ (T.level_exact_second_first M)

theorem exact_first_boundary (M : C) :
    Function.Exact (T.first.colim M) (T.boundary M) :=
  directLimit_exact _ _ _ _ _ _ _ (T.level_exact_first_boundary M)

theorem exact_boundary_second (M : C) :
    Function.Exact (T.boundary M) (T.second.colim (M⟦(1 : ℤ)⟧)) :=
  directLimit_exact _ _ _ _ _ _ _ (T.level_exact_boundary_second M)

end TriangleSystem

end Triangles

end Bost.Simplicial
