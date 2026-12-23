module

public import Bost.Criterion.ExactCouple
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Algebra.Homology.ShortComplex.Ab

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Bost.Criterion

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Shifted

variable {X Y : C} (φ : X⟦(1 : ℤ)⟧ ⟶ X) (f : X ⟶ Y) (ψ : Y ⟶ X⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧)

private noncomputable def chiMap (p q : ℤ) (h : q + 1 = p) : X⟦p⟧ ⟶ X⟦q⟧ :=
  (shiftFunctorAdd' C (1 : ℤ) q p (by omega)).hom.app X ≫ φ⟦q⟧'

private noncomputable def deltaMap (p r : ℤ) (h : p + 2 = r) : Y⟦p⟧ ⟶ X⟦r⟧ :=
  ψ⟦p⟧' ≫ (shiftFunctorAdd' C (1 : ℤ) p (p + 1) (by omega)).inv.app (X⟦(1 : ℤ)⟧) ≫
    (shiftFunctorAdd' C (1 : ℤ) (p + 1) r (by omega)).inv.app X

omit [HasZeroObject C] [Pretriangulated C] in
private theorem chiMap_cube
    (hφ : (φ⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫ φ⟦(1 : ℤ)⟧' ≫ φ = 0)
    (o p q r : ℤ) (h₁ : p + 1 = o) (h₂ : q + 1 = p) (h₃ : r + 1 = q) :
    chiMap φ o p h₁ ≫ chiMap φ p q h₂ ≫ chiMap φ q r h₃ = 0 := by
  have e₁ : φ⟦p⟧' ≫ (shiftFunctorAdd' C (1 : ℤ) q p (by omega)).hom.app X =
      (shiftFunctorAdd' C (1 : ℤ) q p (by omega)).hom.app (X⟦(1 : ℤ)⟧) ≫
        (φ⟦(1 : ℤ)⟧')⟦q⟧' :=
    (shiftFunctorAdd' C (1 : ℤ) q p (by omega)).hom.naturality φ
  have e₂ : (φ⟦(1 : ℤ)⟧' ≫ φ)⟦q⟧' ≫ (shiftFunctorAdd' C (1 : ℤ) r q (by omega)).hom.app X =
      (shiftFunctorAdd' C (1 : ℤ) r q (by omega)).hom.app (X⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧) ≫
        ((φ⟦(1 : ℤ)⟧' ≫ φ)⟦(1 : ℤ)⟧')⟦r⟧' :=
    (shiftFunctorAdd' C (1 : ℤ) r q (by omega)).hom.naturality (φ⟦(1 : ℤ)⟧' ≫ φ)
  have h₀ : (φ⟦(1 : ℤ)⟧' ≫ φ)⟦(1 : ℤ)⟧' ≫ φ = 0 := by
    rw [Functor.map_comp, Category.assoc]
    exact hφ
  simp only [chiMap, Category.assoc]
  rw [reassoc_of% e₁, ← Functor.map_comp_assoc, reassoc_of% e₂, ← Functor.map_comp, h₀,
    Functor.map_zero, comp_zero, comp_zero, comp_zero]

variable (H : C ⥤ AddCommGrpCat.{w}) [H.IsHomological]
  (hT : Triangle.mk φ f ψ ∈ distTriang C)

include hT in
private theorem exact_chi_c (p q : ℤ) (h : q + 1 = p) :
    Function.Exact (H.map (chiMap φ p q h)) (H.map (f⟦q⟧')) := by
  let := Functor.ShiftSequence.tautological H ℤ
  have he : Function.Exact (H.map (φ⟦q⟧')) (H.map (f⟦q⟧')) :=
    (ShortComplex.ab_exact_iff_function_exact _).1 (H.homologySequence_exact₂ _ hT q)
  let e : H.obj (X⟦p⟧) ≅ H.obj (X⟦(1 : ℤ)⟧⟦q⟧) :=
    H.mapIso ((shiftFunctorAdd' C (1 : ℤ) q p (by omega)).app X)
  have hc : H.map (chiMap φ p q h) = e.hom ≫ H.map (φ⟦q⟧') := by
    rw [chiMap, Functor.map_comp]
    rfl
  intro y
  rw [he y, hc]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e.inv z, by rw [ConcreteCategory.comp_apply, e.inv_hom_id_apply]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨e.hom z, (ConcreteCategory.comp_apply _ _ _).symm⟩

include hT in
private theorem exact_c_delta (p r : ℤ) (h : p + 2 = r) :
    Function.Exact (H.map (f⟦p⟧')) (H.map (deltaMap ψ p r h)) := by
  let := Functor.ShiftSequence.tautological H ℤ
  let δ : H.obj (Y⟦p⟧) ⟶ H.obj (X⟦(1 : ℤ)⟧⟦p + 1⟧) :=
    H.homologySequenceδ (Triangle.mk φ f ψ) p (p + 1) rfl
  have he : Function.Exact (H.map (f⟦p⟧')) δ :=
    (ShortComplex.ab_exact_iff_function_exact _).1
      (H.homologySequence_exact₃ _ hT p (p + 1) rfl)
  have hδ : δ = H.map (ψ⟦p⟧') ≫
      H.map ((shiftFunctorAdd' C (1 : ℤ) p (p + 1) (by omega)).inv.app (X⟦(1 : ℤ)⟧)) := rfl
  let e : H.obj (X⟦r⟧) ≅ H.obj (X⟦(1 : ℤ)⟧⟦p + 1⟧) :=
    H.mapIso ((shiftFunctorAdd' C (1 : ℤ) (p + 1) r (by omega)).app X)
  have hd : H.map (deltaMap ψ p r h) = δ ≫ e.inv := by
    rw [hδ, deltaMap, Functor.map_comp, Functor.map_comp, Category.assoc]
    rfl
  have hi : Function.Injective e.inv := (ConcreteCategory.bijective_of_isIso e.inv).1
  intro y
  rw [← he y, hd, ConcreteCategory.comp_apply]
  constructor
  · intro hy
    exact hi (hy.trans (map_zero e.inv.hom).symm)
  · intro hy
    rw [hy]
    exact map_zero e.inv.hom

include hT in
private theorem exact_delta_chi (p q r : ℤ) (h₁ : p + 1 = q) (h₂ : q + 1 = r) :
    Function.Exact (H.map (deltaMap ψ p r (by omega))) (H.map (chiMap φ r q h₂)) := by
  subst h₁
  let := Functor.ShiftSequence.tautological H ℤ
  let δ : H.obj (Y⟦p⟧) ⟶ H.obj (X⟦(1 : ℤ)⟧⟦p + 1⟧) :=
    H.homologySequenceδ (Triangle.mk φ f ψ) p (p + 1) rfl
  have he : Function.Exact δ (H.map (φ⟦p + 1⟧')) :=
    (ShortComplex.ab_exact_iff_function_exact _).1
      (H.homologySequence_exact₁ _ hT p (p + 1) rfl)
  have hδ : δ = H.map (ψ⟦p⟧') ≫
      H.map ((shiftFunctorAdd' C (1 : ℤ) p (p + 1) (by omega)).inv.app (X⟦(1 : ℤ)⟧)) := rfl
  let e : H.obj (X⟦r⟧) ≅ H.obj (X⟦(1 : ℤ)⟧⟦p + 1⟧) :=
    H.mapIso ((shiftFunctorAdd' C (1 : ℤ) (p + 1) r (by omega)).app X)
  have hc : H.map (chiMap φ r (p + 1) h₂) = e.hom ≫ H.map (φ⟦p + 1⟧') := by
    rw [chiMap, Functor.map_comp]
    rfl
  have hd : H.map (deltaMap ψ p r (by omega)) = δ ≫ e.inv := by
    rw [hδ, deltaMap, Functor.map_comp, Functor.map_comp, Category.assoc]
    rfl
  intro y
  rw [hc, hd, ConcreteCategory.comp_apply, he (e.hom y)]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [ConcreteCategory.comp_apply, hz, e.hom_inv_id_apply]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [ConcreteCategory.comp_apply, e.inv_hom_id_apply]⟩

end Shifted

theorem bijective_of_nilpotent_triangle (H F : C ⥤ AddCommGrpCat.{w}) [H.IsHomological]
    [F.IsHomological] (η : H ⟶ F) {X Y : C} (φ : X⟦(1 : ℤ)⟧ ⟶ X) (f : X ⟶ Y)
    (ψ : Y ⟶ X⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧) (hT : Triangle.mk φ f ψ ∈ distTriang C)
    (hφ : (φ⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫ φ⟦(1 : ℤ)⟧' ≫ φ = 0)
    (hY : ∀ n : ℤ, Function.Bijective (η.app (Y⟦n⟧))) : Function.Bijective (η.app X) := by
  have hη {A B : C} (g : A ⟶ B) (z : H.obj A) : η.app B (H.map g z) = F.map g (η.app A z) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (η.naturality g)) z
  let χ (K : C ⥤ AddCommGrpCat.{w}) [K.Additive] :
      (∀ n : ℤ, K.obj (X⟦n⟧)) →+ (∀ n : ℤ, K.obj (X⟦n⟧)) :=
    AddMonoidHom.mk' (fun a n => K.map (chiMap φ (n + 1) n rfl) (a (n + 1)))
      fun a b => funext fun n => map_add (K.map (chiMap φ (n + 1) n rfl)).hom _ _
  let c (K : C ⥤ AddCommGrpCat.{w}) [K.Additive] :
      (∀ n : ℤ, K.obj (X⟦n⟧)) →+ (∀ n : ℤ, K.obj (Y⟦n⟧)) :=
    AddMonoidHom.mk' (fun a n => K.map (f⟦n⟧') (a n))
      fun a b => funext fun n => map_add (K.map (f⟦n⟧')).hom _ _
  let d (K : C ⥤ AddCommGrpCat.{w}) [K.Additive] :
      (∀ n : ℤ, K.obj (Y⟦n⟧)) →+ (∀ n : ℤ, K.obj (X⟦n⟧)) :=
    AddMonoidHom.mk' (fun b n => K.map (deltaMap ψ (n - 2) n (by omega)) (b (n - 2)))
      fun a b => funext fun n => map_add (K.map (deltaMap ψ (n - 2) n (by omega))).hom _ _
  have hχ (K : C ⥤ AddCommGrpCat.{w}) [K.Additive] (a : ∀ n : ℤ, K.obj (X⟦n⟧)) (p q : ℤ)
      (h : q + 1 = p) : χ K a q = K.map (chiMap φ p q h) (a p) := by
    subst h
    rfl
  have hd (K : C ⥤ AddCommGrpCat.{w}) [K.Additive] (b : ∀ n : ℤ, K.obj (Y⟦n⟧)) (p r : ℤ)
      (h : p + 2 = r) : d K b r = K.map (deltaMap ψ p r h) (b p) := by
    obtain rfl : p = r - 2 := by omega
    rfl
  have h₁ (K : C ⥤ AddCommGrpCat.{w}) [K.IsHomological] [K.Additive] :
      Function.Exact (χ K) (c K) := by
    intro a
    constructor
    · intro ha
      have h (n : ℤ) := (exact_chi_c φ f ψ K hT (n + 1) n rfl (a n)).1 (congrFun ha n)
      choose y hy using h
      let a' := Equiv.piCongrLeft (fun n : ℤ => K.obj (X⟦n⟧)) (Equiv.addRight (1 : ℤ)) y
      refine ⟨a', funext fun n => ?_⟩
      have ha' : a' (n + 1) = y n :=
        Equiv.piCongrLeft_apply_apply (fun n : ℤ => K.obj (X⟦n⟧)) (Equiv.addRight (1 : ℤ)) y n
      rw [hχ K a' (n + 1) n rfl, ha']
      exact hy n
    · rintro ⟨a', rfl⟩
      funext n
      exact (exact_chi_c φ f ψ K hT (n + 1) n rfl _).2 ⟨a' (n + 1), rfl⟩
  have h₂ (K : C ⥤ AddCommGrpCat.{w}) [K.IsHomological] [K.Additive] :
      Function.Exact (c K) (d K) := by
    intro b
    constructor
    · intro hb
      have h (n : ℤ) : ∃ y, K.map (f⟦n⟧') y = b n := by
        refine (exact_c_delta φ f ψ K hT n (n + 2) rfl (b n)).1 ?_
        rw [← hd K b n (n + 2) rfl]
        exact congrFun hb (n + 2)
      choose a ha using h
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      funext n
      exact (exact_c_delta φ f ψ K hT (n - 2) n (by omega) _).2 ⟨a (n - 2), rfl⟩
  have h₃ (K : C ⥤ AddCommGrpCat.{w}) [K.IsHomological] [K.Additive] :
      Function.Exact (d K) (χ K) := by
    intro a
    constructor
    · intro ha
      have h (n : ℤ) : ∃ y, K.map (deltaMap ψ (n - 2) n (by omega)) y = a n := by
        refine (exact_delta_chi φ f ψ K hT (n - 2) (n - 1) n (by omega) (by omega) (a n)).1 ?_
        rw [← hχ K a n (n - 1) (by omega)]
        exact congrFun ha (n - 1)
      choose y hy using h
      let b := Equiv.piCongrLeft (fun n : ℤ => K.obj (Y⟦n⟧)) (Equiv.subRight (2 : ℤ)) y
      refine ⟨b, funext fun n => ?_⟩
      have hb : b (n - 2) = y n :=
        Equiv.piCongrLeft_apply_apply (fun n : ℤ => K.obj (Y⟦n⟧)) (Equiv.subRight (2 : ℤ)) y n
      rw [hd K b (n - 2) n (by omega), hb]
      exact hy n
    · rintro ⟨b, rfl⟩
      funext n
      rw [hχ K (d K b) (n + 1) n rfl, hd K b (n - 1) (n + 1) (by omega)]
      exact (exact_delta_chi φ f ψ K hT (n - 1) n (n + 1) (by omega) rfl _).2 ⟨b (n - 1), rfl⟩
  have hn (K : C ⥤ AddCommGrpCat.{w}) [K.Additive] (a : ∀ n : ℤ, K.obj (X⟦n⟧)) :
      (χ K)^[3] a = 0 := by
    funext n
    change χ K (χ K (χ K a)) n = 0
    rw [hχ K _ (n + 1) n rfl, hχ K _ (n + 1 + 1) (n + 1) rfl,
      hχ K a (n + 1 + 1 + 1) (n + 1 + 1) rfl, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← K.map_comp, ← K.map_comp,
      chiMap_cube φ hφ, K.map_zero]
    rfl
  let μA : (∀ n : ℤ, H.obj (X⟦n⟧)) →+ (∀ n : ℤ, F.obj (X⟦n⟧)) :=
    AddMonoidHom.mk' (fun a n => η.app (X⟦n⟧) (a n))
      fun a b => funext fun n => map_add (η.app (X⟦n⟧)).hom _ _
  let μB : (∀ n : ℤ, H.obj (Y⟦n⟧)) →+ (∀ n : ℤ, F.obj (Y⟦n⟧)) :=
    AddMonoidHom.mk' (fun b n => η.app (Y⟦n⟧) (b n))
      fun a b => funext fun n => map_add (η.app (Y⟦n⟧)).hom _ _
  have hB : Function.Bijective μB := by
    constructor
    · intro a b h
      exact funext fun n => (hY n).1 (congrFun h n)
    · intro u
      choose b hb using fun n => (hY n).2 (u n)
      exact ⟨b, funext hb⟩
  have hA : Function.Bijective μA :=
    bijective_of_exactCouple 3 (χ H) (c H) (d H) (χ F) (c F) (d F) (h₁ H) (h₂ H) (h₃ H)
      (h₁ F) (h₂ F) (h₃ F) (hn H) (hn F) μA μB
      (fun a => funext fun n => hη _ _) (fun a => funext fun n => hη _ _)
      (fun b => funext fun n => hη _ _) hB
  have h₀ : Function.Bijective (η.app (X⟦(0 : ℤ)⟧)) := by
    constructor
    · intro z z' h
      have he : μA (Pi.single (0 : ℤ) z) = μA (Pi.single (0 : ℤ) z') := by
        funext n
        by_cases hn0 : n = 0
        · subst hn0
          change η.app _ (Pi.single (M := fun n : ℤ => H.obj (X⟦n⟧)) (0 : ℤ) z 0) =
            η.app _ (Pi.single (M := fun n : ℤ => H.obj (X⟦n⟧)) (0 : ℤ) z' 0)
          rwa [Pi.single_eq_same, Pi.single_eq_same]
        · change η.app _ (Pi.single (M := fun n : ℤ => H.obj (X⟦n⟧)) (0 : ℤ) z n) =
            η.app _ (Pi.single (M := fun n : ℤ => H.obj (X⟦n⟧)) (0 : ℤ) z' n)
          rw [Pi.single_eq_of_ne hn0, Pi.single_eq_of_ne hn0]
      simpa only [Pi.single_eq_same] using congrFun (hA.1 he) 0
    · intro u
      obtain ⟨a, ha⟩ := hA.2 (Pi.single (0 : ℤ) u)
      refine ⟨a 0, ?_⟩
      have := congrFun ha 0
      rwa [Pi.single_eq_same] at this
  let e : X⟦(0 : ℤ)⟧ ≅ X := (shiftFunctorZero C ℤ).app X
  constructor
  · intro a b h
    have h' : η.app (X⟦(0 : ℤ)⟧) (H.map e.inv a) = η.app (X⟦(0 : ℤ)⟧) (H.map e.inv b) := by
      rw [hη, hη, h]
    exact (ConcreteCategory.bijective_of_isIso (H.map e.inv)).1 (h₀.1 h')
  · intro u
    obtain ⟨z, hz⟩ := h₀.2 (F.map e.inv u)
    refine ⟨H.map e.hom z, ?_⟩
    rw [hη, hz, ← ConcreteCategory.comp_apply, ← F.map_comp, e.inv_hom_id, F.map_id]
    rfl

end Bost.Criterion
