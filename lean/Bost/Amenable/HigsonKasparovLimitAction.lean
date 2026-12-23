module

public import Bost.Amenable.HigsonKasparovCompletion
public import Bost.Amenable.HigsonKasparovInductiveLimit
public import Bost.Analytic.CrossedInvolution
public import Bost.LocallyCompact.HaarConvolution
public import Bost.KK.External.PreHilbert

@[expose] public noncomputable section

open Set Topology Filter
open scoped CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

namespace IsometricLimit

variable {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {A : I → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)]
  (f : ∀ i j (_ : i ≤ j), A i →⋆ₙₐ[ℂ] A j)
  [DirectedSystem A (fun i j h => f i j h)]
  [Fact (∀ i j (h : i ≤ j) (a : A i), ‖f i j h a‖ = ‖a‖)]

abbrev CompleteCarrier := AlgebraCompletion.Carrier (Carrier f)

instance : NonUnitalCStarAlgebra (CompleteCarrier f) := AlgebraCompletion.completionCStar

def completeStageInclude (i : I) : A i →⋆ₙₐ[ℂ] CompleteCarrier f :=
  (AlgebraCompletion.coeHom (A:=Carrier f)).comp (stageInclude f i)

theorem completeStageInclude_map (i j : I) (h : i ≤ j) (a : A i) :
    completeStageInclude f j (f i j h a) = completeStageInclude f i a := by
  change ((⟦⟨j,f i j h a⟩⟧ : Carrier f) : CompleteCarrier f) = ((⟦⟨i,a⟩⟧ : Carrier f) : CompleteCarrier f)
  rw [DirectLimit.mk_apply]

theorem norm_completeStageInclude (i : I) (a : A i) :
    ‖completeStageInclude f i a‖ = ‖a‖ := by
  change ‖((stageInclude f i a : Carrier f) : CompleteCarrier f)‖ = ‖a‖
  rw [UniformSpace.Completion.norm_coe]
  exact (stageInclude_isometry f i).norm_map_of_map_zero (map_zero (stageInclude f i)) a

theorem dense_completeStageIncludes : Dense (⋃ i, range (completeStageInclude f i) : Set (CompleteCarrier f)) := by
  apply (AlgebraCompletion.coe_dense (A:=Carrier f)).mono
  rintro _ ⟨a,rfl⟩
  obtain ⟨i,b,rfl⟩ := DirectLimit.exists_eq_mk f a
  exact mem_iUnion.mpr ⟨i,b,rfl⟩

variable {B : Type*} [NonUnitalCStarAlgebra B]

def completeStageLift (L : ∀ i, A i →⋆ₙₐ[ℂ] B) (hL : ∀ i j h a, L j (f i j h a) = L i a) :
    CompleteCarrier f →⋆ₙₐ[ℂ] B :=
  AlgebraCompletion.extendHom (liftStageHom f L hL)
    (AlgebraCompletion.continuous_of_contracting _ (norm_liftStageHom_le f L hL))

theorem completeStageLift_include (L : ∀ i, A i →⋆ₙₐ[ℂ] B)
    (hL : ∀ i j h a, L j (f i j h a) = L i a) (i : I) (a : A i) :
    completeStageLift f L hL (completeStageInclude f i a) = L i a := by
  rw [completeStageLift]
  exact (AlgebraCompletion.extendHom_coe _ _ (⟦⟨i,a⟩⟧ : Carrier f)).trans
    (liftStageHom_mk f L hL i a)

theorem completeStageHom_ext {S T : CompleteCarrier f →⋆ₙₐ[ℂ] B}
    (h : ∀ i (a : A i), S (completeStageInclude f i a) = T (completeStageInclude f i a)) : S = T := by
  apply NonUnitalStarAlgHom.ext
  intro x
  have hE : (fun a => S a) = fun a => T a :=
    Continuous.ext_on (dense_completeStageIncludes f) (map_continuous S) (map_continuous T) <| by
      intro y hy
      obtain ⟨i,⟨a,rfl⟩⟩ := mem_iUnion.mp hy
      exact h i a
  exact congrFun hE x

variable {G : Type*} [Group G] [MulAction G I]

variable (move : ∀ g i, A i ≃⋆ₐ[ℂ] A (g • i))
  (hmono : ∀ g : G, Monotone ((g • ·) : I → I))
  (hmap : ∀ g i j (h : i ≤ j) a, move g j (f i j h a) =
    f (g • i) (g • j) (hmono g h) (move g i a))

def limitMove (g : G) : CompleteCarrier f →⋆ₙₐ[ℂ] CompleteCarrier f :=
  completeStageLift f (fun i => (completeStageInclude f (g • i)).comp (move g i).toNonUnitalStarAlgHom)
    (fun i j h a => by
      change completeStageInclude f (g • j) (move g j (f i j h a)) =
        completeStageInclude f (g • i) (move g i a)
      rw [hmap,completeStageInclude_map])

theorem limitMove_include (g : G) (i : I) (a : A i) :
    limitMove f move hmono hmap g (completeStageInclude f i a) =
      completeStageInclude f (g • i) (move g i a) :=
  completeStageLift_include f _ _ i a

variable
  (hone : ∀ i (a : A i), (one_smul G i) ▸ move (1 : G) i a = a)
  (hmul : ∀ (g h : G) i (a : A i), (mul_smul g h i) ▸ move (g*h) i a = move g (h • i) (move h i a))

theorem completeStageInclude_congr {i j : I} (e : i = j) (a : A i) :
    completeStageInclude f i a = completeStageInclude f j (e ▸ a) := by
  subst j
  rfl

include hone in
theorem limitMove_one :
    limitMove f move hmono hmap (1 : G) = NonUnitalStarAlgHom.id ℂ _ := by
  apply completeStageHom_ext
  intro i a
  change limitMove f move hmono hmap 1 (completeStageInclude f i a) = completeStageInclude f i a
  rw [limitMove_include,completeStageInclude_congr f (one_smul G i),hone]

include hmul in
theorem limitMove_mul (g h : G) :
    limitMove f move hmono hmap (g*h) =
      (limitMove f move hmono hmap g).comp (limitMove f move hmono hmap h) := by
  apply completeStageHom_ext
  intro i a
  change limitMove f move hmono hmap (g*h) (completeStageInclude f i a) =
    limitMove f move hmono hmap g (limitMove f move hmono hmap h (completeStageInclude f i a))
  rw [limitMove_include,limitMove_include,limitMove_include,
    completeStageInclude_congr f (mul_smul g h i),hmul]

def limitMoveEquiv (g : G) : CompleteCarrier f ≃⋆ₐ[ℂ] CompleteCarrier f :=
  StarAlgEquiv.ofNonUnitalStarAlgHom
    (limitMove f move hmono hmap g) (limitMove f move hmono hmap g⁻¹)
    (by rw [← limitMove_mul f move hmono hmap hmul,inv_mul_cancel,limitMove_one f move hmono hmap hone])
    (by rw [← limitMove_mul f move hmono hmap hmul,mul_inv_cancel,limitMove_one f move hmono hmap hone])

theorem limitMoveEquiv_apply (g : G) (x : CompleteCarrier f) :
    limitMoveEquiv f move hmono hmap hone hmul g x = limitMove f move hmono hmap g x := rfl

def limitAction : Bost.IsometricAction ℂ G (CompleteCarrier f) where
  toMonoidHom :=
    { toFun := fun g => (limitMoveEquiv f move hmono hmap hone hmul g).toRingEquiv
      map_one' := by
        apply RingEquiv.ext
        intro x
        change limitMove f move hmono hmap 1 x = x
        rw [limitMove_one f move hmono hmap hone]
        rfl
      map_mul' g h := by
        apply RingEquiv.ext
        intro x
        change limitMove f move hmono hmap (g*h) x =
          limitMove f move hmono hmap g (limitMove f move hmono hmap h x)
        rw [limitMove_mul f move hmono hmap hmul]
        rfl }
  norm_toMonoidHom g x :=
    StarAlgEquiv.norm_map (A:=CompleteCarrier f) (B:=CompleteCarrier f)
      (limitMoveEquiv f move hmono hmap hone hmul g) x
  smul_toMonoidHom g c x := map_smul (limitMove f move hmono hmap g) c x

instance : (limitAction f move hmono hmap hone hmul).PreservesStar where
  map_star g x := map_star (limitMove f move hmono hmap g) x

theorem stronglyContinuous_limitAction [TopologicalSpace G]
    (horbit : ∀ i (a : A i), Continuous fun g : G => completeStageInclude f (g • i) (move g i a)) :
    (limitAction f move hmono hmap hone hmul).StronglyContinuous where
  continuous_orbit x := by
    let α := limitAction f move hmono hmap hone hmul
    apply Bost.KK.External.continuous_of_dense_isometric (fun g x => α g x) α.isometry
      (dense_completeStageIncludes f) _ x
    intro y hy
    obtain ⟨i,⟨a,rfl⟩⟩ := mem_iUnion.mp hy
    change Continuous fun g : G => limitMove f move hmono hmap g (completeStageInclude f i a)
    simpa only [limitMove_include] using horbit i a

end IsometricLimit

end Bost.Amenable.HigsonKasparov
