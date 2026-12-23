module

public import Bost.Analytic.LinearSplitNonUnitalK

@[expose] public section

noncomputable section
open Topology

namespace Bost.Analytic

private theorem bijective_prod_of_split {M N P : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (F : M →+ N) (R : P →+ N) (p : N →+ M) (q : N →+ P)
    (hPF : p.comp F = AddMonoidHom.id M) (hQR : q.comp R = AddMonoidHom.id P)
    (hPR : p.comp R = 0) (hQF : q.comp F = 0)
    (hEx : ∀ x, q x = 0 → ∃ y, F y = x) :
    Function.Bijective (p.prod q) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hp₀ : p x = 0 := congrArg Prod.fst hx
    have hq₀ : q x = 0 := congrArg Prod.snd hx
    obtain ⟨y, hy⟩ := hEx x hq₀
    have h₀ : y = 0 := calc
      y = p (F y) := (DFunLike.congr_fun hPF y).symm
      _ = p x := congrArg p hy
      _ = 0 := hp₀
    exact hy.symm.trans ((congrArg F h₀).trans (map_zero F))
  · intro x
    refine ⟨F x.1 + R x.2, Prod.ext ?_ ?_⟩
    · change p (F x.1 + R x.2) = x.1
      rw [map_add, show p (F x.1) = x.1 from DFunLike.congr_fun hPF x.1,
        show p (R x.2) = 0 from DFunLike.congr_fun hPR x.2, add_zero]
    · change q (F x.1 + R x.2) = x.2
      rw [map_add, show q (F x.1) = 0 from DFunLike.congr_fun hQF x.1,
        show q (R x.2) = x.2 from DFunLike.congr_fun hQR x.2, zero_add]

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {A B : Type*} [NonUnitalNormedRing A] [NonUnitalNormedRing B]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

def includeLeft : A →ₙₐ[𝕜] A × B where
  toFun a := (a, 0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_mul' _ _ := Prod.ext rfl (zero_mul _).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm

def includeRight : B →ₙₐ[𝕜] A × B where
  toFun b := (0, b)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (zero_add _).symm rfl
  map_mul' _ _ := Prod.ext (zero_mul _).symm rfl
  map_smul' _ _ := Prod.ext (smul_zero _).symm rfl

def nonUnitalProdSnd : A × B →ₙₐ[𝕜] B where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

def nonUnitalProdFst : A × B →ₙₐ[𝕜] A where
  toFun := Prod.fst
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
private theorem isEmbedding_includeLeft :
    IsEmbedding (includeLeft (𝕜 := 𝕜) (A := A) (B := B)) :=
  isEmbedding_prodMkLeft (0 : B)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
private theorem continuous_includeRight :
    Continuous (includeRight (𝕜 := 𝕜) (A := A) (B := B)) :=
  continuous_const.prodMk continuous_id

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem continuous_nonUnitalProdFst :
    Continuous (nonUnitalProdFst (𝕜 := 𝕜) (A := A) (B := B)) :=
  continuous_fst

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem continuous_nonUnitalProdSnd :
    Continuous (nonUnitalProdSnd (𝕜 := 𝕜) (A := A) (B := B)) :=
  continuous_snd

set_option backward.isDefEq.respectTransparency false in
private def includeLeftK (j : ℤ) :=
  nonUnitalKComparisonMap (𝕜 := 𝕜) (E := A) (R := A × B)
    (includeLeft (𝕜 := 𝕜) (A := A) (B := B))
    (isEmbedding_includeLeft (𝕜 := 𝕜) (A := A) (B := B)).continuous j

set_option backward.isDefEq.respectTransparency false in
private def includeRightK (j : ℤ) :=
  nonUnitalKComparisonMap (𝕜 := 𝕜) (E := B) (R := A × B)
    (includeRight (𝕜 := 𝕜) (A := A) (B := B))
    (continuous_includeRight (𝕜 := 𝕜) (A := A) (B := B)) j

set_option backward.isDefEq.respectTransparency false in
def prodFstK (j : ℤ) :=
  nonUnitalKComparisonMap (𝕜 := 𝕜) (E := A × B) (R := A)
    (nonUnitalProdFst (𝕜 := 𝕜) (A := A) (B := B))
    (continuous_nonUnitalProdFst (𝕜 := 𝕜) (A := A) (B := B)) j

set_option backward.isDefEq.respectTransparency false in
def prodSndK (j : ℤ) :=
  nonUnitalKComparisonMap (𝕜 := 𝕜) (E := A × B) (R := B)
    (nonUnitalProdSnd (𝕜 := 𝕜) (A := A) (B := B))
    (continuous_nonUnitalProdSnd (𝕜 := 𝕜) (A := A) (B := B)) j

def nonUnitalKProdCoordinates (j : ℤ) :
    NonUnitalK 𝕜 (I := A × B) j →+ (NonUnitalK 𝕜 (I := A) j × NonUnitalK 𝕜 (I := B) j) :=
  (prodFstK j).prod (prodSndK j)

omit [NeZero (BottData.c 𝕜)] in
theorem nonUnitalKProdCoordinates_fst (j : ℤ) (x : NonUnitalK 𝕜 (I := A × B) j) :
    (nonUnitalKProdCoordinates (𝕜 := 𝕜) (A := A) (B := B) j x).1 =
      nonUnitalKComparisonMap (E := A × B) (R := A) (nonUnitalProdFst (𝕜 := 𝕜) (A := A) (B := B))
        (continuous_fst : Continuous (Prod.fst : A × B → A)) j x := rfl

omit [NeZero (BottData.c 𝕜)] in
theorem nonUnitalKProdCoordinates_snd (j : ℤ) (x : NonUnitalK 𝕜 (I := A × B) j) :
    (nonUnitalKProdCoordinates (𝕜 := 𝕜) (A := A) (B := B) j x).2 =
      nonUnitalKComparisonMap (E := A × B) (R := B) (nonUnitalProdSnd (𝕜 := 𝕜) (A := A) (B := B))
        (continuous_snd : Continuous (Prod.snd : A × B → B)) j x := rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (BottData.c 𝕜)] in
private theorem nonUnitalKProd_exact [CompleteSpace A] [CompleteSpace B] (j : ℤ)
    (x : NonUnitalK 𝕜 (I := A × B) j) (hx : prodSndK j x = 0) :
    ∃ y : NonUnitalK 𝕜 (I := A) j, includeLeftK (B := B) j y = x := by
  let f : A →ₙₐ[𝕜] A × B := includeLeft
  let q : A × B →ₙₐ[𝕜] B := nonUnitalProdSnd
  let g : B →ₙₐ[𝕜] A × B := includeRight
  have hzero (a : A) : q (f a) = 0 := rfl
  have hlift (z : A × B) (hz : q z = 0) : ∃ a, f a = z :=
    ⟨z.1, Prod.ext rfl hz.symm⟩
  have hg0 : g 0 = 0 := rfl
  have hqg (b : B) : q (g b) = b := rfl
  have hf : IsEmbedding f := isEmbedding_includeLeft (𝕜 := 𝕜) (A := A) (B := B)
  have hq : Continuous q := continuous_nonUnitalProdSnd (𝕜 := 𝕜) (A := A) (B := B)
  have hg : Continuous g := continuous_includeRight (𝕜 := 𝕜) (A := A) (B := B)
  unfold prodSndK at hx
  unfold includeLeftK
  exact exists_nonUnitalK_preimage_of_linearSplit (𝕜 := 𝕜) (I := A) (E := A × B) (Q := B)
    (includeLeft (𝕜 := 𝕜) (A := A) (B := B)) (nonUnitalProdSnd (𝕜 := 𝕜) (A := A) (B := B))
    hf hq hzero hlift g hg hg0 hqg j hx

omit [NeZero (BottData.c 𝕜)] in
private theorem comparison_comp_id {U V : Type*}
    [NonUnitalNormedRing U] [NormedSpace 𝕜 U] [IsScalarTower 𝕜 U U] [SMulCommClass 𝕜 U U]
    [NonUnitalNormedRing V] [NormedSpace 𝕜 V] [IsScalarTower 𝕜 V V] [SMulCommClass 𝕜 V V]
    (f : U →ₙₐ[𝕜] V) (g : V →ₙₐ[𝕜] U)
    (hf : Continuous f) (hg : Continuous g) (h : g.comp f = NonUnitalAlgHom.id 𝕜 U) (j : ℤ) :
    (nonUnitalKComparisonMap g hg j).comp (nonUnitalKComparisonMap f hf j) =
      AddMonoidHom.id _ :=
  (nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    ((nonUnitalKComparisonMap_congr j h (hg.comp hf) continuous_id).trans
      (nonUnitalKComparisonMap_id j continuous_id))

omit [NeZero (BottData.c 𝕜)] in
private theorem comparison_comp_zero {U V W : Type*}
    [NonUnitalNormedRing U] [NormedSpace 𝕜 U] [IsScalarTower 𝕜 U U] [SMulCommClass 𝕜 U U]
    [NonUnitalNormedRing V] [NormedSpace 𝕜 V] [IsScalarTower 𝕜 V V] [SMulCommClass 𝕜 V V]
    [NonUnitalNormedRing W] [NormedSpace 𝕜 W] [IsScalarTower 𝕜 W W] [SMulCommClass 𝕜 W W]
    (f : U →ₙₐ[𝕜] V) (g : V →ₙₐ[𝕜] W)
    (hf : Continuous f) (hg : Continuous g) (h : g.comp f = 0) (j : ℤ) :
    (nonUnitalKComparisonMap g hg j).comp (nonUnitalKComparisonMap f hf j) = 0 :=
  (nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    ((nonUnitalKComparisonMap_congr j h (hg.comp hf) continuous_const).trans
      (nonUnitalKComparisonMap_zero j))

omit [NeZero (BottData.c 𝕜)] in
private theorem prodFstK_comp_includeLeftK (j : ℤ) :
    (prodFstK (𝕜 := 𝕜) (A := A) (B := B) j).comp (includeLeftK j) = AddMonoidHom.id _ := by
  let f : A →ₙₐ[𝕜] A × B := includeLeft
  let g : A × B →ₙₐ[𝕜] A := nonUnitalProdFst
  have hF : Continuous f := isEmbedding_includeLeft.continuous
  have hG : Continuous g := continuous_nonUnitalProdFst
  have h : g.comp f = NonUnitalAlgHom.id 𝕜 A := NonUnitalAlgHom.ext fun _ => rfl
  unfold prodFstK includeLeftK
  exact comparison_comp_id (𝕜 := 𝕜) (U := A) (V := A × B) f g hF hG h j

omit [NeZero (BottData.c 𝕜)] in
private theorem prodSndK_comp_includeRightK (j : ℤ) :
    (prodSndK (𝕜 := 𝕜) (A := A) (B := B) j).comp (includeRightK j) = AddMonoidHom.id _ := by
  let f : B →ₙₐ[𝕜] A × B := includeRight
  let g : A × B →ₙₐ[𝕜] B := nonUnitalProdSnd
  have hF : Continuous f := continuous_includeRight
  have hG : Continuous g := continuous_nonUnitalProdSnd
  have h : g.comp f = NonUnitalAlgHom.id 𝕜 B := NonUnitalAlgHom.ext fun _ => rfl
  unfold prodSndK includeRightK
  exact comparison_comp_id (𝕜 := 𝕜) (U := B) (V := A × B) f g hF hG h j

omit [NeZero (BottData.c 𝕜)] in
private theorem prodFstK_comp_includeRightK (j : ℤ) :
    (prodFstK (𝕜 := 𝕜) (A := A) (B := B) j).comp (includeRightK j) = 0 := by
  let f : B →ₙₐ[𝕜] A × B := includeRight
  let g : A × B →ₙₐ[𝕜] A := nonUnitalProdFst
  have hF : Continuous f := continuous_includeRight
  have hG : Continuous g := continuous_nonUnitalProdFst
  have h : g.comp f = (0 : B →ₙₐ[𝕜] A) := NonUnitalAlgHom.ext fun _ => rfl
  unfold prodFstK includeRightK
  exact comparison_comp_zero (𝕜 := 𝕜) (U := B) (V := A × B) (W := A) f g hF hG h j

omit [NeZero (BottData.c 𝕜)] in
private theorem prodSndK_comp_includeLeftK (j : ℤ) :
    (prodSndK (𝕜 := 𝕜) (A := A) (B := B) j).comp (includeLeftK j) = 0 := by
  let f : A →ₙₐ[𝕜] A × B := includeLeft
  let g : A × B →ₙₐ[𝕜] B := nonUnitalProdSnd
  have hF : Continuous f := isEmbedding_includeLeft.continuous
  have hG : Continuous g := continuous_nonUnitalProdSnd
  have h : g.comp f = (0 : A →ₙₐ[𝕜] B) := NonUnitalAlgHom.ext fun _ => rfl
  unfold prodSndK includeLeftK
  exact comparison_comp_zero (𝕜 := 𝕜) (U := A) (V := A × B) (W := B) f g hF hG h j

omit [NeZero (BottData.c 𝕜)] in
theorem nonUnitalKProdCoordinates_bijective [CompleteSpace A] [CompleteSpace B] (j : ℤ) :
    Function.Bijective (nonUnitalKProdCoordinates (𝕜 := 𝕜) (A := A) (B := B) j) := by
  unfold nonUnitalKProdCoordinates
  exact bijective_prod_of_split (includeLeftK j) (includeRightK j) (prodFstK j) (prodSndK j)
    (prodFstK_comp_includeLeftK j) (prodSndK_comp_includeRightK j)
    (prodFstK_comp_includeRightK j) (prodSndK_comp_includeLeftK j) (nonUnitalKProd_exact j)

end Bost.Analytic
