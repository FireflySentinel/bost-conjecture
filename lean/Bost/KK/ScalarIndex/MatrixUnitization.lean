module

public import Bost.KK.ScalarIndex.MatrixInclusion
public import Bost.KK.ScalarIndex.UnitalFreeMatrix
public import Bost.KK.ScalarIndex.UnitizationObject
public import Bost.KK.Descent.Factorization.Kernel

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped Classical

namespace Bost.KK.ScalarIndex

open Analytic Statement Factorization RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B] (ι : Type) [Fintype ι]

local notation "U" => Unitization 𝕜 B
local notation "K" => freeCompactObj (𝕜 := 𝕜) (G := G) B ι

attribute [local instance] matrixUnitizationCStar matrixUnitizationSeparable matrixScalarCStar

local notation "p" => freeMatrixQuotient (𝕜 := 𝕜) (G := G) B ι

theorem freeMatrixQuotient_incl (a : (K).alg.carrier) :
    (p).toHom ((freeMatrixInclusion B ι).toHom a)=0 := by
  obtain ⟨a,rfl⟩ := compactMatrix_surjective (G := G) B ι a
  refine (congrArg (p).toHom (freeCompactMap_ofMatrix (𝕜 := 𝕜) (G := G) B ι U (unitizationInclusion (G := G) B).toHom a)).trans
    ((freeCompactMap_ofMatrix (𝕜 := 𝕜) (G := G) U ι (scalarObj.{u,v} 𝕜 G).alg.carrier (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom _).trans ?_)
  have h : (a.map (unitizationInclusion (𝕜 := 𝕜) (G := G) B).toHom).map (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom = 0 :=
    Matrix.ext fun _ _ => rfl
  rw [h]
  exact map_zero (compactMatrixHom (𝕜 := 𝕜) (G := G) (scalarObj.{u,v} 𝕜 G).alg.carrier ι)

def freeMatrixKernel : EquivHom K (Kernel.obj p) where
  toHom :=
    { toFun := fun a => ⟨(freeMatrixInclusion B ι).toHom a,(Kernel.mem_sub p _).mpr (freeMatrixQuotient_incl B ι a)⟩
      map_zero' := Subtype.ext (map_zero (freeMatrixInclusion B ι).toHom)
      map_add' a b := Subtype.ext (map_add (freeMatrixInclusion B ι).toHom a b)
      map_mul' a b := Subtype.ext (map_mul (freeMatrixInclusion B ι).toHom a b)
      map_smul' r a := Subtype.ext (map_smul (freeMatrixInclusion B ι).toHom r a)
      map_star' a := Subtype.ext (map_star (freeMatrixInclusion B ι).toHom a) }
  equivariant r a := Subtype.ext ((freeMatrixInclusion B ι).equivariant r a)

theorem freeMatrixKernel_injective : Function.Injective (freeMatrixKernel (𝕜 := 𝕜) (G := G) B ι).toHom := by
  intro a b h
  obtain ⟨a,rfl⟩ := compactMatrix_surjective (G := G) B ι a
  obtain ⟨b,rfl⟩ := compactMatrix_surjective (G := G) B ι b
  have he := congrArg Subtype.val h
  change (freeCompactMap B ι U (unitizationInclusion B).toHom).toHom (compactOfMatrix B ι a) =
    (freeCompactMap B ι U (unitizationInclusion B).toHom).toHom (compactOfMatrix B ι b) at he
  rw [freeCompactMap_ofMatrix,freeCompactMap_ofMatrix] at he
  have hab := compactMatrix_injective U ι he
  congr 1
  exact Matrix.ext fun i j => congrArg (fun m : Matrix ι ι U => (m i j).snd) hab

theorem freeMatrixKernel_surjective : Function.Surjective (freeMatrixKernel (𝕜 := 𝕜) (G := G) B ι).toHom := by
  intro a
  obtain ⟨m,hm⟩ := compactMatrix_surjective (G := G) U ι a.val
  have hz : compactOfMatrix (𝕜 := 𝕜) (G := G) (scalarObj.{u,v} 𝕜 G).alg.carrier ι (m.map (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom) = 0 :=
    (freeCompactMap_ofMatrix (𝕜 := 𝕜) (G := G) U ι (scalarObj.{u,v} 𝕜 G).alg.carrier (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom m).symm.trans
      ((congrArg (p).toHom hm).trans ((Kernel.mem_sub p _).mp a.property))
  have hzero := compactMatrix_injective (𝕜 := 𝕜) (G := G) (scalarObj.{u,v} 𝕜 G).alg.carrier ι
    (hz.trans (map_zero (compactMatrixHom (𝕜 := 𝕜) (G := G) (scalarObj.{u,v} 𝕜 G).alg.carrier ι)).symm)
  refine ⟨compactOfMatrix B ι (m.map (fun x => x.snd)),Subtype.ext
    ((freeCompactMap_ofMatrix (𝕜 := 𝕜) (G := G) B ι U (unitizationInclusion (G := G) B).toHom _).trans
      ((congrArg (compactOfMatrix (𝕜 := 𝕜) (G := G) U ι) ?_).trans hm))⟩
  apply Matrix.ext
  intro i j
  apply Unitization.ext
  · exact (congrArg (fun m' : Matrix ι ι (scalarObj.{u,v} 𝕜 G).alg.carrier => (m' i j).down) hzero).symm
  · rfl

def freeMatrixKernelEquiv : (K).alg.carrier ≃⋆ₐ[𝕜] (Kernel.obj p).alg.carrier :=
  StarAlgEquiv.ofBijective (freeMatrixKernel B ι).toHom
    ⟨freeMatrixKernel_injective B ι,freeMatrixKernel_surjective B ι⟩

local notation "H" => freeModule (𝕜 := 𝕜) B ι

def matrixLeftCompact (m : Matrix ι ι U) (a : (K).alg.carrier) : (K).alg.carrier :=
  ⟨matrixAdjHom B ι m * a.val,(H).adjointable_mul_mem_compact _ a.property⟩

theorem freeMatrixInclusion_left (m : Matrix ι ι U) (a : (K).alg.carrier) :
    (freeMatrixInclusion B ι).toHom (matrixLeftCompact B ι m a) =
      compactOfMatrix U ι m * (freeMatrixInclusion B ι).toHom a := by
  obtain ⟨a,rfl⟩ := compactMatrix_surjective (G := G) B ι a
  let f := (unitizationInclusion (𝕜 := 𝕜) (G := G) B).toHom
  let c := m * a.map f
  let c₀ := c.map (fun x => x.snd)
  have he : c₀.map f=c := by
    apply Matrix.ext
    intro i j
    have hz : (c i j).fst=0 := by
      let q := (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom
      have h : c.map q = 0 := by
        change (m * a.map f).map q = _
        rw [Matrix.map_mul]
        change m.map q * (0 : Matrix ι ι (scalarObj.{u,v} 𝕜 G).alg.carrier) = 0
        rw [mul_zero]
      exact congrArg (fun z : Matrix ι ι (scalarObj.{u,v} 𝕜 G).alg.carrier => (z i j).down) h
    exact Unitization.ext hz.symm rfl
  have hm : matrixLeftCompact B ι m (compactOfMatrix (𝕜 := 𝕜) (G := G) B ι a) = compactOfMatrix (𝕜 := 𝕜) (G := G) B ι c₀ := by
    apply Subtype.ext
    change matrixAdjHom B ι m * matrixAdjHom B ι (a.map f) = matrixAdjHom B ι (c₀.map f)
    rw [← map_mul,he]
  refine (congrArg (freeMatrixInclusion (𝕜 := 𝕜) (G := G) B ι).toHom hm).trans
    ((freeCompactMap_ofMatrix (𝕜 := 𝕜) (G := G) B ι U f c₀).trans ?_)
  refine (congrArg (compactOfMatrix (𝕜 := 𝕜) (G := G) U ι) he).trans
    ((map_mul (compactMatrixHom (𝕜 := 𝕜) (G := G) U ι) m (a.map f)).trans ?_)
  exact congrArg (compactOfMatrix (𝕜 := 𝕜) (G := G) U ι m * ·) (freeCompactMap_ofMatrix (𝕜 := 𝕜) (G := G) B ι U f a).symm

def unitizedMatrixOrthogonal (m : Matrix ι ι U) : Matrix ι ι U := orthogonalIdempotent m

omit [SeparableSpace B] in
theorem unitizedMatrixOrthogonal_idem (m : Matrix ι ι U) (hm : m*m=m) :
    unitizedMatrixOrthogonal (𝕜 := 𝕜) B ι m * unitizedMatrixOrthogonal B ι m = unitizedMatrixOrthogonal B ι m :=
  orthogonalIdempotent_idem m hm (unitalMatrixOrthogonalize_isUnit (𝕜 := 𝕜) U ι m hm)

omit [SeparableSpace B] in
theorem unitizedMatrixOrthogonal_star (m : Matrix ι ι U) (hm : m*m=m) :
    star (unitizedMatrixOrthogonal (𝕜 := 𝕜) B ι m) = unitizedMatrixOrthogonal B ι m :=
  orthogonalIdempotent_star m hm (unitalMatrixOrthogonalize_isUnit (𝕜 := 𝕜) U ι m hm)

omit [SeparableSpace B] in
theorem unitizedMatrixOrthogonal_adj (m : Matrix ι ι U) (hm : m*m=m) :
    matrixAdjHom B ι (unitizedMatrixOrthogonal (𝕜 := 𝕜) B ι m) = matrixProjection B ι m :=
  map_orthogonalIdempotent (matrixAdjHom B ι) (matrixAdj_star B ι) m
    (unitalMatrixOrthogonalize_isUnit (𝕜 := 𝕜) U ι m hm)

theorem unitizedMatrixOrthogonal_quotient (a b : Matrix ι ι U) (ha : a*a=a) (hb : b*b=b)
    (h : ∀ i j,(a i j).fst=(b i j).fst) :
    (unitizedMatrixOrthogonal (𝕜 := 𝕜) B ι a).map (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom =
      (unitizedMatrixOrthogonal B ι b).map (unitizationQuotient.{u,v} (𝕜 := 𝕜) (G := G) B).toHom := by
  let f : Matrix ι ι U →+* Matrix ι ι 𝕜 := (Unitization.fstHom 𝕜 B).toRingHom.mapMatrix
  have hf (m : Matrix ι ι U) : f (star m)=star (f m) := Matrix.ext fun _ _ => rfl
  have he : f a=f b := Matrix.ext h
  have ho : f (orthogonalIdempotent a)=f (orthogonalIdempotent b) := by
    rw [map_orthogonalIdempotent f hf a (unitalMatrixOrthogonalize_isUnit (𝕜 := 𝕜) U ι a ha),
      map_orthogonalIdempotent f hf b (unitalMatrixOrthogonalize_isUnit (𝕜 := 𝕜) U ι b hb),he]
  exact Matrix.ext fun i j => congrArg ULift.up (congrArg (fun m : Matrix ι ι 𝕜 => m i j) ho)

end Bost.KK.ScalarIndex
