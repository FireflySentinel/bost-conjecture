module

public import Definitions.Spec.Structure
public import Definitions.TopK.Relative
public import Definitions.TopK.Bott

@[expose] public section

noncomputable section

open scoped Classical unitInterval Topology Topology.Homotopy

open ContinuousMap

namespace Bost.TopK

open Matrix Spec

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

def product (v : Euclid (B 𝕜)) (p : Proj A ι) : Matrix (Next 𝕜 ι) (Next 𝕜 ι) A :=
  skron p.val (bottE 𝕜 (coord 𝕜 v)) + skron (1-p.val) (bottE0 𝕜)

def productProjection (v : Euclid (B 𝕜)) (p : Proj A ι) :
    {q : Matrix (Next 𝕜 ι) (Next 𝕜 ι) A // q*q=q} := by
  refine ⟨product v p, ?_⟩
  have skron_apply (p : Matrix (ι ⊕ ι) (ι ⊕ ι) A) (e : Matrix (BI 𝕜) (BI 𝕜) 𝕜) (x y) :
      skron p e x y = e x.2 y.2 • p x.1 y.1 := rfl

  have skron_mul (p p' : Matrix (ι ⊕ ι) (ι ⊕ ι) A) (e e' : Matrix (BI 𝕜) (BI 𝕜) 𝕜) :
      skron p e * skron p' e' = skron (p * p') (e * e') := by
    ext x y
    simp only [Matrix.mul_apply, skron_apply, Fintype.sum_prod_type, Finset.sum_smul,
      Finset.smul_sum, smul_mul_smul_comm]
  have skron_zero (e : Matrix (BI 𝕜) (BI 𝕜) 𝕜) : skron (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) A) e = 0 := by
    ext x y; simp [skron_apply]
  have bottE_idem (r : BR 𝕜) : bottE 𝕜 r * bottE 𝕜 r = bottE 𝕜 r :=
    (bottProjection 𝕜 r).property
  have bottE0_idem : bottE0 𝕜 * bottE0 𝕜 = bottE0 𝕜 := (bottConstant 𝕜).property
  have h₁ : p.val * (1-p.val) = 0 := by rw [mul_sub,mul_one,p.property,sub_self]
  have h₂ : (1-p.val) * p.val = 0 := by rw [sub_mul,one_mul,p.property,sub_self]
  have hp : (1-p.val)*(1-p.val) = 1-p.val :=
    (show IsIdempotentElem p.val from p.property).one_sub
  simp only [product,mul_add,add_mul,skron_mul,p.property,hp,h₁,h₂,
    bottE_idem,bottE0_idem,skron_zero,add_zero,zero_add]

def productMap : C(Euclid (B 𝕜) × Proj A ι, Matrix (Next 𝕜 ι) (Next 𝕜 ι) A) where
  toFun z := product z.1 z.2
  continuous_toFun := by
    refine continuous_matrix fun x y => ?_
    have hp : Continuous (fun z : Euclid (B 𝕜) × Proj A ι => z.2.val) := continuous_snd.subtype_val
    have h₁ := hp.matrix_elem x.1 y.1
    have hc : Continuous (bottE 𝕜) := (bottFamily 𝕜).val.continuous.subtype_val
    have hv : Continuous (fun z : Euclid (B 𝕜) × Proj A ι => z.1) := continuous_fst
    have h₂ := (hc.comp ((coord 𝕜).continuous.comp hv)).matrix_elem x.2 y.2
    have h₃ : Continuous (fun z : Euclid (B 𝕜) × Proj A ι => (1 - z.2.val) x.1 y.1) :=
      (continuous_const.sub hp).matrix_elem x.1 y.1
    exact (h₂.smul h₁).add (h₃.const_smul (bottE0 𝕜 x.2 y.2))

def bott (v : Euclid (B 𝕜)) (p : Proj A ι) : Proj A (Next 𝕜 ι) :=
  ⟨difference (product v p) (product v (reference A ι)),
    (relativeDifference (productProjection v p) (productProjection v (reference A ι))).val.property⟩

def bottContinuousMap : C(Euclid (B 𝕜) × Proj A ι, Proj A (Next 𝕜 ι)) where
  toFun z := bott z.1 z.2
  continuous_toFun := by
    let f := productMap (𝕜 := 𝕜) (A := A) (ι := ι)
    let g : C(Euclid (B 𝕜) × Proj A ι, Matrix (Next 𝕜 ι) (Next 𝕜 ι) A) :=
      ⟨fun z => product z.1 (reference A ι),
        f.continuous.comp (continuous_fst.prodMk continuous_const)⟩
    have hRaw : Continuous (fun z : Euclid (B 𝕜) × Proj A ι =>
        difference (product z.1 z.2) (product z.1 (reference A ι))) :=
      (differenceMap f g).continuous
    exact hRaw.subtype_mk (fun z => (bott z.1 z.2).property)

def bottMap :
    {f : C(Euclid (B 𝕜) × Proj A ι, Proj A (Next 𝕜 ι)) //
      (∀ v, f (v,reference A ι) = reference A (Next 𝕜 ι)) ∧
        ∀ {v}, 1 ≤ ‖v‖ → ∀ p, f (v,p) = reference A (Next 𝕜 ι)} := by
  have hReference (v : Euclid (B 𝕜)) : bott v (reference A ι) = reference A (Next 𝕜 ι) :=
    (relativeDifference (productProjection v (reference A ι))
      (productProjection v (reference A ι))).property rfl
  have hOuter (v : Euclid (B 𝕜)) (hv : 1 ≤ ‖v‖) (p : Proj A ι) :
      bott v p = reference A (Next 𝕜 ι) := by
    have skronAdd (p p' : Matrix (ι ⊕ ι) (ι ⊕ ι) A) (e : Matrix (BI 𝕜) (BI 𝕜) 𝕜) :
        skron (p + p') e = skron p e + skron p' e := by
      ext x y; simp [skron]
    have hc : 1 ≤ ‖coord 𝕜 v‖ := (scaledCoordinates 𝕜).property v (by linarith)
    have hProjection : bottProjection 𝕜 (coord 𝕜 v) = bottConstant 𝕜 :=
      (bottFamily 𝕜).property (coord 𝕜 v) hc
    have hb : bottE 𝕜 (coord 𝕜 v) = bottE0 𝕜 :=
      congrArg (fun q : {q : Matrix (BI 𝕜) (BI 𝕜) 𝕜 // q*q=q} => q.val) hProjection
    have hp (q : Proj A ι) : product v q = skron 1 (bottE0 𝕜) := by
      rw [product,hb,← skronAdd,add_sub_cancel]
    have hpq : productProjection v p = productProjection v (reference A ι) :=
      Subtype.ext ((hp p).trans (hp (reference A ι)).symm)
    exact (relativeDifference (productProjection v p)
      (productProjection v (reference A ι))).property hpq
  exact ⟨bottContinuousMap, hReference, fun {v} => hOuter v⟩

end Bost.TopK
