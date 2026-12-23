module

public import Bost.KTheory.ClutchIndex
public import Bost.KTheory.ToeplitzFinite

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix Bost.TopK Bost.KTheory.Toeplitz

namespace Bost.KTheory

variable {A : Type*} [NormedRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
    (n m : ℕ)

abbrev ClutchIndexType (ι : Type) (n : ℕ) := (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ Fin n)
local notation "T" => ClutchIndexType ι n
local notation "D" => Matrix T T A
local notation "W" => (Half m) × T

def positiveClutchProjection : D := fromBlocks
  (fromBlocks (0 : Matrix (ι⊕ι) (ι⊕ι) A) 0 0 (reference A ι).val) 0 0 0

def negativeClutchProjection (p : Proj A ι) : D :=
  fromBlocks (fromBlocks p.val 0 0 (0 : Matrix (ι⊕ι) (ι⊕ι) A)) 0 0 0

theorem positiveClutchProjection_idem :
    positiveClutchProjection (A:=A) (ι:=ι) n * positiveClutchProjection n =
      positiveClutchProjection n := by simp [positiveClutchProjection,fromBlocks_multiply,(reference A ι).property]

theorem negativeClutchProjection_idem (p : Proj A ι) :
    negativeClutchProjection n p * negativeClutchProjection n p = negativeClutchProjection n p := by
  simp [negativeClutchProjection,fromBlocks_multiply,p.property]

theorem clutchProjections_orthogonal (p : Proj A ι) :
    positiveClutchProjection n * negativeClutchProjection n p=0 ∧
      negativeClutchProjection n p * positiveClutchProjection n=0 := by
  simp [positiveClutchProjection,negativeClutchProjection,fromBlocks_multiply]

omit [DecidableEq ι] in
theorem continuous_negativeClutchProjection :
    Continuous (negativeClutchProjection (A:=A) (ι:=ι) n) :=
  (continuous_subtype_val.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_fromBlocks
    continuous_const continuous_const continuous_const

def clutchEnd (p : Proj A ι) : Matrix W W A :=
  Matrix.compRingEquiv (Half m) T A (fromBlocks
    (1 - first m (positiveClutchProjection (A:=A) (ι:=ι) n)) 0 0
    (first m (negativeClutchProjection n p)))

def endEmbedding (hm : 0 < m) : (ι⊕ι) ↪ W where
  toFun i := (.inr ⟨0,hm⟩,.inl (.inl i))
  inj' := by intro i j h; cases h; rfl

abbrev EndComplement (hm : 0 < m) := {w : W // w ∉ Set.range (endEmbedding (ι:=ι) n m hm)}


def endEquiv (hm : 0 < m) : W ≃ ((ι⊕ι)⊕EndComplement (ι:=ι) n m hm) :=
  ((Equiv.sumCongr (Equiv.ofInjective (endEmbedding (ι:=ι) n m hm) (endEmbedding n m hm).injective)
    (Equiv.refl _)).trans (Equiv.sumCompl fun w => w ∈ Set.range (endEmbedding (ι:=ι) n m hm))).symm

omit [Fintype ι] [DecidableEq ι] in
theorem endEquiv_inl (hm : 0 < m) (i : ι⊕ι) :
    (endEquiv n m hm).symm (.inl i) = endEmbedding (ι:=ι) n m hm i := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem endEquiv_inr (hm : 0 < m) (i : EndComplement (ι:=ι) n m hm) :
    (endEquiv n m hm).symm (.inr i) = i.val := rfl

def endConstant (hm : 0 < m) :
    Matrix (EndComplement (ι:=ι) n m hm) (EndComplement (ι:=ι) n m hm) A :=
  (clutchEnd n m (reference A ι)).submatrix Subtype.val Subtype.val

theorem clutchEnd_block (hm : 0 < m) (p : Proj A ι) :
    Matrix.reindexRingEquiv A (endEquiv n m hm) (clutchEnd n m p) =
      fromBlocks p.val 0 0 (endConstant (A:=A) (ι:=ι) n m hm) := by
  apply Matrix.ext
  rintro (i|i) (j|j)
  · change clutchEnd n m p ((endEquiv n m hm).symm (.inl i)) ((endEquiv n m hm).symm (.inl j)) = _
    rw [endEquiv_inl,endEquiv_inl]
    simp [clutchEnd, endEmbedding, Matrix.comp_apply, first, negativeClutchProjection]
  · change clutchEnd n m p ((endEquiv n m hm).symm (.inl i)) ((endEquiv n m hm).symm (.inr j)) = _
    rw [endEquiv_inl,endEquiv_inr]
    change _ = (0:A)
    obtain ⟨⟨k,l⟩,hj⟩ := j
    rcases k with k|k
    · rfl
    · rcases l with (l|l)
      · rcases l with l|l
        · have hk : k.val ≠ 0 := by
            intro h
            apply hj
            refine ⟨l,?_⟩
            exact Prod.ext (congrArg Sum.inr (Fin.ext h.symm)) rfl
          have he : (⟨0,hm⟩ : Fin m) ≠ k := fun e => hk (congrArg Fin.val e).symm
          simp [clutchEnd,endEmbedding,Matrix.comp_apply,first,negativeClutchProjection,he]
        · simp [clutchEnd,endEmbedding,Matrix.comp_apply,first,negativeClutchProjection,Matrix.diagonal_apply] ; split <;> rfl
      · simp [clutchEnd,endEmbedding,Matrix.comp_apply,first,negativeClutchProjection,Matrix.diagonal_apply] ; split <;> rfl
  · change clutchEnd n m p ((endEquiv n m hm).symm (.inr i)) ((endEquiv n m hm).symm (.inl j)) = _
    rw [endEquiv_inr,endEquiv_inl]
    change _ = (0:A)
    obtain ⟨⟨k,l⟩,hi⟩ := i
    rcases k with k|k
    · rfl
    · rcases l with (l|l)
      · rcases l with l|l
        · have hk : k.val ≠ 0 := by
            intro h
            apply hi
            refine ⟨l,?_⟩
            exact Prod.ext (congrArg Sum.inr (Fin.ext h.symm)) rfl
          have he : k ≠ (⟨0,hm⟩ : Fin m) := fun e => hk (congrArg Fin.val e)
          simp [clutchEnd,endEmbedding,Matrix.comp_apply,first,negativeClutchProjection,he]
        · simp [clutchEnd,endEmbedding,Matrix.comp_apply,first,negativeClutchProjection,Matrix.diagonal_apply] ; split <;> (try split) <;> rfl
      · simp [clutchEnd,endEmbedding,Matrix.comp_apply,first,negativeClutchProjection,Matrix.diagonal_apply] ; split <;> (try split) <;> rfl
  · change clutchEnd n m p ((endEquiv n m hm).symm (.inr i)) ((endEquiv n m hm).symm (.inr j)) = _
    rw [endEquiv_inr,endEquiv_inr]
    change clutchEnd n m p i.val j.val = clutchEnd n m (reference A ι) i.val j.val
    obtain ⟨⟨k,l⟩,hi⟩ := i
    obtain ⟨⟨k',l'⟩,hj⟩ := j
    rcases k with k|k <;> rcases k' with k'|k'
    · rfl
    · rfl
    · rfl
    · rcases l with l|l <;> rcases l' with l'|l'
      all_goals try
        rcases l with l|l <;> rcases l' with l'|l'
      · have hk : k.val ≠ 0 := by
          intro h
          apply hi
          refine ⟨l,?_⟩
          exact Prod.ext (congrArg Sum.inr (Fin.ext h.symm)) rfl
        simp [clutchEnd,Matrix.comp_apply,first,negativeClutchProjection,Matrix.diagonal_apply,hk]
      all_goals simp [clutchEnd,Matrix.comp_apply,first,negativeClutchProjection,Matrix.diagonal_apply]
      all_goals split <;> (try split) <;> rfl

end Bost.KTheory
