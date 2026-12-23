module

public import Bost.Amenable.HigsonKasparovTransition
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public noncomputable section

open Filter Topology
open scoped TensorProduct ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

def fockIndexJoin (m n : ℕ) : (Finset (Fin m) × Finset (Fin n)) ≃ Finset (Fin (m+n)) :=
  (Finset.sumEquiv.symm.toEquiv.trans (Equiv.finsetCongr finSumFinEquiv))

def fockJoin (m n : ℕ) : (Fock m ⊗[ℂ] Fock n) ≃ₗᵢ[ℂ] Fock (m+n) :=
  ((EuclideanSpace.basisFun _ ℂ).tensorProduct (EuclideanSpace.basisFun _ ℂ)).equiv
    (EuclideanSpace.basisFun _ ℂ) (fockIndexJoin m n)

theorem fockJoin_apply (m n : ℕ) (U : Finset (Fin m)) (V : Finset (Fin n)) :
    fockJoin m n (eK U ⊗ₜ[ℂ] eK V) = eK (fockIndexJoin m n (U,V)) := by
  simpa only [fockJoin,EuclideanSpace.basisFun_apply,eK,OrthonormalBasis.tensorProduct_apply] using
    OrthonormalBasis.equiv_apply_basis
      ((EuclideanSpace.basisFun (Finset (Fin m)) ℂ).tensorProduct (EuclideanSpace.basisFun (Finset (Fin n)) ℂ))
      (EuclideanSpace.basisFun (Finset (Fin (m+n))) ℂ) (fockIndexJoin m n) (U,V)

variable {m n : ℕ}

def realSplit (x : RealVec (m+n)) : RealVec m × RealVec n :=
  (WithLp.toLp 2 (fun i => x (i.castAdd n)),WithLp.toLp 2 (fun j => x (j.natAdd m)))

def realJoin (y : RealVec m × RealVec n) : RealVec (m+n) :=
  WithLp.toLp 2 (fun k => Sum.elim (fun i => y.1 i) (fun j => y.2 j) (finSumFinEquiv.symm k))

theorem realSplit_realJoin (y : RealVec m × RealVec n) : realSplit (realJoin y) = y := by
  apply Prod.ext
  · ext i
    exact congrArg (Sum.elim (fun i => y.1 i) (fun j => y.2 j)) (finSumFinEquiv_symm_apply_castAdd i)
  · ext j
    exact congrArg (Sum.elim (fun i => y.1 i) (fun j => y.2 j)) (finSumFinEquiv_symm_apply_natAdd j)

theorem realJoin_realSplit (x : RealVec (m+n)) : realJoin (realSplit x) = x := by
  ext k
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
  rcases i with i | j
  · simp only [finSumFinEquiv_apply_left,realJoin,PiLp.toLp_apply,finSumFinEquiv_symm_apply_castAdd,
      Sum.elim_inl,realSplit]
  · simp only [finSumFinEquiv_apply_right,realJoin,PiLp.toLp_apply,finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inr,realSplit]

theorem continuous_realSplit (m n : ℕ) : Continuous (realSplit (m:=m) (n:=n)) := by
  apply Continuous.prodMk <;> apply (PiLp.continuous_toLp 2 _).comp <;> apply continuous_pi
  · exact fun i => PiLp.continuous_apply 2 _ (i.castAdd n)
  · exact fun j => PiLp.continuous_apply 2 _ (j.natAdd m)

theorem continuous_realJoin (m n : ℕ) : Continuous (realJoin (m:=m) (n:=n)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro k
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
  rcases i with i | j
  · simp only [Equiv.symm_apply_apply,Sum.elim_inl]
    exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp continuous_fst
  · simp only [Equiv.symm_apply_apply,Sum.elim_inr]
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_snd

def splitStageCoordinates (m n : ℕ) : StageSpace (m+n) ≃ₜ SplitStageSpace m n where
  toFun x := ((x.1,((realSplit x.2.1).2,(realSplit x.2.2).2)),((realSplit x.2.1).1,(realSplit x.2.2).1))
  invFun x := (x.1.1,(realJoin (x.2.1,x.1.2.1),realJoin (x.2.2,x.1.2.2)))
  left_inv x := by simp only [Prod.mk.eta,realJoin_realSplit]
  right_inv x := by simp only [realSplit_realJoin,Prod.mk.eta]
  continuous_toFun := by
    let L := continuous_realSplit m n
    have h₁ := L.comp (continuous_fst.comp (continuous_snd (X:=ℝ) (Y:=RealVec (m+n) × RealVec (m+n))))
    have h₂ := L.comp (continuous_snd.comp (continuous_snd (X:=ℝ) (Y:=RealVec (m+n) × RealVec (m+n))))
    exact (continuous_fst.prodMk ((h₁.snd).prodMk h₂.snd)).prodMk (h₁.fst.prodMk h₂.fst)
  continuous_invFun := by
    let L := continuous_realJoin m n
    exact continuous_fst.fst.prodMk
      ((L.comp (continuous_snd.fst.prodMk continuous_fst.snd.fst)).prodMk
        (L.comp (continuous_snd.snd.prodMk continuous_fst.snd.snd)))

def splitSpinHom (m n : ℕ) : SplitSpinOps m n →⋆ₐ[ℂ] SpinOps (m+n) :=
  (fockJoin m n).conjStarAlgEquiv.toStarAlgHom

def splitStageFunction (f : SplitStage m n) : Stage (m+n) where
  toFun x := splitSpinHom m n (f (splitStageCoordinates m n x))
  continuous_toFun := (map_continuous (splitSpinHom m n)).comp
    ((map_continuous f).comp (splitStageCoordinates m n).continuous)
  zero_at_infty' := by
    have h : Tendsto (fun x => f (splitStageCoordinates m n x)) (cocompact (StageSpace (m+n))) (𝓝 0) :=
      (ZeroAtInftyContinuousMapClass.zero_at_infty f).comp
        ((isProperMap_iff_tendsto_cocompact.mp (splitStageCoordinates m n).isProperMap).2)
    have h₀ := (map_continuous (splitSpinHom m n)).tendsto 0
    rw [map_zero] at h₀
    exact h₀.comp h

theorem splitStageFunction_apply (f : SplitStage m n) (x : StageSpace (m+n)) :
    splitStageFunction f x = splitSpinHom m n (f (splitStageCoordinates m n x)) := rfl

def splitStageHom (m n : ℕ) :=
  fieldHom (splitStageFunction (m:=m) (n:=n))
    (fun _ => (splitSpinHom m n).comp (StarAlgHom.fst ℂ (SplitSpinOps m n) (SplitSpinOps m n)))
    (splitStageCoordinates m n) (splitStageCoordinates m n) splitStageFunction_apply

def stageTransition (m n : ℕ) :=
  fieldHom (fun f : Stage m => splitStageFunction (transitionFunction (n:=n) f))
    (fun x => (splitSpinHom m n).comp (splitSpectralEval (splitStageCoordinates m n x)))
    (fun x => splitPositive (splitStageCoordinates m n x))
    (fun x => splitNegative (splitStageCoordinates m n x)) (fun _ _ => rfl)

end Bost.Amenable.HigsonKasparov
