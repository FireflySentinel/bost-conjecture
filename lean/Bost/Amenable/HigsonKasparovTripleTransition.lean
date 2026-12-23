module

public import Bost.Amenable.HigsonKasparovTripleCoordinates

@[expose] public noncomputable section

open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {m n k : ℕ}

theorem stageSpaceCast_assoc_apply (x : StageSpace ((m+n)+k)) :
    stageSpaceCast (Nat.add_assoc m n k) x =
      (x.1,realCast (Nat.add_assoc m n k) x.2.1,realCast (Nat.add_assoc m n k) x.2.2) := rfl

theorem splitStageCoordinates_assoc (x : StageSpace ((m+n)+k)) :
    let y := splitStageCoordinates (m+n) k x
    let z := splitStageCoordinates m n (splitPositive y)
    splitStageCoordinates m (n+k) (stageSpaceCast (Nat.add_assoc m n k) x) =
      ((x.1,realJoin (z.1.2.1,y.1.2.1),realJoin (z.1.2.2,y.1.2.2)),z.2) := by
  change ((x.1,(realSplit (realCast (Nat.add_assoc m n k) x.2.1)).2,
    (realSplit (realCast (Nat.add_assoc m n k) x.2.2)).2),
    (realSplit (realCast (Nat.add_assoc m n k) x.2.1)).1,
    (realSplit (realCast (Nat.add_assoc m n k) x.2.2)).1) = _
  rw [realSplit_assoc,realSplit_assoc]
  rfl

theorem splitStageCoordinates_negative_inner (x : SplitStageSpace (m+n) k) :
    let z := splitStageCoordinates m n (splitPositive x)
    splitStageCoordinates m n (splitNegative x) = ((-z.1.1,z.1.2),z.2) := rfl

theorem bottRadius_neg_axis (x : StageSpace n) : bottRadius (-x.1,x.2) = bottRadius x := by
  change Real.sqrt ((-x.1)^2+‖x.2.1‖^2+‖x.2.2‖^2) = _
  rw [neg_sq]
  rfl

theorem bottRadius_assoc (x : StageSpace n) (w : StageSpace k)
    (h : x.1 = bottRadius w) :
    bottRadius (w.1,realJoin (x.2.1,w.2.1),realJoin (x.2.2,w.2.2)) = bottRadius x := by
  apply (sq_eq_sq₀ (bottRadius_nonneg _) (bottRadius_nonneg _)).mp
  rw [bottRadius_sq,bottRadius_sq,h,bottRadius_sq,
    norm_sq_realSplit (m:=n) (n:=k) (realJoin (x.2.1,w.2.1)),
    norm_sq_realSplit (m:=n) (n:=k) (realJoin (x.2.2,w.2.2)),realSplit_realJoin,realSplit_realJoin]
  ring

theorem bottOp_axis_real (t : ℝ) (v w : RealVec n) :
    bottOp (t,v,w) = t • spinParity n + clOp (complexPosition v w) := by
  change (t:ℂ) • spinParity n + clOp (complexPosition v w) = _
  exact congrArg (fun x : SpinOps n => x + clOp (complexPosition v w))
    (RCLike.real_smul_eq_coe_smul (K:=ℂ) t (spinParity n)).symm

theorem firstSecondBottOp (x : StageSpace n) (w : StageSpace k) :
    bottOp (w.1,realJoin (x.2.1,w.2.1),realJoin (x.2.2,w.2.2)) =
      firstSpinEmbed n k (clOp (complexPosition x.2.1 x.2.2)) +
      firstSpinEmbed n k (spinParity n) * secondSpinEmbed n k (bottOp w) := by
  have h := splitSpinHom_bottOp (m:=n) (n:=k) (w.1,realJoin (x.2.1,w.2.1),realJoin (x.2.2,w.2.2))
  change splitSpinHom n k
      (firstTensor _ _ (clOp (complexPosition (realSplit (realJoin (x.2.1,w.2.1))).1
        (realSplit (realJoin (x.2.2,w.2.2))).1)) +
        firstTensor _ _ (spinParity n) * secondTensor _ _
        (bottOp (w.1,(realSplit (realJoin (x.2.1,w.2.1))).2,(realSplit (realJoin (x.2.2,w.2.2))).2))) = _ at h
  rw [realSplit_realJoin,realSplit_realJoin] at h
  rw [← h,map_add,map_mul,firstSpinEmbed_eq,firstSpinEmbed_eq,secondSpinEmbed_eq]

theorem bottOp_zero_of_radius_zero (x : StageSpace n) (h : bottRadius x = 0) : bottOp x = 0 := by
  have hsq := bottOp_sq x
  rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hsq
  have hzero : (0:ℝ) • (1 : SpinOps n) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change (0:ℝ) • x = (0 : Fock n)
    exact zero_smul ℝ x
  rw [hzero] at hsq
  have hs := isSelfAdjoint_bottOp x
  have hnorm := CStarRing.norm_mul_self_le (bottOp x)
  rw [hs.star_eq,hsq,norm_zero] at hnorm
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (bottOp x)])

theorem stageTransition_assoc (f : Stage m) :
    stageCast (Nat.add_assoc m n k) (stageTransition (m+n) k (stageTransition m n f)) =
      stageTransition m (n+k) f := by
  apply ZeroAtInftyContinuousMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (stageSpaceCast (Nat.add_assoc m n k)).surjective v
  let y := splitStageCoordinates (m+n) k x
  let z := splitStageCoordinates m n (splitPositive y)
  let s := bottRadius y.1
  let r := bottRadius z.1
  let T := secondSpinEmbed m (n+k) (secondSpinEmbed n k (bottOp y.1))
  let S := secondSpinEmbed m (n+k) (firstSpinEmbed n k (clOp (complexPosition z.1.2.1 z.1.2.2)))
  let L := secondSpinEmbed m (n+k) (firstSpinEmbed n k (spinParity n))
  let X := firstSpinEmbed m (n+k) (f (r,z.2))
  let Y := firstSpinEmbed m (n+k) (f (-r,z.2))
  have hAxis (t : ℝ) : secondSpinEmbed m (n+k) (firstSpinEmbed n k (bottOp (t,z.1.2))) = S+t • L := by
    have h := bottOp_axis_real t z.1.2.1 z.1.2.2
    rw [h]
    let F := (secondSpinEmbed m (n+k)).comp (firstSpinEmbed n k)
    change F (t • spinParity n + clOp (complexPosition z.1.2.1 z.1.2.2)) = _
    rw [map_add]
    have ht : F (t • spinParity n) = t • F (spinParity n) := by
      calc
        _ = F ((t:ℂ) • spinParity n) := congrArg F (RCLike.real_smul_eq_coe_smul (K:=ℂ) t (spinParity n))
        _ = (t:ℂ) • F (spinParity n) := map_smul F _ _
        _ = _ := (RCLike.real_smul_eq_coe_smul (K:=ℂ) t (F (spinParity n))).symm
    rw [ht]
    change t • L + S = S + t • L
    exact add_comm (t • L) S
  have hz : z.1.1 = s := rfl
  have hsplit : splitStageCoordinates m (n+k) (stageSpaceCast (Nat.add_assoc m n k) x) =
      ((y.1.1,realJoin (z.1.2.1,y.1.2.1),realJoin (z.1.2.2,y.1.2.2)),z.2) :=
    splitStageCoordinates_assoc x
  have hrad : bottRadius (y.1.1,realJoin (z.1.2.1,y.1.2.1),realJoin (z.1.2.2,y.1.2.2)) = r :=
    bottRadius_assoc z.1 y.1 hz
  have hb : secondSpinEmbed m (n+k)
      (bottOp (y.1.1,realJoin (z.1.2.1,y.1.2.1),realJoin (z.1.2.2,y.1.2.2))) = S+L*T := by
    rw [firstSecondBottOp z.1 y.1,map_add,map_mul]
  have hc : Commute L T := by
    change Commute (secondSpinEmbed m (n+k) (firstSpinEmbed n k (spinParity n)))
      (secondSpinEmbed m (n+k) (secondSpinEmbed n k (bottOp y.1)))
    apply Commute.map
    change Commute (splitSpinHom n k (firstTensor _ _ (spinParity n)))
      (splitSpinHom n k (secondTensor _ _ (bottOp y.1)))
    apply Commute.map
    exact (tensorHoms_commute (Fock n) (Fock k) (spinParity n) (bottOp y.1)).symm
  rw [stageCast_eval,stageTransition_as_blend (m:=m+n) (n:=k),stageTransition_as_blend (m:=m) (n:=n+k),hsplit]
  change (spinCast (Nat.add_assoc m n k)).toStarAlgHom
    (spectralBlend s (secondSpinEmbed (m+n) k (bottOp y.1))
      (firstSpinEmbed (m+n) k (stageTransition m n f (splitPositive y)))
      (firstSpinEmbed (m+n) k (stageTransition m n f (splitNegative y)))) =
    spectralBlend (bottRadius (y.1.1,realJoin (z.1.2.1,y.1.2.1),realJoin (z.1.2.2,y.1.2.2)))
      (secondSpinEmbed m (n+k) (bottOp (y.1.1,realJoin (z.1.2.1,y.1.2.1),realJoin (z.1.2.2,y.1.2.2))))
      (firstSpinEmbed m (n+k) (f (bottRadius (y.1.1,realJoin (z.1.2.1,y.1.2.1),realJoin (z.1.2.2,y.1.2.2)),z.2)))
      (firstSpinEmbed m (n+k) (f (-bottRadius (y.1.1,realJoin (z.1.2.1,y.1.2.1),realJoin (z.1.2.2,y.1.2.2)),z.2)))
  rw [hrad,hb,starAlgHom_spectralBlend]
  change spectralBlend s (spinCast (Nat.add_assoc m n k) (secondSpinEmbed (m+n) k (bottOp y.1)))
    (spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k (stageTransition m n f (splitPositive y))))
    (spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k (stageTransition m n f (splitNegative y)))) = _
  rw [spinCast_second,stageTransition_as_blend,stageTransition_as_blend]
  have hn : splitStageCoordinates m n (splitNegative y) = ((-z.1.1,z.1.2),z.2) := splitStageCoordinates_negative_inner y
  rw [hn]
  change spectralBlend s T
    (spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k
      (spectralBlend r (secondSpinEmbed m n (bottOp z.1)) (firstSpinEmbed m n (f (r,z.2)))
        (firstSpinEmbed m n (f (-r,z.2))))))
    (spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k
      (spectralBlend (bottRadius (-z.1.1,z.1.2)) (secondSpinEmbed m n (bottOp (-z.1.1,z.1.2)))
      (firstSpinEmbed m n (f (bottRadius (-z.1.1,z.1.2),z.2)))
      (firstSpinEmbed m n (f (-bottRadius (-z.1.1,z.1.2),z.2)))))) =
    spectralBlend r (S+L*T) X Y
  rw [bottRadius_neg_axis]
  have hBlend (r : ℝ) (A X Y : SpinOps (m+n)) :
      spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k (spectralBlend r A X Y)) =
        spectralBlend r (spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k A))
          (spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k X))
          (spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k Y)) :=
    starAlgHom_spectralBlend ((spinCast (Nat.add_assoc m n k)).toStarAlgHom.comp (firstSpinEmbed (m+n) k)) r A X Y
  simp only [hBlend,spinCast_first_second,spinCast_first_first]
  have hp : secondSpinEmbed m (n+k) (firstSpinEmbed n k (bottOp z.1)) = S+s • L := by
    exact hAxis s
  have hm : secondSpinEmbed m (n+k) (firstSpinEmbed n k (bottOp (-z.1.1,z.1.2))) = S-s • L := by
    rw [hAxis,hz,sub_eq_add_neg]
    exact congrArg (fun x => S+x) (neg_smul s L)
  rw [hp,hm,hc.eq]
  exact spectralBlend_nested r s S L T X Y (fun hs => by
    have h0 := bottOp_zero_of_radius_zero y.1 hs
    change secondSpinEmbed m (n+k) (secondSpinEmbed n k (bottOp y.1)) = 0
    rw [h0,map_zero,map_zero])

end Bost.Amenable.HigsonKasparov
