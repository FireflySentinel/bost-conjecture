module

public import Bost.LocallyCompact.C0Action

@[expose] public section

noncomputable section
open Filter ZeroAtInftyContinuousMap Bost.Analytic
open scoped ZeroAtInfty Topology

namespace Bost.LocallyCompact

variable {G X 𝕜 A : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    (α : IsometricAction 𝕜 G A)

def diagonalC0On (g : G) (f : C₀(X, A)) : C₀(X, A) :=
  let j := Homeomorph.smul (α := X) g⁻¹
  let h := f.comp j.toCocompactMap
  ⟨⟨fun x => α g (h x), (α.continuous g).comp h.continuous⟩,
    (show Tendsto (fun a : A => α g a) (𝓝 0) (𝓝 0) by
      simpa only [map_zero] using (α.continuous g).tendsto (0 : A)).comp h.zero_at_infty'⟩

@[simp] theorem diagonalC0On_apply (g : G) (f : C₀(X, A)) (x : X) :
    diagonalC0On α g f x = α g (f (g⁻¹ • x)) := rfl

theorem diagonalC0On_norm_le (g : G) (f : C₀(X, A)) : ‖diagonalC0On α g f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
    (α.norm_apply g (f (g⁻¹ • x))).trans_le (f.toBCF.norm_coe_le_norm _)

def diagonalC0Equiv (g : G) : C₀(X, A) ≃+* C₀(X, A) where
  toFun := diagonalC0On α g
  invFun := diagonalC0On α g⁻¹
  left_inv f := ZeroAtInftyContinuousMap.ext fun x => by
    simp only [diagonalC0On_apply, inv_inv, inv_smul_smul, ← α.mul_apply, inv_mul_cancel, α.one_apply]
  right_inv f := ZeroAtInftyContinuousMap.ext fun x => by
    simp only [diagonalC0On_apply, inv_inv, smul_inv_smul, ← α.mul_apply, mul_inv_cancel, α.one_apply]
  map_add' f h := ZeroAtInftyContinuousMap.ext fun x => map_add (α g) (f (g⁻¹ • x)) (h (g⁻¹ • x))
  map_mul' f h := ZeroAtInftyContinuousMap.ext fun x => map_mul (α g) (f (g⁻¹ • x)) (h (g⁻¹ • x))

def diagonalC0Action : IsometricAction 𝕜 G C₀(X, A) where
  toMonoidHom :=
    { toFun := diagonalC0Equiv α
      map_one' := RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun x => by
        change diagonalC0On α 1 f x = f x
        simp only [diagonalC0On_apply, inv_one, one_smul, α.one_apply]
      map_mul' g h := RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun x => by
        change diagonalC0On α (g * h) f x = diagonalC0On α g (diagonalC0On α h f) x
        simp only [diagonalC0On_apply, mul_inv_rev, mul_smul, α.mul_apply] }
  smul_toMonoidHom g r f := ZeroAtInftyContinuousMap.ext fun x => α.map_smul g r (f (g⁻¹ • x))
  norm_toMonoidHom g f := by
    apply le_antisymm (diagonalC0On_norm_le α g f)
    have h := diagonalC0On_norm_le α g⁻¹ (diagonalC0On α g f)
    exact (congrArg norm ((diagonalC0Equiv α g).left_inv f)).symm.le.trans h

@[simp] theorem diagonalC0Action_apply (g : G) (f : C₀(X, A)) (x : X) :
    diagonalC0Action α g f x = α g (f (g⁻¹ • x)) := rfl

instance [StarRing A] [CStarRing A] [α.PreservesStar] :
    (diagonalC0Action (X := X) α).PreservesStar where
  map_star g f := ZeroAtInftyContinuousMap.ext fun x =>
    IsometricAction.PreservesStar.map_star (α := α) g (f (g⁻¹ • x))

theorem diagonalC0Action_eval_equivariant (K : Subgroup G) (o : X)
    (ho : ∀ k ∈ K, k • o = o) (k : K) (f : C₀(X, A)) :
    diagonalC0Action α (k : G) f o = α k (f o) := by
  rw [diagonalC0Action_apply, ho (k : G)⁻¹ (K.inv_mem k.property)]

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space X]
    [ContinuousSMul G X] [α.StronglyContinuous]

instance : (diagonalC0Action (X := X) α).StronglyContinuous where
  continuous_orbit f :=
    continuous_of_jointlyContinuous_translationNorm (fun g => diagonalC0Action α g f) f
      (α.continuous_uncurry.comp (continuous_fst.prodMk
        (f.continuous.comp (continuous_fst.inv.smul continuous_snd))))
      (fun g x => α.norm_apply g (f (g⁻¹ • x)))

end Bost.LocallyCompact
