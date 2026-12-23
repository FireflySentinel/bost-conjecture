module

public import Bost.Analytic.ProperCellular
public import Bost.Analytic.C0DiscreteProduct
public import Bost.Analytic.CompactInduction
public import Bost.Proper.OrbitCells

@[expose] public section

noncomputable section

open scoped Classical Topology ZeroAtInfty
open Set Topology Bost.Proper

namespace Bost.Analytic.ProperPatch

variable {G : Type*} [Group G] (D : Finset G) (n : ℕ)

abbrev FlagOrbits := MulAction.orbitRel.Quotient G (AllowedFlag D n)

def allowedOrbitClass (S : AllowedFlag D n) : FlagOrbits D n := Quotient.mk _ S

abbrev OrbitFiber (q : FlagOrbits D n) := {S : AllowedFlag D n // allowedOrbitClass D n S = q}

instance (q : FlagOrbits D n) : MulAction G (OrbitFiber D n q) where
  smul g T := ⟨g • T.val, (MulAction.orbitRel.Quotient.quotient_smul_eq (g := g)).trans T.property⟩
  one_smul T := Subtype.ext (one_smul G T.val)
  mul_smul g h T := Subtype.ext (mul_smul g h T.val)

def orbitFlag (q : FlagOrbits D n) : Flag G := q.out.val.val

theorem rawOrbit_mem (q : FlagOrbits D n) (T : OrbitFiber D n q) :
    ∃ g : G, g • orbitFlag D n q = T.val.val.val := by
  have h : allowedOrbitClass D n T.val = allowedOrbitClass D n q.out :=
    T.property.trans (Quotient.out_eq q).symm
  obtain ⟨g,hg⟩ := Quotient.exact h
  exact ⟨g, congrArg (fun U : AllowedFlag D n => U.val.val) hg⟩

def rawOrbit (q : FlagOrbits D n) (T : OrbitFiber D n q) :
    (orbitFlag D n q).OrbitFlags := ⟨T.val.val.val,rawOrbit_mem D n q T⟩

private theorem rawOrbit_smul (q : FlagOrbits D n) (g : G) (T : OrbitFiber D n q) :
    rawOrbit D n q (g • T) = g • rawOrbit D n q T := Subtype.ext rfl

def orbitFiberBase (q : FlagOrbits D n) : OrbitFiber D n q := ⟨q.out, Quotient.out_eq q⟩

def orbitFiberRep (q : FlagOrbits D n) (T : OrbitFiber D n q) : G :=
  (orbitFlag D n q).orbitRep (rawOrbit D n q T)

theorem orbitFiberRep_smul (q : FlagOrbits D n) (T : OrbitFiber D n q) :
    orbitFiberRep D n q T • orbitFiberBase D n q = T :=
  Subtype.ext (Subtype.ext (Subtype.ext ((orbitFlag D n q).orbitRep_smul (rawOrbit D n q T))))

theorem finite_orbitFiberStabilizer (k : ℕ) (q : FlagOrbits D (k + 1)) :
    Finite (MulAction.stabilizer G (orbitFiberBase D (k + 1) q)) := by
  have hS : (orbitFlag D (k + 1) q).sets.Nonempty := Finset.card_pos.mp (by
    change 0 < q.out.val.val.sets.card
    rw [q.out.val.property]
    exact Nat.zero_lt_succ _)
  letI : Finite (MulAction.stabilizer G (orbitFlag D (k + 1) q)) :=
    Flag.stabilizer_finite_of_nonempty hS
  refine Finite.of_injective (fun g : MulAction.stabilizer G (orbitFiberBase D (k + 1) q) =>
    (⟨g.val, congrArg (fun x : OrbitFiber D (k + 1) q => x.val.val.val) g.property⟩ :
      MulAction.stabilizer G (orbitFlag D (k + 1) q))) ?_
  intro g h e
  exact Subtype.ext (congrArg (fun x : MulAction.stabilizer G (orbitFlag D (k + 1) q) => x.val) e)

def orbitFiberShape (q : FlagOrbits D n) (T : OrbitFiber D n q) :
    (orbitFlag D n q).Interior ≃ₜ T.val.val.val.Interior :=
  (orbitFlag D n q).orbitShapeEquiv (rawOrbit D n q T)

def orbitFiberCells (q : FlagOrbits D n) :
    OrbitFiber D n q × (orbitFlag D n q).Interior ≃ₜ (Σ T : OrbitFiber D n q, T.val.val.val.Interior) where
  toFun p := ⟨p.1,orbitFiberShape D n q p.1 p.2⟩
  invFun p := (p.1,(orbitFiberShape D n q p.1).symm p.2)
  left_inv p := Prod.ext rfl ((orbitFiberShape D n q p.1).symm_apply_apply p.2)
  right_inv p := congrArg (Sigma.mk p.1) ((orbitFiberShape D n q p.1).apply_symm_apply p.2)
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun T =>
    continuous_sigmaMk.comp (orbitFiberShape D n q T).continuous
  continuous_invFun := continuous_sigma fun T =>
    continuous_const.prodMk (orbitFiberShape D n q T).symm.continuous

def orbitSigma :
    (Σ q : FlagOrbits D n, Σ T : OrbitFiber D n q, T.val.val.val.Interior) ≃ₜ
      (Σ S : AllowedFlag D n, S.val.val.Interior) where
  toFun p := ⟨p.2.1.val,p.2.2⟩
  invFun p := ⟨allowedOrbitClass D n p.1, ⟨⟨p.1,rfl⟩,p.2⟩⟩
  left_inv := by intro ⟨q,⟨⟨T,hT⟩,z⟩⟩; cases hT; rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_sigma
    intro q
    apply continuous_sigma
    intro T
    change Continuous (Sigma.mk (β := fun S : AllowedFlag D n => S.val.val.Interior) T.val)
    exact continuous_sigmaMk
  continuous_invFun := by
    apply continuous_sigma
    intro S
    let q := allowedOrbitClass D n S
    let T : OrbitFiber D n q := ⟨S,rfl⟩
    change Continuous (Sigma.mk (β := fun q : FlagOrbits D n =>
      Σ T : OrbitFiber D n q, T.val.val.val.Interior) q ∘
      Sigma.mk (β := fun T : OrbitFiber D n q => T.val.val.val.Interior) T)
    exact continuous_sigmaMk.comp continuous_sigmaMk

def translatedLayerOrbitHomeomorph :
    (Σ q : FlagOrbits D n, OrbitFiber D n q × (orbitFlag D n q).Interior) ≃ₜ (ofFace D).OpenLayer n := by
  let e : (Σ q : FlagOrbits D n, OrbitFiber D n q × (orbitFlag D n q).Interior) ≃
      (Σ q : FlagOrbits D n, Σ T : OrbitFiber D n q, T.val.val.val.Interior) :=
    Equiv.sigmaCongrRight fun q => (orbitFiberCells D n q).toEquiv
  have hh : (Σ q : FlagOrbits D n, OrbitFiber D n q × (orbitFlag D n q).Interior) ≃ₜ
      (Σ q : FlagOrbits D n, Σ T : OrbitFiber D n q, T.val.val.val.Interior) :=
    ⟨e, continuous_sigma fun q => continuous_sigmaMk.comp (orbitFiberCells D n q).continuous,
      continuous_sigma fun q => continuous_sigmaMk.comp (orbitFiberCells D n q).symm.continuous⟩
  exact hh.trans ((orbitSigma D n).trans (translatedLayerHomeomorph D n))

@[simp] theorem translatedLayerOrbitHomeomorph_val (q : FlagOrbits D n) (T : OrbitFiber D n q)
    (z : (orbitFlag D n q).Interior) :
    (translatedLayerOrbitHomeomorph D n ⟨q,(T,z)⟩).val.val =
      (orbitFlag D n q).orbitCellPoint (rawOrbit D n q T,z) := rfl

theorem translatedLayerOrbitHomeomorph_smul (g : G) (q : FlagOrbits D n)
    (T : OrbitFiber D n q) (z : (orbitFlag D n q).Interior) :
    translatedLayerOrbitHomeomorph D n ⟨q,(g • T,z)⟩ =
      g • translatedLayerOrbitHomeomorph D n ⟨q,(T,z)⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  rw [openLayer_val_smul, translatedLayerOrbitHomeomorph_val,
    translatedLayerOrbitHomeomorph_val, rawOrbit_smul]
  exact (orbitFlag D n q).orbitCellPoint_smul g (rawOrbit D n q T) z

def translatedLayerC0RingEquiv (𝕜 : Type*) [RCLike 𝕜] :
    C₀((ofFace D).OpenLayer n, 𝕜) ≃+*
      (∀ q : FlagOrbits D n, C₀(OrbitFiber D n q, C₀((orbitFlag D n q).Interior, 𝕜))) :=
  ((c0HomeomorphRingEquiv (translatedLayerOrbitHomeomorph D n)).trans c0FiniteSigmaRingEquiv).trans
    (RingEquiv.piCongrRight fun q : FlagOrbits D n =>
      c0DiscreteProductRingEquiv (I := OrbitFiber D n q) (X := (orbitFlag D n q).Interior) (B := 𝕜))

@[simp] theorem translatedLayerC0RingEquiv_apply (𝕜 : Type*) [RCLike 𝕜]
    (f : C₀((ofFace D).OpenLayer n, 𝕜)) (q : FlagOrbits D n) (T : OrbitFiber D n q)
    (z : (orbitFlag D n q).Interior) :
    translatedLayerC0RingEquiv D n 𝕜 f q T z = f (translatedLayerOrbitHomeomorph D n ⟨q,(T,z)⟩) := rfl

theorem translatedLayerC0RingEquiv_equivariant (𝕜 : Type*) [RCLike 𝕜] (g : G)
    (f : C₀((ofFace D).OpenLayer n, 𝕜)) (q : FlagOrbits D n) (T : OrbitFiber D n q)
    (z : (orbitFlag D n q).Interior) :
    translatedLayerC0RingEquiv D n 𝕜 (zeroAtInftyAction (𝕜 := 𝕜) g f) q T z =
      translatedLayerC0RingEquiv D n 𝕜 f q (g⁻¹ • T) z := by
  simp only [translatedLayerC0RingEquiv_apply, zeroAtInftyAction_apply,
    translatedLayerOrbitHomeomorph_smul]

def orbitLayerAction (𝕜 : Type*) [RCLike 𝕜] (q : FlagOrbits D n) :
    IsometricAction 𝕜 G C₀(OrbitFiber D n q, C₀((orbitFlag D n q).Interior, 𝕜)) :=
  inducedAction (orbitFiberBase D n q) (orbitFiberRep D n q) (orbitFiberRep_smul D n q)
    IsometricAction.trivial

theorem translatedLayerC0RingEquiv_induced (𝕜 : Type*) [RCLike 𝕜] (g : G)
    (f : C₀((ofFace D).OpenLayer n, 𝕜)) (q : FlagOrbits D n) :
    translatedLayerC0RingEquiv D n 𝕜 (zeroAtInftyAction (𝕜 := 𝕜) g f) q =
      orbitLayerAction D n 𝕜 q g (translatedLayerC0RingEquiv D n 𝕜 f q) := by
  ext T z
  rw [translatedLayerC0RingEquiv_equivariant]
  rfl

@[simp] theorem translatedLayerC0RingEquiv_star (𝕜 : Type*) [RCLike 𝕜]
    (f : C₀((ofFace D).OpenLayer n, 𝕜)) :
    translatedLayerC0RingEquiv D n 𝕜 (star f) = star (translatedLayerC0RingEquiv D n 𝕜 f) := by
  funext q
  ext T z
  rfl

@[simp] theorem translatedLayerC0RingEquiv_smul (𝕜 : Type*) [RCLike 𝕜]
    (a : 𝕜) (f : C₀((ofFace D).OpenLayer n, 𝕜)) :
    translatedLayerC0RingEquiv D n 𝕜 (a • f) = a • translatedLayerC0RingEquiv D n 𝕜 f := by
  funext q
  ext T z
  rfl

theorem translatedLayerC0RingEquiv_norm (𝕜 : Type*) [RCLike 𝕜] [Fintype (FlagOrbits D n)]
    (f : C₀((ofFace D).OpenLayer n, 𝕜)) : ‖translatedLayerC0RingEquiv D n 𝕜 f‖ = ‖f‖ := by
  let v := translatedLayerC0RingEquiv D n 𝕜 f
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
    intro q
    change ‖(v q).toBCF‖ ≤ ‖f‖
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro T
    change ‖(v q T).toBCF‖ ≤ ‖f‖
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro z
    exact f.toBCF.norm_coe_le_norm (translatedLayerOrbitHomeomorph D n ⟨q,(T,z)⟩)
  · change ‖f.toBCF‖ ≤ ‖v‖
    apply (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr
    intro x
    obtain ⟨⟨q,T,z⟩, rfl⟩ := (translatedLayerOrbitHomeomorph D n).surjective x
    change ‖v q T z‖ ≤ ‖v‖
    exact ((v q T).toBCF.norm_coe_le_norm z).trans
      (((v q).toBCF.norm_coe_le_norm T).trans (norm_le_pi_norm v q))

end Bost.Analytic.ProperPatch
