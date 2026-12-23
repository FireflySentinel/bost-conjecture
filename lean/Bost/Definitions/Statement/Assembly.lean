module

public import Definitions.Analytic.IdempotentKZero
public import Definitions.KK.Descent.PushWitness
public import Definitions.KK.Relations
public import Definitions.Statement.Cocompact

@[expose] public section

noncomputable section

open scoped Classical Pointwise ZeroAtInfty Topology

open Set Filter MeasureTheory MeasureTheory.Measure WithLp Bost.TopK Bost.Spec

namespace Bost.Statement

universe u v w

section EG

variable (G : Type v) [Group G] [TopologicalSpace G]

def IsEGModel (X : Type u) [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [SecondCountableTopology Z] [MulAction G Z] [ContinuousSMul G Z] [ProperSMul G Z],
    (∃ f : C(Z, X), ∀ (g : G) (z : Z), f (g • z) = g • f z) ∧
    ∀ f f' : C(Z, X), (∀ (g : G) (z : Z), f (g • z) = g • f z) →
      (∀ (g : G) (z : Z), f' (g • z) = g • f' z) →
      ∃ H : ContinuousMap.Homotopy f f', ∀ (t : unitInterval) (g : G) (z : Z),
        H (t, g • z) = g • H (t, z)

def EGModelExists : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : MulAction G X), ContinuousSMul G X ∧
    ProperSMul G X ∧ T2Space X ∧ LocallyCompactSpace X ∧ SecondCountableTopology X ∧
    IsEGModel G X

end EG

section Bundles

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

def functionAlgebra (𝕜 : Type) [RCLike 𝕜] (Y : CocompactSubspace G X) : GAlgebra.{u} 𝕜 G where
  carrier := C₀(Y, 𝕜)
  action := Analytic.zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)

def GAlgebra.susp (A : GAlgebra.{u} 𝕜 G) (m : ℕ) : GAlgebra.{u} 𝕜 G where
  carrier := Susp m A.carrier
  action := suspensionAction A.action m

def restrictHom {Y Y' : CocompactSubspace G X} (h : Y ≤ Y') : C₀(Y', 𝕜) →⋆ₙₐ[𝕜] C₀(Y, 𝕜) where
  toFun f := f.comp (CocompactSubspace.restrict h)
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

end Bundles

section Ktop

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

instance functionAlgebra_stronglyContinuous (Y : CocompactSubspace G X) :
    (functionAlgebra 𝕜 Y).action.StronglyContinuous :=
  (inferInstance : (Analytic.zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)).StronglyContinuous)

def restrictCycle {Y Y' : CocompactSubspace G X} (h : Y ≤ Y') {C : GAlgebra.{u} 𝕜 G}
    (x : GAlgebra.Cycle.{u, v, w} (functionAlgebra 𝕜 Y) C) :
    GAlgebra.Cycle.{u, v, w} (functionAlgebra 𝕜 Y') C where
  toKasparovCycle := x.toKasparovCycle.pullback (restrictHom h)
    (fun f => (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun _ =>
      f.toBCF.norm_coe_le_norm _)
    (fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  continuous_domain := functionAlgebra_stronglyContinuous Y'
  continuous_codomain := x.continuous_codomain
  continuous_module := x.continuous_module
  continuous_equivariance_defect a := x.continuous_equivariance_defect (restrictHom h a)

variable (𝕜) (X)

def KtopPre (C : GAlgebra.{u} 𝕜 G) : Type _ :=
  Σ Y : CocompactSubspace G X, GAlgebra.KK.{u, v, w} (functionAlgebra 𝕜 Y) C

def KtopRel (C : GAlgebra.{u} 𝕜 G) (p q : KtopPre.{u, v, w} 𝕜 X C) : Prop :=
  ∃ h : p.1 ≤ q.1, ∃ x : GAlgebra.Cycle.{u, v, w} (functionAlgebra 𝕜 p.1) C,
    p.2 = Quotient.mk _ x ∧ q.2 = Quotient.mk _ (restrictCycle h x)

def degreeDim [BottData 𝕜] (j : ℤ) : ℕ := (j + (bdim 𝕜 : ℤ) * |j|).toNat

def Ktop [BottData 𝕜] (A : GAlgebra.{u} 𝕜 G) (j : ℤ) : Type _ :=
  Quot (KtopRel.{u, v, w} 𝕜 X (A.susp (degreeDim 𝕜 j)))

def Ktop.mk [BottData 𝕜] (A : GAlgebra.{u} 𝕜 G) (j : ℤ) (Y : CocompactSubspace G X)
    (x : GAlgebra.Cycle.{u, v, w} (functionAlgebra 𝕜 Y) (A.susp (degreeDim 𝕜 j))) :
    Ktop.{u, v, w} 𝕜 X A j :=
  Quot.mk _ ⟨Y, Quotient.mk _ x⟩

end Ktop

section Cubes

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]

def axisJoin (j : ℤ) (t : Fin (degreeDim 𝕜 j) → unitInterval) :
    (a : ℕ) → (axis 𝕜 0 a → unitInterval) → (axis 𝕜 j a → unitInterval)
  | 0, _ => t
  | a + 1, s => Sum.elim (axisJoin j t a (s ∘ Sum.inl)) (s ∘ Sum.inr)

variable {𝕜}

def evalAt {m : ℕ} {A : Type*} [NonUnitalNormedRing A] (t : Fin m → unitInterval)
    (f : Susp m A) : A :=
  if h : t ∈ openCube m then f ⟨t, h⟩ else 0

variable {G : Type v} [Group G] {B : Type u} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [ContinuousStar B]

def evalHom {m : ℕ} (t : Fin m → unitInterval) : Susp m B →⋆ₙₐ[𝕜] B where
  toFun := evalAt t
  map_smul' c f := by unfold evalAt; split_ifs <;> simp
  map_zero' := by unfold evalAt; split_ifs <;> simp
  map_add' f g := by unfold evalAt; split_ifs <;> simp
  map_mul' f g := by unfold evalAt; split_ifs <;> simp
  map_star' f := by unfold evalAt; split_ifs <;> simp

end Cubes

section Uncurry

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

def evalCrossed (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] {m : ℕ} {A B : GAlgebra.{u} 𝕜 G}
    [A.action.StronglyContinuous] [(B.susp m).action.StronglyContinuous]
    (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
    (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b)) (t : Fin m → unitInterval) :
    GAlgebra.Crossed μ (B.susp m) →ₙₐ[𝕜] GAlgebra.Crossed μ A :=
  LocallyCompact.HaarCrossedProduct.mapCoefficients
    (ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom
    (AddMonoidHomClass.continuous_of_bound (ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom 1
      fun f => by
        rw [one_mul]
        apply (hι (evalHom (𝕜 := 𝕜) t f)).trans
        change ‖evalAt t f‖ ≤ ‖f‖
        unfold evalAt
        split_ifs
        · exact f.toBCF.norm_coe_le_norm _
        · simp)
    (fun g f => by
      change ι (evalAt t (suspensionAction B.action m g f)) = A.action g (ι (evalAt t f))
      unfold evalAt
      split_ifs
      · exact he g _
      · simp)

def IsUncurryingBy {P Q : Type*} [NonUnitalNormedRing P] [NormedSpace 𝕜 P]
    [IsScalarTower 𝕜 P P] [SMulCommClass 𝕜 P P] [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] {j : ℤ}
    (ev : (Fin (degreeDim 𝕜 j) → unitInterval) → P →ₙₐ[𝕜] Q) {a r : ℕ}
    (p : Cubes (Analytic.BanachUnitization 𝕜 P) (Fin r) (axis 𝕜 0 (a + 1)))
    (q : Cubes (Analytic.BanachUnitization 𝕜 Q) (Fin r) (axis 𝕜 j (a + 1))) : Prop :=
  ∀ (t : Fin (degreeDim 𝕜 j) → unitInterval) (s : axis 𝕜 0 (a + 1) → unitInterval),
    (q (axisJoin 𝕜 j t (a + 1) s)).val = (p s).val.map (Analytic.unitizedComparison (ev t))

def IsUncurrying (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] {j : ℤ} {A B : GAlgebra.{u} 𝕜 G}
    [A.action.StronglyContinuous] [(B.susp (degreeDim 𝕜 j)).action.StronglyContinuous]
    (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
    (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b)) {a r : ℕ}
    (p : Cubes (Analytic.BanachUnitization 𝕜 (GAlgebra.Crossed μ (B.susp (degreeDim 𝕜 j))))
      (Fin r) (axis 𝕜 0 (a + 1)))
    (q : Cubes (Analytic.BanachUnitization 𝕜 (GAlgebra.Crossed μ A)) (Fin r) (axis 𝕜 j (a + 1))) :
    Prop :=
  IsUncurryingBy (evalCrossed μ ι hι he) p q

end Uncurry

section Cutoff

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

def IsCutoffProjection (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (Y : CocompactSubspace G X) (e : GAlgebra.Crossed μ (functionAlgebra 𝕜 Y)) : Prop :=
  e * e = e ∧ ∃ c : C(Y, ℝ), HasCompactSupport c ∧ (∀ y, 0 ≤ c y) ∧
    (∀ y, ∫ g, c (g⁻¹ • y) ∂μ = 1) ∧
    ∀ᵐ g ∂μ, ∀ y, DFunLike.coe (F := C₀(Y, 𝕜)) (e g) y =
      ((((modularCharacter g⁻¹ : NNReal) : ℝ) ^ (-(1 / 2) : ℝ) *
        Real.sqrt (c y * c (g⁻¹ • y)) : ℝ) : 𝕜)

end Cutoff

section SuspHom

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]

def suspHom {B A : GAlgebra.{u} 𝕜 G} (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
    (m : ℕ) : Susp m B.carrier →⋆ₙₐ[𝕜] Susp m A.carrier where
  toFun f := ⟨⟨fun x => ι (f x),
      (AddMonoidHomClass.continuous_of_bound ι 1 fun b => by rw [one_mul]; exact hι b).comp
        f.continuous⟩,
    (show Tendsto (fun b : B.carrier => ι b) (𝓝 0) (𝓝 0) by
      simpa only [map_zero] using
        (AddMonoidHomClass.continuous_of_bound ι 1 fun b => by
          rw [one_mul]; exact hι b).tendsto (0 : B.carrier)).comp f.zero_at_infty'⟩
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun x => map_smul ι c (f x)
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero ι
  map_add' f h := ZeroAtInftyContinuousMap.ext fun x => map_add ι (f x) (h x)
  map_mul' f h := ZeroAtInftyContinuousMap.ext fun x => map_mul ι (f x) (h x)
  map_star' f := ZeroAtInftyContinuousMap.ext fun x => map_star ι (f x)

end SuspHom

section Descent

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable (𝕜) in
abbrev Descent (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] : Type _ :=
  ∀ (B C : GAlgebra.{u} 𝕜 G) [B.action.StronglyContinuous] [C.action.StronglyContinuous],
    GAlgebra.KK.{u, v, u} B C →
      Analytic.NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ B) 0 →+
        Analytic.NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ C) 0

def crossedComparison (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (B C : GAlgebra.{u} 𝕜 G) [B.action.StronglyContinuous] [C.action.StronglyContinuous]
    (φ : B.carrier →⋆ₙₐ[𝕜] C.carrier) (hφ : Continuous φ.toNonUnitalAlgHom)
    (he : ∀ (g : G) b, φ.toNonUnitalAlgHom (B.action g b) = C.action g (φ.toNonUnitalAlgHom b))
    (hc : Continuous (LocallyCompact.HaarCrossedProduct.mapCoefficients (μ := μ)
      φ.toNonUnitalAlgHom hφ he)) :
    Analytic.NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ B) 0 →+
      Analytic.NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ C) 0 :=
  Analytic.nonUnitalKComparisonMap.{max u v, max u v} (𝕜 := 𝕜) (E := GAlgebra.Crossed μ B) (R := GAlgebra.Crossed μ C)
    (LocallyCompact.HaarCrossedProduct.mapCoefficients (μ := μ) φ.toNonUnitalAlgHom hφ he) hc 0

def IsDescent (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (F : Descent.{u,v} 𝕜 μ) : Prop :=
  (∀ (B C : GAlgebra.{u} 𝕜 G) [B.action.StronglyContinuous] [C.action.StronglyContinuous],
    B.Admissible → C.Admissible →
    ∀ (φ : B.carrier →⋆ₙₐ[𝕜] C.carrier) (hφ : Continuous φ.toNonUnitalAlgHom)
      (he : ∀ (g : G) b, φ.toNonUnitalAlgHom (B.action g b) = C.action g (φ.toNonUnitalAlgHom b))
      (hc : Continuous (LocallyCompact.HaarCrossedProduct.mapCoefficients (μ := μ)
        φ.toNonUnitalAlgHom hφ he))
      (c : GAlgebra.Cycle.{u, v, u} B C),
      Analytic.KasparovCycle.IsHomomorphismCycle φ c.toKasparovCycle →
      F B C (Quotient.mk _ c) = crossedComparison μ B C φ hφ he hc) ∧
  ∀ (B C D : GAlgebra.{u} 𝕜 G) [B.action.StronglyContinuous] [C.action.StronglyContinuous]
    [D.action.StronglyContinuous], B.Admissible → C.Admissible → D.Admissible →
    ∀ (x : GAlgebra.Cycle.{u, v, u} B C) (y : GAlgebra.Cycle.{u, v, u} C D)
      (z : GAlgebra.Cycle.{u, v, u} B D),
      Analytic.KasparovCycle.IsKasparovProduct x.toKasparovCycle y.toKasparovCycle
        z.toKasparovCycle →
      F B D (Quotient.mk _ z) = (F C D (Quotient.mk _ y)).comp (F B C (Quotient.mk _ x))

variable [NeZero (BottData.c 𝕜)] [LocallyCompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

def cutoffImage (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (F : Descent.{u,v} 𝕜 μ)
    (Y : CocompactSubspace G X) (C : GAlgebra.{u} 𝕜 G) [C.action.StronglyContinuous]
    (x : GAlgebra.KK.{u, v, u} (functionAlgebra 𝕜 Y) C) (e : GAlgebra.Crossed μ (functionAlgebra 𝕜 Y))
    (he : IsCutoffProjection μ Y e) : Analytic.NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ C) 0 :=
  F (functionAlgebra 𝕜 Y) C x (Analytic.idealIdempotentKZero.{max u v} (𝕜 := 𝕜) e he.1)

def AssemblyRel (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (A : GAlgebra.{u} 𝕜 G)
    [A.action.StronglyContinuous] (j : ℤ) (F : Descent.{u,v} 𝕜 μ) (Y : CocompactSubspace G X)
    (x : GAlgebra.Cycle.{u, v, u} (functionAlgebra 𝕜 Y) (A.susp (degreeDim 𝕜 j)))
    (B : GAlgebra.{u} 𝕜 G) (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
    (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b))
    [(B.susp (degreeDim 𝕜 j)).action.StronglyContinuous] (a r : ℕ)
    (p : Cubes (Analytic.BanachUnitization 𝕜 (GAlgebra.Crossed μ (B.susp (degreeDim 𝕜 j))))
      (Fin r) (axis 𝕜 0 (a + 1)))
    (q : Cubes (Analytic.BanachUnitization 𝕜 (GAlgebra.Crossed μ A)) (Fin r) (axis 𝕜 j (a + 1))) :
    Prop :=
  (∃ (xB : GAlgebra.Cycle.{u, v, u} (functionAlgebra 𝕜 Y) (B.susp (degreeDim 𝕜 j)))
    (xA : GAlgebra.Cycle.{u, v, u} (functionAlgebra 𝕜 Y) (A.susp (degreeDim 𝕜 j)))
    (e : GAlgebra.Crossed μ (functionAlgebra 𝕜 Y)) (he' : IsCutoffProjection μ Y e),
    Nonempty (Analytic.KasparovCycle.PushWitness xB.toKasparovCycle
      (suspHom ι hι (degreeDim 𝕜 j)) xA.toKasparovCycle) ∧
    (Quotient.mk _ xA : GAlgebra.KK.{u, v, u} (functionAlgebra 𝕜 Y)
      (A.susp (degreeDim 𝕜 j))) = Quotient.mk _ x ∧
    (cutoffImage μ F Y (B.susp (degreeDim 𝕜 j)) (Quotient.mk _ xB) e he').val =
      classAt.{max u v} (𝕜 := 𝕜) (j := 0) a p) ∧
  IsUncurrying μ ι hι he p q

def IsAssembly (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (A : GAlgebra.{u} 𝕜 G)
    [A.action.StronglyContinuous] (j : ℤ) (F : Descent.{u,v} 𝕜 μ)
    (m : Ktop.{u, v, u} 𝕜 X A j → Analytic.NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j) : Prop :=
  ∀ (Y : CocompactSubspace G X) (x : GAlgebra.Cycle.{u, v, u} (functionAlgebra 𝕜 Y)
      (A.susp (degreeDim 𝕜 j))),
    (∃ (B : GAlgebra.{u} 𝕜 G), B.Admissible ∧
      ∃ (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
        (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b))
        (_ : (B.susp (degreeDim 𝕜 j)).action.StronglyContinuous) (a r : ℕ) (p : _) (q : _),
        AssemblyRel μ A j F Y x B ι hι he a r p q) ∧
    ∀ (B : GAlgebra.{u} 𝕜 G), B.Admissible →
      ∀ (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
        (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b))
        [(B.susp (degreeDim 𝕜 j)).action.StronglyContinuous] (a r : ℕ) (p) (q),
        AssemblyRel μ A j F Y x B ι hι he a r p q → (m (Ktop.mk 𝕜 X A j Y x)).val = classAt.{max u v} (𝕜 := 𝕜) (j := j) a q

end Descent

end Bost.Statement
