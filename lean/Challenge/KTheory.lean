import Challenge.IdempotentLoops

/-! # Topological K-theory of Banach algebras -/

/-! ### `Bost/TopK/Limit.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}
open Telescope

section

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A] (j : ℤ)

/-- The composite of the structure maps from level `a` to level `b`. -/
def transition (a : ℕ) : ∀ b, a ≤ b → (Stage 𝕜 A j a →+ Stage 𝕜 A j b) :=
  fun _ h => Nat.leRec (motive:=fun b _ => Stage 𝕜 A j a →+ Stage 𝕜 A j b)
    (AddMonoidHom.id _) (fun b _ f => (step 𝕜 A j b).comp f) h

theorem identity (a : ℕ) : transition 𝕜 A j a a le_rfl = AddMonoidHom.id _ := by
  unfold transition
  rw [Nat.leRec_self]

theorem successor (a b : ℕ) (h : a ≤ b) :
    transition 𝕜 A j a (b+1) (Nat.le.step h) =
      (step 𝕜 A j b).comp (transition 𝕜 A j a b h) := by
  unfold transition
  exact Nat.leRec_succ _ _ h

/-- The topological K-group of `A` in degree `j`. It is the direct limit of the homotopy groups of the
spaces of idempotent matrices over `A` along multiplication by the Bott class. -/
abbrev K := AddCommGroup.DirectLimit (Stage 𝕜 A j) (transition 𝕜 A j)

end

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NeZero (BottData.d 𝕜)]

def classOf {a : ℕ} (p : Family 𝕜 A j a) : K 𝕜 A j :=
  AddCommGroup.DirectLimit.of _ _ a (element p)

end Bost.TopK

end

/-! ### `Bost/TopK/Map.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}
variable {A D : Type*} [NormedRing A] [NormedRing D] [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D]
    (f : A →A[𝕜] D)
open Telescope

omit [BottData 𝕜] in
theorem onPad (p : Proj A ι) : onProj f (pad p) = pad (onProj f p) := by
  apply Subtype.ext
  change (onMatrix f (fromBlocks p.val 0 0 (base ι A))).submatrix (interleave ι ι) (interleave ι ι) = _
  rw [onBlocks,map_zero,onBase]
  rfl

theorem onStructure (v : Euclid (B 𝕜)) (p : Proj A ι) :
    onProj f (structureMap v p) = structureMap v (onProj f p) := by
  rw [structureMap,onPad,onBott]
  rfl

def onFamily {a : ℕ} (p : Family 𝕜 A j a) : Family 𝕜 D j a :=
  post (onProj f) (onProj_continuous f) (onProj_ref f) p

theorem onFamily_advance {a : ℕ} (p : Family 𝕜 A j a) :
    onFamily f (advance p) = advance (onFamily f p) :=
  GenLoop.ext _ _ fun x => onStructure f (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i)))

def onStage (j : ℤ) (a : ℕ) : Stage 𝕜 A j a →+ Stage 𝕜 D j a :=
  AddMonoidHom.mk' (fun p => Additive.ofMul
    (onPi _ (onProj f) (onProj_continuous f) (onProj_ref f) p.toMul))
    (fun p q => congrArg Additive.ofMul (Coeff.onPi_mul _ _ _ p.toMul q.toMul))

theorem onStage_element {a : ℕ} (p : Family 𝕜 A j a) :
    onStage f j a (element p) = element (onFamily f p) := rfl

variable [NeZero (BottData.d 𝕜)]

theorem onStage_step {a : ℕ} (x : Stage 𝕜 A j a) :
    onStage f j (a+1) (step 𝕜 A j a x) = step 𝕜 D j a (onStage f j a x) := by
  obtain ⟨p,rfl⟩ := represents x
  rw [step_element,onStage_element,onStage_element,step_element,onFamily_advance]

theorem onStage_transition (a b : ℕ) (h : a ≤ b) (x : Stage 𝕜 A j a) :
    onStage f j b (transition 𝕜 A j a b h x) =
      transition 𝕜 D j a b h (onStage f j a x) := by
  induction b,h using Nat.le_induction with
  | base => rw [identity,identity]; rfl
  | succ b h ih =>
    rw [successor _ _ _ a b h,successor _ _ _ a b h,AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply,onStage_step,ih]

/-- The homomorphism of K-groups induced by a continuous algebra homomorphism. -/
def map (j : ℤ) : K 𝕜 A j →+ K 𝕜 D j :=
  AddCommGroup.DirectLimit.map (onStage f j)
    (fun a b h => AddMonoidHom.ext (onStage_transition f a b h))

end Bost.TopK

end

/-! ### `Bost/TopK/Subgroup.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}
open Telescope Strict OrHom
variable {G H : Type*} [Group G] [Group H] {a : ℕ}

/-- Extension by zero along a group embedding as a continuous algebra map. -/
def extendGroup (𝕜 : Type) [RCLike 𝕜] (u : H →* G) (hu : Function.Injective u) :
    Ell1 H 𝕜 →A[𝕜] Ell1 G 𝕜 :=
  ⟨AlgHom.mk' (Ell1.mapDomain 𝕜 u hu) (Ell1.mapDomain_smul u hu),Ell1.continuous_mapDomain u hu⟩

/-- The inclusion of the ℓ¹ algebra of a subgroup. -/
def inclusion (𝕜 : Type) [RCLike 𝕜] (U : Subgroup G) : Ell1 U 𝕜 →A[𝕜] Ell1 G 𝕜 :=
  extendGroup 𝕜 U.subtype U.subtype_injective

end Bost.TopK

end

/-! ### `Bost/TopK/Forget.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Z : Type*} [TopologicalSpace Z] {j : ℤ}
open Strict OrHom Telescope
variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {a : ℕ}

/-- On each orbit, the map on coefficient spaces keeps the matrix intact. -/
def forget (x : Coend 𝕜 G X ι) : Proj (Ell1 G 𝕜) ι :=
  ⟨matrix (Strict.eval x),by
    obtain ⟨T,v,p,rfl⟩ := fromOrbit_surj x
    exact p.property.1⟩

omit [Nonempty X] in
theorem continuous_forget : Continuous (forget (𝕜:=𝕜) (G:=G) (X:=X) (ι:=ι)) := by
  apply Continuous.subtype_mk
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_sigma
  intro T
  exact (cont_matrix.comp continuous_snd).congr fun y => (map_matrix y.1.val y.1.property y.2).symm

omit [TopologicalSpace X] in
theorem forget_unit : forget (unitAt 𝕜 G X ι) = reference _ _ := rfl

omit [Nonempty X] [TopologicalSpace X] in
theorem forget_pad (x : Coend 𝕜 G X ι) :
    forget ((padR 𝕜 G ι ι).act x) = pad (forget x) := by
  obtain ⟨O,v,p,rfl⟩ := fromOrbit_surj x
  rfl

omit [Nonempty X] [TopologicalSpace X] in
theorem forget_bott (v : Euclid (B 𝕜)) (x : Coend 𝕜 G X ι) :
    forget ((beta G ι v).act x) = bott v (forget x) := by
  obtain ⟨O,w,p,rfl⟩ := fromOrbit_surj x
  apply Subtype.ext
  change Spec.conjugate 1 (Cyc.bottMat p.val.2 (coord 𝕜 v))
    (Cyc.bottMat (base ι (Ell1 G 𝕜)) (coord 𝕜 v)) = _
  rw [Spec.conjugate,one_smul]
  rfl

def image (p : CubeAt 𝕜 G X j a) : Family 𝕜 (Ell1 G 𝕜) j a :=
  post forget continuous_forget forget_unit p

theorem image_advance (p : CubeAt 𝕜 G X j a) :
    image (Telescope.advance p) = advance (image p) := by
  apply GenLoop.ext
  intro x
  let v := expand 1 (fun i : B 𝕜 => x (.inr i))
  let y := p (fun i => x (.inl i))
  exact (forget_pad ((beta G _ v).act y)).trans (congrArg pad (forget_bott v y))

end Bost.TopK

end
