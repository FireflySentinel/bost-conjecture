import Bost.TopK.Limit
import Bost.Telescope.Natural

/-! # Forgetting the labels of transport groupoid idempotents -/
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

/-- Remove the unique possible labels on the one-point space. -/
def unlabel : Idems 𝕜 G Pt ι ≃ₜ Proj (Ell1 G 𝕜) ι where
  toFun p := ⟨p.val.2,p.property.1⟩
  invFun p := ⟨(fun _ => default,p.val),p.property,fun _ _ _ _ => rfl⟩
  left_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.snd.subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

def point : Coend 𝕜 G Pt ι ≃ₜ Proj (Ell1 G 𝕜) ι := pointEquiv.trans unlabel

/-- On each orbit, the map on coefficient spaces keeps the matrix intact. -/
def forget (x : Coend 𝕜 G X ι) : Proj (Ell1 G 𝕜) ι :=
  ⟨matrix (Strict.eval x),by
    obtain ⟨T,v,p,rfl⟩ := fromOrbit_surj x
    exact p.property.1⟩

omit [BottData 𝕜] [Nonempty X] [TopologicalSpace X] in
theorem forget_cell {O : Orbit G} (v : Weight O X) (p : Reduced 𝕜 G O.T ι) :
    (forget (cell v p)).val = matrix p := map_matrix v.val v.property p

omit [Nonempty X] [BottData 𝕜] [TopologicalSpace X] in
theorem forget_to_point (x : Coend 𝕜 G X ι) :
    point (induce (fun _ => (default : Pt)) (fun _ _ => rfl) x) = forget x := by
  obtain ⟨O,v,p,rfl⟩ := fromOrbit_surj x
  rfl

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
