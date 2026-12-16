import Bost.OrHom.Stabilizer

/-! # The homomorphism of stabilizer algebras induced by an orbit map -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

open Coeff Ell1
variable {O P : Orbit G} {b : O.T} {c : P.T}

namespace OrbitMap
variable (b : O.T) (t : Transport G c) (u : OrHom.Arrow G O.T P.T)

/-- The transporter from the basepoint of the target to the image of the
source basepoint gives the conjugated subgroup inclusion. -/
def embedding : Stab G b →* Stab G c where
  toFun h := ⟨(t.r (u.f b))⁻¹ * (h : G) * t.r (u.f b),by
    change _ • c = c
    rw [mul_smul,mul_smul,t.act,← u.eqv,show (h : G) • b = b from h.property,t.back]⟩
  map_one' := Subtype.ext (by change _ * (1 : G) * _ = 1; simp)
  map_mul' x y := Subtype.ext (by
    change _ * ((x : G) * (y : G)) * _ = (_ * (x : G) * _) * (_ * (y : G) * _)
    group)

theorem embedding_injective : Function.Injective (embedding b t u) := by
  intro x y h
  have h' := congrArg (fun k : Stab G c => (k : G)) h
  exact Subtype.ext (mul_left_cancel (mul_right_cancel (show
    (t.r (u.f b))⁻¹ * (x : G) * t.r (u.f b) =
    (t.r (u.f b))⁻¹ * (y : G) * t.r (u.f b) from h')))

def algebra (𝕜 : Type) [RCLike 𝕜] : Ell1 (Stab G b) 𝕜 →+* Ell1 (Stab G c) 𝕜 :=
  mapDomain 𝕜 (embedding b t u) (embedding_injective b t u)

omit [BottData 𝕜] in
theorem algebra_single (h : Stab G b) (z : 𝕜) :
    algebra b t u 𝕜 (single h z) = single (embedding b t u h) z :=
  mapDomain_single _ _ _ _

omit [BottData 𝕜] in
theorem algebra_apply (a : Ell1 (Stab G b) 𝕜) :
    t.down (u.f b) (u.f b) (inc b a) = algebra b t u 𝕜 a := by
  ext k
  let g := t.r (u.f b)
  change shift g⁻¹ g⁻¹ (inc b a) (k : G) =
    mapDomain 𝕜 (embedding b t u) (embedding_injective b t u) a k
  rw [shift_apply,inv_inv]
  by_cases h : k ∈ (embedding b t u).range
  · obtain ⟨x,rfl⟩ := h
    rw [mapDomain_apply]
    change inc b a (g * (g⁻¹ * (x : G) * g) * g⁻¹) = _
    rw [show g * (g⁻¹ * (x : G) * g) * g⁻¹ = (x : G) by group]
    exact mapDomain_apply _ _ _ _
  rw [mapDomain_apply_of_notMem _ _ _ h]
  by_contra hn
  let x : Stab G b := ⟨g * (k : G) * g⁻¹,(inc_ctrl a _ hn).symm⟩
  apply h
  refine ⟨x,Subtype.ext ?_⟩
  change g⁻¹ * (g * (k : G) * g⁻¹) * g = (k : G)
  group

variable {b} (s : Transport G b)

def loop (p : Loops 𝕜 (Stab G b) Pt ι N) : Loops 𝕜 (Stab G c) Pt ι N :=
  t.shrink (readOrbit c (u.loop (insertOrbit (s.spread p))))

omit [Fintype N] in
theorem loop_matrix (p : Loops 𝕜 (Stab G b) Pt ι N) (x : N → I) :
    (loop t u s p x).val.2 = (algebra b t u 𝕜).mapMatrix (p x).val.2 := by
  apply Matrix.ext
  intro i k
  change t.down (u.f b) (u.f b) (s.up b b ((p x).val.2 i k)) =
    algebra b t u 𝕜 ((p x).val.2 i k)
  rw [s.up_root,algebra_apply]

def induced (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    StablePi 𝕜 (Stab G b) Pt j →+ StablePi 𝕜 (Stab G c) Pt j :=
  (orbitEquiv t 𝕜 j).toAddMonoidHom.comp
    ((u.map 𝕜 j).comp (orbitEquiv s 𝕜 j).symm.toAddMonoidHom)

theorem induced_level (a : ℕ) (p : Loops 𝕜 (Stab G b) Pt ι (axis 𝕜 j (a+1))) :
    induced t u s 𝕜 j (incl (a+1) (Stage.ofLoop p).cls) =
      incl (a+1) (Stage.ofLoop (loop t u s p)).cls := by
  change (isotropyCone t 𝕜 j).lift (u.map 𝕜 j
    (orbitInclusion s 𝕜 j (incl (a+1) (includePi (mark p))))) = _
  rw [orbitInclusion_level,s.sectionPi_mark,insert_cls,Arrow.map_loop,isotropy_level,
    read_cls,t.projectPi_cls]
  rfl

theorem formula (a : ℕ) (p : Loops 𝕜 (Stab G b) Pt ι (axis 𝕜 j (a+1))) :
    ∃ q : Loops 𝕜 (Stab G c) Pt ι (axis 𝕜 j (a+1)),
      (∀ x, (q x).val.2 = (algebra b t u 𝕜).mapMatrix (p x).val.2) ∧
      orbitEquiv t 𝕜 j (u.map 𝕜 j ((orbitEquiv s 𝕜 j).symm (incl (a+1) (Stage.ofLoop p).cls))) =
        incl (a+1) (Stage.ofLoop q).cls :=
  ⟨loop t u s p,loop_matrix t u s p,induced_level t u s a p⟩

end OrbitMap

end Bost.OrHom
