module

public import Bost.KK.Fiber.PreHilbert
public import Bost.KK.Graded.Correspondence
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCorrespondence

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCorrespondence β γ)
  (M : HilbertModule 𝕜 B)

abbrev rawTensor := TensorProduct 𝕜 M.V c.E.hilbert.V

def rawInternalTmul (x : M.V) (y : c.E.hilbert.V) : c.rawTensor M := TensorProduct.tmul 𝕜 x y

def rawInternalPairingOn (x : M.V) (y : c.E.hilbert.V) : c.rawTensor M →ₗ[𝕜] C := by
  let f : M.V →ₗ[𝕜] c.E.hilbert.V →ₗ[𝕜] C :=
    { toFun := fun x' => (c.E.hilbert.innerLinear y).comp (c.representation (M.inner x x')).toLinearMap
      map_add' x' x'' := by
        ext y'
        change c.E.hilbert.inner y (c.representation (M.inner x (x' + x'')) y') = _
        rw [M.inner_add, map_add]
        exact c.E.hilbert.inner_add y _ _
      map_smul' r x' := by
        ext y'
        change c.E.hilbert.inner y (c.representation (M.inner x (r • x')) y') = _
        rw [M.inner_smul, map_smul]
        exact c.E.hilbert.inner_smul r y _ }
  exact TensorProduct.lift f

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
@[simp] theorem rawInternalPairingOn_tmul (x x' : M.V) (y y' : c.E.hilbert.V) :
    c.rawInternalPairingOn M x y (c.rawInternalTmul M x' y') =
      c.E.hilbert.inner y (c.representation (M.inner x x') y') := rfl

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem rawInternalPairingOn_star (x x' : M.V) (y y' : c.E.hilbert.V) :
    star (c.rawInternalPairingOn M x y (c.rawInternalTmul M x' y')) =
      c.rawInternalPairingOn M x' y' (c.rawInternalTmul M x y) := by
  rw [rawInternalPairingOn_tmul, rawInternalPairingOn_tmul, c.E.hilbert.inner_star,
    c.representation_star (M.inner x x'), M.inner_star]

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem rawInternalPairingOn_add_module (x x' : M.V) (y : c.E.hilbert.V) :
    c.rawInternalPairingOn M (x + x') y =
      c.rawInternalPairingOn M x y + c.rawInternalPairingOn M x' y := by
  apply TensorProduct.ext'
  intro z w
  change c.E.hilbert.inner y (c.representation (M.inner (x + x') z) w) =
    c.E.hilbert.inner y (c.representation (M.inner x z) w) +
      c.E.hilbert.inner y (c.representation (M.inner x' z) w)
  rw [M.inner_add_left, map_add]
  exact c.E.hilbert.inner_add y _ _

omit [StarModule 𝕜 C] in
theorem rawInternalPairingOn_smul_module (r : 𝕜) (x : M.V) (y : c.E.hilbert.V) :
    c.rawInternalPairingOn M (r • x) y = star r • c.rawInternalPairingOn M x y := by
  apply TensorProduct.ext'
  intro z w
  change c.E.hilbert.inner y (c.representation (M.inner (r • x) z) w) =
    star r • c.E.hilbert.inner y (c.representation (M.inner x z) w)
  rw [M.inner_smul_left, map_smul]
  exact c.E.hilbert.inner_smul (star r) y _

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem rawInternalPairingOn_add_cycle (x : M.V) (y y' : c.E.hilbert.V) :
    c.rawInternalPairingOn M x (y + y') =
      c.rawInternalPairingOn M x y + c.rawInternalPairingOn M x y' := by
  apply TensorProduct.ext'
  intro z w
  exact c.E.hilbert.inner_add_left y y' (c.representation (M.inner x z) w)

omit [StarModule 𝕜 B] in
theorem rawInternalPairingOn_smul_cycle (r : 𝕜) (x : M.V) (y : c.E.hilbert.V) :
    c.rawInternalPairingOn M x (r • y) = star r • c.rawInternalPairingOn M x y := by
  apply TensorProduct.ext'
  intro z w
  exact c.E.hilbert.inner_smul_left r y (c.representation (M.inner x z) w)

def rawConjugatePairing (q : c.rawTensor M) : c.rawTensor M →ₗ[𝕜] C := by
  let f : M.V →ₗ[𝕜] c.E.hilbert.V →ₗ[𝕜] C :=
    { toFun := fun x =>
        { toFun := fun y => star (c.rawInternalPairingOn M x y q)
          map_add' y y' := by
            simp only [c.rawInternalPairingOn_add_cycle M, LinearMap.add_apply, star_add]
          map_smul' r y := by
            simp only [c.rawInternalPairingOn_smul_cycle M, LinearMap.smul_apply, star_smul,
              star_star, RingHom.id_apply] }
      map_add' x x' := by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, c.rawInternalPairingOn_add_module M,
          LinearMap.add_apply, star_add]
      map_smul' r x := by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, c.rawInternalPairingOn_smul_module M,
          LinearMap.smul_apply, star_smul, star_star, RingHom.id_apply] }
  exact TensorProduct.lift f

def rawInternalPairing (p q : c.rawTensor M) : C :=
  star (c.rawConjugatePairing M q p)

@[simp] theorem rawInternalPairing_tmul_left (x : M.V) (y : c.E.hilbert.V)
    (q : c.rawTensor M) :
    c.rawInternalPairing M (c.rawInternalTmul M x y) q = c.rawInternalPairingOn M x y q :=
  star_star _

theorem rawInternalPairing_add_left (p p' q : c.rawTensor M) :
    c.rawInternalPairing M (p + p') q =
      c.rawInternalPairing M p q + c.rawInternalPairing M p' q := by
  unfold rawInternalPairing
  rw [map_add, star_add]

theorem rawInternalPairing_smul_left (r : 𝕜) (p q : c.rawTensor M) :
    c.rawInternalPairing M (r • p) q = star r • c.rawInternalPairing M p q := by
  unfold rawInternalPairing
  rw [map_smul, star_smul]

theorem rawInternalPairing_add_right (p q q' : c.rawTensor M) :
    c.rawInternalPairing M p (q + q') =
      c.rawInternalPairing M p q + c.rawInternalPairing M p q' := by
  have h : c.rawConjugatePairing M (q + q') =
      c.rawConjugatePairing M q + c.rawConjugatePairing M q' := by
    apply TensorProduct.ext'
    intro x y
    change star (c.rawInternalPairingOn M x y (q + q')) =
      star (c.rawInternalPairingOn M x y q) + star (c.rawInternalPairingOn M x y q')
    rw [map_add, star_add]
  unfold rawInternalPairing
  rw [h, LinearMap.add_apply, star_add]

theorem rawInternalPairing_star (p q : c.rawTensor M) :
    star (c.rawInternalPairing M p q) = c.rawInternalPairing M q p := by
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    induction q using TensorProduct.inductionOn with
    | tmul x' y' =>
      change star (c.rawInternalPairing M (c.rawInternalTmul M x y)
        (c.rawInternalTmul M x' y')) =
        c.rawInternalPairing M (c.rawInternalTmul M x' y') (c.rawInternalTmul M x y)
      rw [rawInternalPairing_tmul_left, rawInternalPairing_tmul_left]
      exact c.rawInternalPairingOn_star M x x' y y'
    | add a b ha hb =>
      rw [c.rawInternalPairing_add_right, c.rawInternalPairing_add_left, star_add, ha, hb]
  | add a b ha hb =>
    rw [c.rawInternalPairing_add_left, c.rawInternalPairing_add_right, star_add, ha, hb]

theorem rawInternalPairing_smul_right (r : 𝕜) (p q : c.rawTensor M) :
    c.rawInternalPairing M p (r • q) = r • c.rawInternalPairing M p q := by
  rw [← c.rawInternalPairing_star M (r • q) p, c.rawInternalPairing_smul_left,
    star_smul, star_star, c.rawInternalPairing_star]

def rawInternalRight (b : C) : c.rawTensor M →ₗ[𝕜] c.rawTensor M :=
  TensorProduct.map (LinearMap.id) (c.E.hilbert.right b).toLinearMap

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
@[simp] theorem rawInternalRight_tmul (b : C) (x : M.V) (y : c.E.hilbert.V) :
    c.rawInternalRight M b (c.rawInternalTmul M x y) =
      c.rawInternalTmul M x (c.E.hilbert.right b y) := rfl

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem rawInternalRight_mul (b d : C) :
    c.rawInternalRight M (b * d) = (c.rawInternalRight M d).comp (c.rawInternalRight M b) := by
  apply TensorProduct.ext'
  intro x y
  change c.rawInternalTmul M x (c.E.hilbert.right (b * d) y) =
    c.rawInternalTmul M x (c.E.hilbert.right d (c.E.hilbert.right b y))
  rw [c.E.hilbert.right_mul]

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem rawInternalRight_add (b d : C) :
    c.rawInternalRight M (b + d) = c.rawInternalRight M b + c.rawInternalRight M d := by
  apply TensorProduct.ext'
  intro x y
  change TensorProduct.tmul 𝕜 x (c.E.hilbert.right (b + d) y) =
    TensorProduct.tmul 𝕜 x (c.E.hilbert.right b y) +
      TensorProduct.tmul 𝕜 x (c.E.hilbert.right d y)
  rw [show c.E.hilbert.right (b + d) y = c.E.hilbert.right b y + c.E.hilbert.right d y from
    DFunLike.congr_fun (map_add c.E.hilbert.right b d) y, TensorProduct.tmul_add]

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem rawInternalRight_smul (r : 𝕜) (b : C) :
    c.rawInternalRight M (r • b) = r • c.rawInternalRight M b := by
  apply TensorProduct.ext'
  intro x y
  change TensorProduct.tmul 𝕜 x (c.E.hilbert.right (r • b) y) =
    r • TensorProduct.tmul 𝕜 x (c.E.hilbert.right b y)
  rw [show c.E.hilbert.right (r • b) y = r • c.E.hilbert.right b y from
    DFunLike.congr_fun (map_smul c.E.hilbert.right r b) y, TensorProduct.tmul_smul]

theorem rawInternalPairing_right (p q : c.rawTensor M) (b : C) :
    c.rawInternalPairing M p (c.rawInternalRight M b q) = c.rawInternalPairing M p q * b := by
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    induction q using TensorProduct.inductionOn with
    | tmul x' y' =>
      change c.rawInternalPairing M (c.rawInternalTmul M x y)
        (c.rawInternalRight M b (c.rawInternalTmul M x' y')) =
        c.rawInternalPairing M (c.rawInternalTmul M x y) (c.rawInternalTmul M x' y') * b
      rw [rawInternalRight_tmul, rawInternalPairing_tmul_left, rawInternalPairing_tmul_left,
        rawInternalPairingOn_tmul, rawInternalPairingOn_tmul, (c.representation_star _).rightLinear,
        c.E.hilbert.inner_right]
    | add a d ha hd =>
      rw [map_add, c.rawInternalPairing_add_right, c.rawInternalPairing_add_right, add_mul, ha, hd]
  | add a d ha hd =>
    rw [c.rawInternalPairing_add_left, c.rawInternalPairing_add_left, add_mul, ha, hd]

end Bost.Analytic.KasparovCorrespondence
