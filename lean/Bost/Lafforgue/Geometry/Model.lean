module

public import Bost.Lafforgue.Geometry.Geod
public import Bost.Lafforgue.Geometry.SymGroup
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Constructions

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.SymGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SymGroup ι)

def InG (X : Matrix ι ι ℝ) : Prop := ∃ g ∈ S.G, (g : Matrix ι ι ℝ) = X

variable {S}

theorem InG.mul {X Y : Matrix ι ι ℝ} (hX : S.InG X) (hY : S.InG Y) : S.InG (X * Y) := by
  obtain ⟨g, hg, rfl⟩ := hX
  obtain ⟨h, hh, rfl⟩ := hY
  exact ⟨g * h, S.G.mul_mem hg hh, Units.val_mul g h⟩

theorem InG.transpose {X : Matrix ι ι ℝ} (hX : S.InG X) : S.InG Xᵀ := by
  obtain ⟨g, hg, rfl⟩ := hX
  obtain ⟨h, hh, e⟩ := S.transpose_mem g hg
  exact ⟨h, hh, e⟩

theorem InG.isUnit {X : Matrix ι ι ℝ} (hX : S.InG X) : IsUnit X := by
  obtain ⟨g, -, rfl⟩ := hX
  exact g.isUnit

theorem inG_one : S.InG 1 := ⟨1, S.G.one_mem, rfl⟩

theorem inG_coe (g : ↥S.G) : S.InG ((g : GL ι ℝ) : Matrix ι ι ℝ) := ⟨g, g.2, rfl⟩

variable (S)

def pSet : Set (Matrix ι ι ℝ) := {A | Aᵀ = A ∧ S.InG (exp A)}

variable {S}

theorem smul_mem_pSet {A : Matrix ι ι ℝ} (hA : A ∈ S.pSet) (t : ℝ) : t • A ∈ S.pSet :=
  ⟨smul_symm hA.1 t, S.exp_smul_mem A hA.1 hA.2 t⟩

theorem neg_mem_pSet {A : Matrix ι ι ℝ} (hA : A ∈ S.pSet) : -A ∈ S.pSet := by
  have := smul_mem_pSet hA (-1)
  rwa [neg_one_smul] at this

theorem logm_mem_pSet {X : Matrix ι ι ℝ} (hX : S.InG X) (hp : IsPosM X) : logm X ∈ S.pSet :=
  ⟨logm_transpose X, by rw [exp_logm hp]; exact hX⟩

theorem act_mem_pSet {g A : Matrix ι ι ℝ} (hg : S.InG g) (hA : A ∈ S.pSet) :
    act g A ∈ S.pSet := by
  have hX : S.InG (g * exp ((2 : ℝ) • A) * gᵀ) := by
    have h1 := hg.mul hA.2
    have e : g * exp ((2 : ℝ) • A) * gᵀ = (g * exp A) * (g * exp A)ᵀ := by
      rw [exp_two_smul, Matrix.transpose_mul, exp_transpose_eq hA.1]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact h1.mul h1.transpose
  exact smul_mem_pSet (logm_mem_pSet hX (isPosM_conj_exp hg.isUnit hA.1)) _

noncomputable def expUnit (A : Matrix ι ι ℝ) : GL ι ℝ :=
  ⟨exp A, exp (-A), exp_mul_exp_neg A, exp_neg_mul_exp A⟩

theorem continuous_expUnit : Continuous (expUnit : Matrix ι ι ℝ → GL ι ℝ) :=
  Units.continuous_iff.mpr ⟨(contDiff_matexp (n := 0)).continuous,
    (contDiff_matexp (n := 0)).continuous.comp continuous_neg⟩

theorem inG_exp_iff (A : Matrix ι ι ℝ) : S.InG (exp A) ↔ expUnit A ∈ S.G := by
  constructor
  · rintro ⟨g, hg, e⟩
    have : g = expUnit A := Units.ext e
    rwa [← this]
  · intro h
    exact ⟨expUnit A, h, rfl⟩

variable (S)

theorem isClosed_pSet : IsClosed S.pSet := by
  have e : S.pSet = {A : Matrix ι ι ℝ | Aᵀ = A} ∩ expUnit ⁻¹' (S.G : Set (GL ι ℝ)) := by
    ext A
    simp only [pSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, SetLike.mem_coe, inG_exp_iff]
  rw [e]
  exact (isClosed_eq (continuous_id.matrix_transpose) continuous_id).inter
    (S.isClosed_G.preimage continuous_expUnit)

variable {S}

theorem mem_of_curve {c : ℝ → Matrix ι ι ℝ} {c' : Matrix ι ι ℝ} (hc : HasDerivAt c c' 0)
    (h0 : c 0 = 0) (hmem : ∀ t, c t ∈ S.pSet) : c' ∈ S.pSet := by
  have hT := hc.tendsto_slope_zero
  refine S.isClosed_pSet.mem_of_tendsto hT (Eventually.of_forall fun t => ?_)
  simp only [zero_add, h0, sub_zero]
  exact smul_mem_pSet (hmem t) _

theorem inG_exp_of_mem {A : Matrix ι ι ℝ} (hA : A ∈ S.pSet) : S.InG (exp A) := hA.2

theorem hasDerivAt_exp_smul_zero (A : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
  have h := hasDerivAt_exp_line 0 A
  simp only [zero_add, dexp_zero] at h
  exact h

theorem add_mem_pSet {A B : Matrix ι ι ℝ} (hA : A ∈ S.pSet) (hB : B ∈ S.pSet) :
    A + B ∈ S.pSet := by
  have hfd : HasDerivAt (fun t : ℝ => exp (t • A) * exp (t • ((2 : ℝ) • B)) * exp (t • A))
      (A + (2 : ℝ) • B + A) 0 := by
    have h := ((hasDerivAt_exp_smul_zero A).mul (hasDerivAt_exp_smul_zero ((2 : ℝ) • B))).mul
      (hasDerivAt_exp_smul_zero A)
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, mul_one, one_mul]
  have hsym : ∀ t : ℝ, (exp (t • A) * exp (t • ((2 : ℝ) • B)) * exp (t • A))ᵀ =
      exp (t • A) * exp (t • ((2 : ℝ) • B)) * exp (t • A) := fun t => by
    simp only [Matrix.transpose_mul, exp_transpose_eq (smul_symm hA.1 t),
      exp_transpose_eq (smul_symm (smul_symm hB.1 2) t), Matrix.mul_assoc]
  have hf0 : exp ((0 : ℝ) • A) * exp ((0 : ℝ) • ((2 : ℝ) • B)) * exp ((0 : ℝ) • A) = 1 := by
    simp only [zero_smul, NormedSpace.exp_zero, mul_one]
  have hl := (hasDerivAt_logm_comp_one hfd hsym hf0).const_smul (1 / 2 : ℝ)
  have hmem : ∀ t : ℝ, (1 / 2 : ℝ) •
      logm (exp (t • A) * exp (t • ((2 : ℝ) • B)) * exp (t • A)) ∈ S.pSet := fun t => by
    have h := act_mem_pSet (smul_mem_pSet hA t).2 (smul_mem_pSet hB t)
    rw [act, exp_transpose_eq (smul_symm hA.1 t), smul_comm (2 : ℝ) t B] at h
    exact h
  have h0 : (1 / 2 : ℝ) •
      logm (exp ((0 : ℝ) • A) * exp ((0 : ℝ) • ((2 : ℝ) • B)) * exp ((0 : ℝ) • A)) = 0 := by
    rw [hf0, show (1 : Matrix ι ι ℝ) = exp 0 from NormedSpace.exp_zero.symm,
      logm_exp Matrix.transpose_zero, smul_zero]
  have := mem_of_curve hl h0 hmem
  rwa [show (1 / 2 : ℝ) • (A + (2 : ℝ) • B + A) = A + B by
    rw [show A + (2 : ℝ) • B + A = (2 : ℝ) • (A + B) by rw [two_smul, two_smul]; abel, smul_smul]
    norm_num] at this

variable (S)

def pSub : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := S.pSet
  add_mem' := add_mem_pSet
  zero_mem' := ⟨Matrix.transpose_zero, by rw [exp_zero]; exact inG_one⟩
  smul_mem' c _ h := smul_mem_pSet h c

variable {S}

theorem polar_exp_neg_self {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : polar (exp (-A)) A = 1 := by
  rw [polar, act_exp_neg_self hA, neg_zero, exp_zero, Matrix.one_mul, exp_neg_mul_exp]

theorem frameL_mem_pSet {A W : Matrix ι ι ℝ} (hA : A ∈ S.pSet) (hW : W ∈ S.pSet) :
    frameL A W ∈ S.pSet := by
  have hY : HasDerivAt (fun s : ℝ => A + s • W) W 0 := (hasDerivAt_smul_const W 0).const_add A
  have hs : ∀ s : ℝ, (A + s • W)ᵀ = A + s • W := fun s => by
    rw [Matrix.transpose_add, hA.1, smul_symm hW.1]
  have h := frameL_act (Geometry.isUnit_exp (-A)) hY hs
  simp only [zero_smul, add_zero] at h
  rw [act_exp_neg_self hA.1, frameL_zero, polar_exp_neg_self hA.1, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one] at h
  have hD := (differentiableAt_act (Geometry.isUnit_exp (-A)) hY hs).hasDerivAt
  refine mem_of_curve (hD.congr_deriv h) (by simp only [zero_smul, add_zero]; exact act_exp_neg_self hA.1)
    fun t => act_mem_pSet (neg_mem_pSet hA).2 (add_mem_pSet hA (smul_mem_pSet hW t))

variable (S)

def V : Type := ↥S.pSub

noncomputable instance : NormedAddCommGroup S.V := inferInstanceAs (NormedAddCommGroup ↥S.pSub)

noncomputable instance : InnerProductSpace ℝ S.V := inferInstanceAs (InnerProductSpace ℝ ↥S.pSub)

instance : FiniteDimensional ℝ S.V := inferInstanceAs (FiniteDimensional ℝ ↥S.pSub)

noncomputable instance : MeasurableSpace S.V := borel S.V

instance : BorelSpace S.V := ⟨rfl⟩

noncomputable def valL : S.V →L[ℝ] Matrix ι ι ℝ := S.pSub.subtypeL

noncomputable def projL : Matrix ι ι ℝ →L[ℝ] S.V := S.pSub.orthogonalProjectionOnto

def ofP (A : Matrix ι ι ℝ) (h : A ∈ S.pSet) : S.V := (⟨A, h⟩ : ↥S.pSub)

variable {S}

theorem valL_mem (A : S.V) : S.valL A ∈ S.pSet := (A : ↥S.pSub).2

theorem valL_symm (A : S.V) : (S.valL A)ᵀ = S.valL A := (valL_mem A).1

theorem valL_ofP {A : Matrix ι ι ℝ} (h : A ∈ S.pSet) : S.valL (S.ofP A h) = A := rfl

theorem valL_injective : Function.Injective S.valL := Subtype.val_injective

theorem ext_valL {A B : S.V} (h : S.valL A = S.valL B) : A = B := valL_injective h

theorem projL_valL (A : S.V) : S.projL (S.valL A) = A :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := S.pSub) A

theorem valL_projL {A : Matrix ι ι ℝ} (h : A ∈ S.pSet) : S.valL (S.projL A) = A := by
  have := projL_valL (S.ofP A h)
  rw [valL_ofP] at this
  rw [this, valL_ofP]

theorem norm_valL (A : S.V) : ‖S.valL A‖ = ‖A‖ := rfl

theorem inner_valL (A B : S.V) : inner ℝ (S.valL A) (S.valL B) = inner ℝ A B := rfl

end Bost.Lafforgue.SymGroup
