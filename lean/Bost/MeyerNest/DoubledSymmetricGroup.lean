module

public import Bost.Lafforgue.Geometry.Instance
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Bost.Lafforgue.Geometry.Cocycle
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public noncomputable section

open Set Topology NormedSpace
open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob

namespace Bost.Lafforgue.SymGroup

open Geometry

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℝ
local notation "D" => Matrix (ι × Fin 2) (ι × Fin 2) ℝ
local notation "P" => (Fin 2 → M)

def blockRing : P →+* D := Matrix.blockDiagonalRingHom ι (Fin 2) ℝ

private theorem continuous_blockRing : Continuous (blockRing (ι:=ι)) := continuous_id.matrix_blockDiagonal

private theorem isClosedEmbedding_blockRing : IsClosedEmbedding (blockRing (ι:=ι)) := by
  have hL : Function.LeftInverse (Matrix.blockDiag : D → P) (blockRing (ι:=ι)) := Matrix.blockDiag_blockDiagonal
  have hC : Continuous (Matrix.blockDiag : D → P) := continuous_id.matrix_blockDiag
  refine ⟨hL.isEmbedding hC continuous_blockRing,?_⟩
  have h : range (blockRing (ι:=ι)) = {x : D | blockRing (Matrix.blockDiag x) = x} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change blockRing (Matrix.blockDiag (blockRing y)) = blockRing y
      rw [hL y]
    · exact fun hx => ⟨Matrix.blockDiag x,hx⟩
  rw [h]
  exact isClosed_eq (continuous_blockRing.comp hC) continuous_id

def blockUnits : Pˣ →* GL (ι × Fin 2) ℝ := Units.map (blockRing (ι:=ι))

private theorem isClosedEmbedding_blockUnits : IsClosedEmbedding (blockUnits (ι:=ι)) :=
  isClosedEmbedding_blockRing.units_map

def blockProjection (k : Fin 2) : Pˣ →* GL ι ℝ :=
  Units.map (Pi.evalRingHom (fun _ : Fin 2 => M) k)

private theorem continuous_blockProjection (k : Fin 2) : Continuous (blockProjection (ι:=ι) k) :=
  (continuous_apply k).units_map (Pi.evalRingHom (fun _ : Fin 2 => M) k).toMonoidHom

def doubledSubgroup (S : SymGroup ι) : Subgroup (GL (ι × Fin 2) ℝ) :=
  (⨅ k : Fin 2, S.G.comap (blockProjection k)).map blockUnits

theorem isClosed_doubledSubgroup (S : SymGroup ι) : IsClosed (doubledSubgroup S : Set (GL (ι × Fin 2) ℝ)) := by
  let L := ⨅ k : Fin 2, S.G.comap (blockProjection k)
  have hL : (L : Set Pˣ) = ⋂ k : Fin 2, (blockProjection k) ⁻¹' (S.G : Set (GL ι ℝ)) := by
    ext x
    exact (Subgroup.mem_iInf.trans mem_iInter.symm)
  have h : IsClosed (L : Set Pˣ) := by
    rw [hL]
    exact isClosed_iInter (fun k : Fin 2 => S.isClosed_G.preimage (continuous_blockProjection k))
  exact isClosedEmbedding_blockUnits.isClosedMap _ h

private theorem doubledSubgroup_inG_iff (S : SymGroup ι) (A : D) :
    (∃ g ∈ doubledSubgroup S, (g : D) = A) ↔
      ∃ B : P, (∀ i, S.InG (B i)) ∧ Matrix.blockDiagonal B = A := by
  constructor
  · rintro ⟨g,⟨h,hS,rfl⟩,hg⟩
    have hs := Subgroup.mem_iInf.mp hS
    exact ⟨(h:P),fun i => ⟨blockProjection i h,hs i,rfl⟩,hg⟩
  · rintro ⟨B,hB,rfl⟩
    choose g hg he using hB
    let u : Pˣ := ⟨B,fun i => (↑((g i)⁻¹) : M),by
      funext i
      change B i * (↑((g i)⁻¹) : M) = 1
      rw [← he i]
      exact (g i).val_inv,by
      funext i
      change (↑((g i)⁻¹) : M) * B i = 1
      rw [← he i]
      exact (g i).inv_val⟩
    have hu : ∀ i, blockProjection i u = g i := fun i => Units.ext (he i).symm
    refine ⟨blockUnits u,⟨u,Subgroup.mem_iInf.mpr fun i => ?_,rfl⟩,rfl⟩
    change blockProjection i u ∈ S.G
    rw [hu]
    exact hg i

private theorem exp_pi (x : P) : exp x = fun i => exp (x i) := funext (Pi.coe_exp x)

private theorem isPosM_block (A : P) (hA : IsPosM (Matrix.blockDiagonal A)) (k : Fin 2) :
    IsPosM (A k) := by
  apply isPosM_iff_posDef.mpr
  let e (i : ι) := (i,k)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have h := (isPosM_iff_posDef.mp hA).submatrix he
  have h' : (Matrix.blockDiagonal A).submatrix e e = A k := by
    ext i j
    simp [e,Matrix.submatrix_apply,Matrix.blockDiagonal_apply]
  rwa [h'] at h

private theorem logm_blockDiagonal (A : P) (hA : ∀ i, IsPosM (A i)) :
    logm (Matrix.blockDiagonal A) = Matrix.blockDiagonal (fun i => logm (A i)) := by
  have hs : (Matrix.blockDiagonal (fun i => logm (A i)))ᵀ =
      Matrix.blockDiagonal (fun i => logm (A i)) := by
    rw [Matrix.blockDiagonal_transpose]
    exact congrArg Matrix.blockDiagonal (funext fun i => logm_transpose (A i))
  have he : exp (Matrix.blockDiagonal (fun i => logm (A i))) = Matrix.blockDiagonal A := by
    rw [Matrix.exp_blockDiagonal,exp_pi]
    exact congrArg Matrix.blockDiagonal (funext fun i => exp_logm (hA i))
  rw [← he,logm_exp hs]

def doubled (S : SymGroup ι) : SymGroup (ι × Fin 2) where
  G := doubledSubgroup S
  isClosed_G := isClosed_doubledSubgroup S
  transpose_mem g hg := by
    apply (doubledSubgroup_inG_iff S _).mpr
    obtain ⟨A,hA,h⟩ := (doubledSubgroup_inG_iff S (g:D)).mp ⟨g,hg,rfl⟩
    refine ⟨fun i => (A i)ᵀ,fun i => (hA i).transpose,?_⟩
    rw [← Matrix.blockDiagonal_transpose,h]
  exp_smul_mem A hA h t := by
    obtain ⟨B,hB,hBA⟩ := (doubledSubgroup_inG_iff S (exp A)).mp h
    have hBpos (i : Fin 2) : IsPosM (B i) := isPosM_block B (hBA.symm ▸ isPosM_exp hA) i
    let C := fun i => logm (B i)
    have hC : Matrix.blockDiagonal C = A := by rw [← logm_blockDiagonal B hBpos,hBA,logm_exp hA]
    have hexp (i : Fin 2) : exp (C i) = B i := exp_logm (hBpos i)
    apply (doubledSubgroup_inG_iff S _).mpr
    refine ⟨fun i => exp (t • C i),fun i => S.exp_smul_mem (C i) (logm_transpose (B i)) (hexp i ▸ hB i) t,?_⟩
    rw [← hC,← Matrix.blockDiagonal_smul,Matrix.exp_blockDiagonal,exp_pi]
    rfl

theorem doubled_inG (S : SymGroup ι) (A : D) : (S.doubled).InG A ↔
    ∃ B : P, (∀ i, S.InG (B i)) ∧ Matrix.blockDiagonal B = A := doubledSubgroup_inG_iff S A

theorem pSet_blockDiagonal (S : SymGroup ι) (B : P) :
    Matrix.blockDiagonal B ∈ (S.doubled).pSet ↔ ∀ i, B i ∈ S.pSet := by
  constructor
  · intro h i
    have hsym : ∀ j, (B j)ᵀ = B j := by
      have he := h.1
      rw [Matrix.blockDiagonal_transpose] at he
      exact congrFun (Matrix.blockDiagonal_injective he)
    have he := h.2
    rw [Matrix.exp_blockDiagonal,exp_pi] at he
    obtain ⟨E,hE,h⟩ := (S.doubled_inG _).mp he
    refine ⟨hsym i,?_⟩
    rw [← congrFun (Matrix.blockDiagonal_injective h) i]
    exact hE i
  · intro h
    refine ⟨?_,?_⟩
    · rw [Matrix.blockDiagonal_transpose]
      exact congrArg Matrix.blockDiagonal (funext fun i => (h i).1)
    · rw [Matrix.exp_blockDiagonal,exp_pi]
      exact (S.doubled_inG _).mpr ⟨_,fun i => (h i).2,rfl⟩

theorem doubled_pSet (S : SymGroup ι) (A : D) (hA : A ∈ (S.doubled).pSet) :
    ∃ B : P, (∀ i, B i ∈ S.pSet) ∧ Matrix.blockDiagonal B = A := by
  obtain ⟨B,hB,h⟩ := (S.doubled_inG (exp A)).mp hA.2
  have hBpos (i : Fin 2) : IsPosM (B i) := isPosM_block B (h.symm ▸ isPosM_exp hA.1) i
  have he : Matrix.blockDiagonal (fun i => logm (B i)) = A := by
    rw [← logm_blockDiagonal B hBpos,h,logm_exp hA.1]
  exact ⟨_,(pSet_blockDiagonal S _).mp (by rwa [he]),he⟩

variable {S : SymGroup ι}

def doubledMatrices (A : Fin 2 → S.V) : Fin 2 → M := fun i => S.valL (A i)

def blockVector (A : Fin 2 → S.V) : S.doubled.V :=
  S.doubled.ofP (Matrix.blockDiagonal (doubledMatrices A)) ((pSet_blockDiagonal S _).mpr fun i => valL_mem (A i))

private theorem norm_blockVector (S : SymGroup ι) (A : Fin 2 → S.V) :
    ‖blockVector A‖^2 = ∑ i, ‖A i‖^2 := by
  rw [← norm_valL (blockVector A)]
  have hs (i : Fin 2) : ‖A i‖^2 = ‖S.valL (A i)‖^2 := by rw [norm_valL]
  simp only [hs]
  change ‖Matrix.blockDiagonal (doubledMatrices A)‖^2 = ∑ i, ‖S.valL (A i)‖^2
  simp only [frob_norm_sq, ← Finset.univ_product_univ, Finset.sum_product, Matrix.blockDiagonal_apply,
    ite_pow, zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
  fin_cases i <;> simp [doubledMatrices]

def doubledVectorLinear (S : SymGroup ι) : WithLp 2 (S.V × S.V) →ₗ[ℝ] S.doubled.V where
  toFun a := blockVector ![a.fst,a.snd]
  map_add' a b := by
    apply ext_valL
    change Matrix.blockDiagonal (doubledMatrices ![a.fst+b.fst,a.snd+b.snd]) =
      Matrix.blockDiagonal (doubledMatrices ![a.fst,a.snd]) + Matrix.blockDiagonal (doubledMatrices ![b.fst,b.snd])
    rw [← Matrix.blockDiagonal_add]
    refine congrArg Matrix.blockDiagonal (funext ?_)
    intro i
    fin_cases i <;> exact map_add S.valL _ _
  map_smul' r a := by
    apply ext_valL
    change Matrix.blockDiagonal (doubledMatrices ![r • a.fst,r • a.snd]) =
      r • Matrix.blockDiagonal (doubledMatrices ![a.fst,a.snd])
    rw [← Matrix.blockDiagonal_smul]
    refine congrArg Matrix.blockDiagonal (funext ?_)
    intro i
    fin_cases i <;> exact map_smul S.valL _ _

def doubledVectorIsometry (S : SymGroup ι) : WithLp 2 (S.V × S.V) ≃ₗᵢ[ℝ] S.doubled.V := by
  let L : WithLp 2 (S.V × S.V) →ₗᵢ[ℝ] S.doubled.V :=
    ⟨S.doubledVectorLinear, fun a => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖blockVector ![a.fst,a.snd]‖^2 = _
      rw [norm_blockVector,WithLp.prod_norm_sq_eq_of_L2,Fin.sum_univ_two]
      rfl⟩
  apply LinearIsometryEquiv.ofSurjective L
  intro a
  obtain ⟨B,hB,h⟩ := doubled_pSet S (S.doubled.valL a) (valL_mem a)
  let b (i : Fin 2) := S.ofP (B i) (hB i)
  refine ⟨WithLp.toLp 2 (b 0,b 1),ext_valL ?_⟩
  change Matrix.blockDiagonal (doubledMatrices ![b 0,b 1]) = _
  rw [← h]
  refine congrArg Matrix.blockDiagonal (funext ?_)
  intro i
  fin_cases i <;> rfl

def duplicateUnit : GL ι ℝ →* Pˣ := Units.map (Pi.constRingHom (Fin 2) M)

def doubledDiagonal (S : SymGroup ι) : S.G →* S.doubled.G where
  toFun g := ⟨blockUnits (duplicateUnit g),⟨duplicateUnit g,Subgroup.mem_iInf.mpr (fun i => by
    have h : blockProjection i (duplicateUnit g) = (g : GL ι ℝ) := Units.ext rfl
    change blockProjection i (duplicateUnit g) ∈ S.G
    rw [h]
    exact g.property),rfl⟩⟩
  map_one' := Subtype.ext (by
    change blockUnits (duplicateUnit 1) = 1
    rw [map_one,map_one])
  map_mul' g h := Subtype.ext (by
    change blockUnits (duplicateUnit ((g : GL ι ℝ)*(h : GL ι ℝ))) =
      blockUnits (duplicateUnit g) * blockUnits (duplicateUnit h)
    rw [map_mul,map_mul])

theorem continuous_doubledDiagonal (S : SymGroup ι) : Continuous S.doubledDiagonal :=
  ((isClosedEmbedding_blockUnits.continuous.comp
    ((continuous_pi fun _ => continuous_id).units_map (Pi.constRingHom (Fin 2) M).toMonoidHom)).comp
      continuous_subtype_val).subtype_mk _

theorem val_doubledDiagonal (S : SymGroup ι) (g : S.G) :
    (((S.doubledDiagonal g : S.doubled.G) : GL (ι × Fin 2) ℝ) : D) =
      Matrix.blockDiagonal (fun _ : Fin 2 => ((g : GL ι ℝ) : M)) := rfl

private theorem act_blockDiagonal (A g : P) (hA : ∀ i, (A i)ᵀ = A i) (hg : ∀ i, IsUnit (g i)) :
    act (Matrix.blockDiagonal g) (Matrix.blockDiagonal A) = Matrix.blockDiagonal (fun i => act (g i) (A i)) := by
  have hPos (i : Fin 2) : IsPosM (g i * exp ((2:ℝ) • A i) * (g i)ᵀ) :=
    (isPosM_exp (smul_symm (hA i) _)).congr (hg i)
  unfold act
  rw [← Matrix.blockDiagonal_smul,Matrix.exp_blockDiagonal,exp_pi,Matrix.blockDiagonal_transpose,
    ← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
  change (1/2 : ℝ) • logm (Matrix.blockDiagonal (fun i => g i * exp ((2:ℝ) • A i) * (g i)ᵀ)) = _
  rw [logm_blockDiagonal _ hPos,← Matrix.blockDiagonal_smul]
  rfl

private theorem polar_blockDiagonal (A g : P) (hA : ∀ i, (A i)ᵀ = A i) (hg : ∀ i, IsUnit (g i)) :
    polar (Matrix.blockDiagonal g) (Matrix.blockDiagonal A) = Matrix.blockDiagonal (fun i => polar (g i) (A i)) := by
  unfold polar
  rw [act_blockDiagonal A g hA hg,← Matrix.blockDiagonal_neg,Matrix.exp_blockDiagonal,Matrix.exp_blockDiagonal,
    exp_pi,exp_pi,
    ← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
  rfl

theorem valL_doubledVector (S : SymGroup ι) (a : WithLp 2 (S.V × S.V)) :
    S.doubled.valL (S.doubledVectorIsometry a) = Matrix.blockDiagonal (doubledMatrices ![a.fst,a.snd]) := by
  rfl

theorem doubledVector_smul (S : SymGroup ι) (g : S.G) (a : WithLp 2 (S.V × S.V)) :
    S.doubledDiagonal g • S.doubledVectorIsometry a = S.doubledVectorIsometry (WithLp.toLp 2 (g • a.fst,g • a.snd)) := by
  apply ext_valL
  rw [valL_smul,val_doubledDiagonal,valL_doubledVector,valL_doubledVector,
    act_blockDiagonal (doubledMatrices ![a.fst,a.snd]) _ (fun i => valL_symm (![a.fst,a.snd] i)) (fun _ => isUnit_coe g)]
  refine congrArg Matrix.blockDiagonal (funext ?_)
  intro i
  fin_cases i <;> exact (valL_smul g _).symm

theorem doubledVector_tauV (S : SymGroup ι) (g : S.G) (a v : WithLp 2 (S.V × S.V)) :
    S.doubled.tauV (S.doubledDiagonal g) (S.doubledVectorIsometry a) (S.doubledVectorIsometry v) =
      S.doubledVectorIsometry (WithLp.toLp 2 (S.tauV g a.fst v.fst,S.tauV g a.snd v.snd)) := by
  apply ext_valL
  rw [valL_tauV,val_doubledDiagonal,valL_doubledVector,valL_doubledVector,valL_doubledVector,
    polar_blockDiagonal (doubledMatrices ![a.fst,a.snd]) _ (fun i => valL_symm (![a.fst,a.snd] i)) (fun _ => isUnit_coe g),
    Matrix.blockDiagonal_transpose,
    ← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
  refine congrArg Matrix.blockDiagonal (funext ?_)
  intro i
  fin_cases i <;> exact (valL_tauV g _ _).symm

end Bost.Lafforgue.SymGroup
