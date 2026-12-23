module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section
open scoped InnerProductSpace ComplexConjugate

namespace Bost.Amenable

variable {m : ℕ}

abbrev Fock (m : ℕ) := EuclideanSpace ℂ (Finset (Fin m))

def eK (K : Finset (Fin m)) : Fock m := EuclideanSpace.single K 1

def fb (m : ℕ) : Module.Basis (Finset (Fin m)) ℂ (Fock m) := (EuclideanSpace.basisFun _ ℂ).toBasis

theorem fb_apply (K : Finset (Fin m)) : fb m K = eK K := by
  simp [fb, eK]

theorem inner_eK (K L : Finset (Fin m)) : ⟪eK K, eK L⟫_ℂ = if K = L then 1 else 0 := by
  rw [eK, eK, EuclideanSpace.inner_single_left]
  by_cases h : K = L
  · subst h; simp
  · simp [h]

def sgn (L : Finset (Fin m)) (j : Fin m) : ℂ := (-1) ^ (L.filter (· < j)).card

theorem sgn_mul_self (L : Finset (Fin m)) (j : Fin m) : sgn L j * sgn L j = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; simp

theorem conj_sgn (L : Finset (Fin m)) (j : Fin m) : conj (sgn L j) = sgn L j := by
  simp [sgn]

theorem sgn_empty (j : Fin m) : sgn ∅ j = 1 := by simp [sgn]

theorem sgn_insert {L : Finset (Fin m)} {k : Fin m} (hk : k ∉ L) (j : Fin m) :
    sgn (insert k L) j = (if k < j then -1 else 1) * sgn L j := by
  rw [sgn, sgn, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => hk (Finset.mem_filter.1 h').1), pow_succ]; ring
  · ring

theorem sgn_of_lt {L : Finset (Fin m)} {j : Fin m} (h : ∀ x ∈ L, j < x) : sgn L j = 1 := by
  rw [sgn, Finset.filter_eq_empty_iff.2 (fun x hx hlt => lt_asymm (h x hx) hlt)]; simp

def cr (j : Fin m) : Module.End ℂ (Fock m) :=
  (fb m).constr ℂ fun L => if j ∈ L then 0 else sgn L j • eK (insert j L)

def an (j : Fin m) : Module.End ℂ (Fock m) :=
  (fb m).constr ℂ fun L => if j ∈ L then sgn (L.erase j) j • eK (L.erase j) else 0

theorem cr_eK (j : Fin m) (L : Finset (Fin m)) :
    cr j (eK L) = if j ∈ L then 0 else sgn L j • eK (insert j L) := by
  rw [← fb_apply, cr, Module.Basis.constr_basis]

theorem an_eK (j : Fin m) (L : Finset (Fin m)) :
    an j (eK L) = if j ∈ L then sgn (L.erase j) j • eK (L.erase j) else 0 := by
  rw [← fb_apply, an, Module.Basis.constr_basis]

theorem endo_ext {A B : Module.End ℂ (Fock m)} (h : ∀ L, A (eK L) = B (eK L)) : A = B :=
  (fb m).ext fun L => by rw [fb_apply]; exact h L

theorem cr_cr (j k : Fin m) : cr j * cr k + cr k * cr j = (0 : Module.End ℂ (Fock m)) := by
  refine endo_ext fun L => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj : j ∈ L
    · simp [cr_eK, hj]
    · simp [cr_eK, hj]
  by_cases hj : j ∈ L
  · by_cases hk : k ∈ L
    · simp [cr_eK, hj, hk]
    · simp [cr_eK, hj, hk]
  · by_cases hk : k ∈ L
    · simp [cr_eK, hj, hk]
    · have hj' : j ∉ insert k L := by simp [hj, hjk]
      have hk' : k ∉ insert j L := by simp [hk, Ne.symm hjk]
      rw [cr_eK, ite_eq_right hk, map_smul, cr_eK, ite_eq_right hj', cr_eK, ite_eq_right hj, map_smul, cr_eK,
        ite_eq_right hk', sgn_insert hk, sgn_insert hj, Finset.insert_comm, smul_smul, smul_smul,
        ← add_smul]
      rcases lt_or_gt_of_ne hjk with h | h
      · simp [h, not_lt.2 h.le]; ring_nf; simp
      · simp [h, not_lt.2 h.le]; ring_nf; simp

theorem an_cr (j k : Fin m) :
    an j * cr k + cr k * an j = if j = k then (1 : Module.End ℂ (Fock m)) else 0 := by
  refine endo_ext fun L => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, Module.End.one_apply]
    by_cases hj : j ∈ L
    · rw [cr_eK, ite_eq_left hj, map_zero, zero_add, an_eK, ite_eq_left hj, map_smul, cr_eK,
        ite_eq_right (Finset.notMem_erase j L), Finset.insert_erase hj, smul_smul, sgn_mul_self, one_smul]
    · rw [cr_eK, ite_eq_right hj, map_smul, an_eK, ite_eq_left (Finset.mem_insert_self j L),
        Finset.erase_insert hj, smul_smul, an_eK, ite_eq_right hj, map_zero, add_zero, sgn_mul_self,
        one_smul]
  · rw [ite_eq_right hjk, LinearMap.zero_apply]
    by_cases hk : k ∈ L
    · rw [cr_eK, ite_eq_left hk, map_zero, zero_add, an_eK]
      split_ifs with hj
      · rw [map_smul, cr_eK, ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm hjk, hk⟩), smul_zero]
      · rw [map_zero]
    · by_cases hj : j ∈ L
      · have hk' : k ∉ L.erase j := fun h => hk (Finset.mem_of_mem_erase h)
        have hj' : j ∉ L.erase j := Finset.notMem_erase j L
        have e1 : (insert k L).erase j = insert k (L.erase j) := Finset.erase_insert_of_ne (Ne.symm hjk)
        have e2 : sgn L k = (if j < k then -1 else 1) * sgn (L.erase j) k := by
          conv_lhs => rw [← Finset.insert_erase hj]
          exact sgn_insert hj' k
        rw [cr_eK, ite_eq_right hk, map_smul, an_eK, ite_eq_left (Finset.mem_insert_of_mem hj), an_eK,
          ite_eq_left hj, map_smul, cr_eK, ite_eq_right hk', smul_smul, smul_smul, e1, sgn_insert hk' j, e2,
          ← add_smul]
        rcases lt_or_gt_of_ne hjk with h | h
        · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; simp; left; ring
        · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; simp; left; ring
      · rw [cr_eK, ite_eq_right hk, map_smul, an_eK, ite_eq_right (by simp [hj, hjk]), an_eK, ite_eq_right hj,
          map_zero, smul_zero, add_zero]

theorem an_eq_adjoint (j : Fin m) : an j = (cr j).adjoint := by
  rw [LinearMap.eq_adjoint_iff_basis (fb m) (fb m)]
  intro K L
  rw [fb_apply, fb_apply, an_eK, cr_eK]
  by_cases hK : j ∈ K <;> by_cases hL : j ∈ L
  · rw [ite_eq_left hK, ite_eq_left hL, inner_smul_left, inner_eK, inner_zero_right,
      ite_eq_right (fun (h : K.erase j = L) => Finset.notMem_erase j K (by rw [h]; exact hL)), mul_zero]
  · rw [ite_eq_left hK, ite_eq_right hL, inner_smul_left, inner_smul_right, inner_eK, inner_eK, conj_sgn]
    by_cases h : K.erase j = L
    · subst h
      rw [ite_eq_left rfl, Finset.insert_erase hK, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', Finset.erase_insert hL]))]
      simp
  · rw [ite_eq_right hK, ite_eq_left hL, inner_zero_left, inner_zero_right]
  · rw [ite_eq_right hK, ite_eq_right hL, inner_zero_left, inner_smul_right, inner_eK,
      ite_eq_right (fun (h : K = insert j L) => hK (by rw [h]; exact Finset.mem_insert_self j L)),
      mul_zero]

theorem inner_cr (j : Fin m) (x y : Fock m) : ⟪cr j x, y⟫_ℂ = ⟪x, an j y⟫_ℂ := by
  rw [an_eq_adjoint, LinearMap.adjoint_inner_right]

theorem an_eK_empty (j : Fin m) : an j (eK ∅) = 0 := by
  rw [an_eK, ite_eq_right (Finset.notMem_empty j)]

abbrev Vec (m : ℕ) := EuclideanSpace ℂ (Fin m)

def col (g : Vec m →ₗ[ℂ] Vec m) (k : Fin m) : Vec m := g (EuclideanSpace.single k 1)

def crv : Vec m →ₗ[ℂ] Module.End ℂ (Fock m) where
  toFun v := ∑ j, v j • cr j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_smul, Finset.smul_sum]

def anv (v : Vec m) : Module.End ℂ (Fock m) := ∑ j, conj (v j) • an j

theorem crv_apply (v : Vec m) : crv v = ∑ j, v j • cr j := rfl

theorem anv_add (u v : Vec m) : anv (u + v) = anv u + anv v := by
  simp [anv, add_smul, Finset.sum_add_distrib]

theorem anv_smul (c : ℂ) (v : Vec m) : anv (c • v) = conj c • anv v := by
  simp [anv, smul_smul, Finset.smul_sum]

theorem anv_sum {ι : Type*} (s : Finset ι) (v : ι → Vec m) :
    anv (∑ i ∈ s, v i) = ∑ i ∈ s, anv (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [anv]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, anv_add, ih]

theorem crv_single (k : Fin m) : crv (EuclideanSpace.single k (1 : ℂ)) = cr k := by
  rw [crv_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem anv_single (k : Fin m) : anv (EuclideanSpace.single k (1 : ℂ)) = an k := by
  rw [anv, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem inner_crv (v : Vec m) (x y : Fock m) : ⟪crv v x, y⟫_ℂ = ⟪x, anv v y⟫_ℂ := by
  rw [crv_apply, anv, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, inner_cr]

theorem crv_crv (u v : Vec m) : crv u * crv v + crv v * crv u = 0 := by
  rw [crv_apply, crv_apply, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => (v i • cr i) * (u j • cr j)), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v k), ← smul_add, cr_cr, smul_zero]

theorem anv_crv (u v : Vec m) : anv u * crv v + crv v * anv u = ⟪u, v⟫_ℂ • 1 := by
  rw [crv_apply, anv, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => (v i • cr i) * (conj (u j) • an j)), ← Finset.sum_add_distrib, PiLp.inner_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v j), ← smul_add, an_cr, ite_eq_left rfl,
      RCLike.inner_apply]
    simp [mul_comm]
  · intro k _ hk
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v k), ← smul_add, an_cr,
      ite_eq_right (Ne.symm hk), smul_zero]
  · simp

theorem crv_sq (v : Vec m) : crv v * crv v = 0 := by
  have h := crv_crv v v
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

theorem crv_anticomm (u v : Vec m) (x : Fock m) : crv u (crv v x) = -crv v (crv u x) := by
  have h := congrArg (fun A : Module.End ℂ (Fock m) => A x) (crv_crv u v)
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

theorem anv_crv_apply (u v : Vec m) (x : Fock m) :
    anv u (crv v x) = ⟪u, v⟫_ℂ • x - crv v (anv u x) := by
  have h := congrArg (fun A : Module.End ℂ (Fock m) => A x) (anv_crv u v)
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply] at h
  rw [← h]; abel

theorem anv_eK_empty (v : Vec m) : anv v (eK ∅) = 0 := by
  simp [anv, LinearMap.sum_apply, an_eK_empty]

theorem eK_insert {a : Fin m} {s : Finset (Fin m)} (h : ∀ x ∈ s, a < x) :
    eK (insert a s) = cr a (eK s) := by
  have ha : a ∉ s := fun h' => lt_irrefl a (h a h')
  rw [cr_eK, ite_eq_right ha, sgn_of_lt h, one_smul]

def lamV (g : Vec m →ₗ[ℂ] Vec m) (K : Finset (Fin m)) : Fock m :=
  ((K.sort (· ≤ ·)).map fun k => crv (col g k)).prod (eK ∅)

theorem lamV_empty (g : Vec m →ₗ[ℂ] Vec m) : lamV g ∅ = eK ∅ := by
  simp [lamV]

theorem lamV_insert (g : Vec m →ₗ[ℂ] Vec m) {a : Fin m} {s : Finset (Fin m)}
    (h : ∀ x ∈ s, a < x) : lamV g (insert a s) = crv (col g a) (lamV g s) := by
  have ha : a ∉ s := fun h' => lt_irrefl a (h a h')
  rw [lamV, Finset.sort_insert (r := fun x y => x ≤ y) (fun b hb => (h b hb).le) ha, List.map_cons,
    List.prod_cons,
    Module.End.mul_apply]
  rfl

theorem lamV_cr (g : Vec m →ₗ[ℂ] Vec m) (L : Finset (Fin m)) :
    (∀ j, j ∉ L → lamV g (insert j L) = sgn L j • crv (col g j) (lamV g L)) ∧
    (∀ j, j ∈ L → crv (col g j) (lamV g L) = 0) := by
  induction L using Finset.induction_on_min with
  | empty =>
    refine ⟨fun j _ => ?_, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    rw [sgn_empty, one_smul, ← lamV_insert g (fun x hx => absurd hx (Finset.notMem_empty x))]
  | insert a s hs ih =>
    have ha : a ∉ s := fun h' => lt_irrefl a (hs a h')
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a s)
      have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
      rcases lt_or_gt_of_ne hja with hlt | hgt
      · have hmin : ∀ x ∈ insert a s, j < x := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hlt
          · exact hlt.trans (hs x hx)
        rw [lamV_insert g hmin, sgn_of_lt hmin, one_smul]
      · have e : insert j (insert a s) = insert a (insert j s) := Finset.insert_comm j a s
        have hmin : ∀ x ∈ insert j s, a < x := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hgt
          · exact hs x hx
        rw [e, lamV_insert g hmin, (ih.1 j hjs), map_smul, crv_anticomm, lamV_insert g hs,
          sgn_insert ha, ite_eq_left hgt, smul_neg, neg_one_mul, neg_smul]
    · rw [lamV_insert g hs]
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · rw [← Module.End.mul_apply, crv_sq, LinearMap.zero_apply]
      · rw [crv_anticomm, ih.2 j hjs, map_zero, neg_zero]

def lam (g : Vec m →ₗ[ℂ] Vec m) : Module.End ℂ (Fock m) := (fb m).constr ℂ (lamV g)

theorem lam_eK (g : Vec m →ₗ[ℂ] Vec m) (K : Finset (Fin m)) : lam g (eK K) = lamV g K := by
  rw [← fb_apply, lam, Module.Basis.constr_basis]

theorem lam_cr (g : Vec m →ₗ[ℂ] Vec m) (j : Fin m) : lam g * cr j = crv (col g j) * lam g := by
  refine endo_ext fun L => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, cr_eK, lam_eK]
  by_cases hj : j ∈ L
  · rw [ite_eq_left hj, map_zero, (lamV_cr g L).2 j hj]
  · rw [ite_eq_right hj, map_smul, lam_eK, (lamV_cr g L).1 j hj, smul_smul, sgn_mul_self, one_smul]

theorem eq_sum_single (v : Vec m) : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
  ext i
  simp [Pi.single_apply]

theorem apply_eq_sum_col (g : Vec m →ₗ[ℂ] Vec m) (v : Vec m) : g v = ∑ j, v j • col g j := by
  conv_lhs => rw [eq_sum_single v]
  simp [map_sum, col]

theorem lam_crv (g : Vec m →ₗ[ℂ] Vec m) (v : Vec m) : lam g * crv v = crv (g v) * lam g := by
  conv_lhs => rw [crv_apply, Finset.mul_sum]
  rw [apply_eq_sum_col, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, lam_cr, map_smul, smul_mul_assoc]

theorem lam_mul (g h : Vec m →ₗ[ℂ] Vec m) : lam (g ∘ₗ h) = lam g * lam h := by
  refine endo_ext fun K => ?_
  rw [Module.End.mul_apply, lam_eK, lam_eK]
  induction K using Finset.induction_on_min with
  | empty => rw [lamV_empty, lamV_empty, lam_eK, lamV_empty]
  | insert a s hs ih =>
    rw [lamV_insert _ hs, lamV_insert _ hs, ih, ← Module.End.mul_apply (lam g), lam_crv]
    rfl

theorem lam_id : lam (LinearMap.id : Vec m →ₗ[ℂ] Vec m) = 1 := by
  refine endo_ext fun K => ?_
  rw [lam_eK, Module.End.one_apply]
  induction K using Finset.induction_on_min with
  | empty => rw [lamV_empty]
  | insert a s hs ih =>
    rw [lamV_insert _ hs, ih, eK_insert hs, col, LinearMap.id_apply, crv_single]

theorem lam_an (g : Vec m →ₗ[ℂ] Vec m)
    (hg : ∀ j k, ⟪col g j, col g k⟫_ℂ = if j = k then 1 else 0) (j : Fin m) :
    lam g * an j = anv (col g j) * lam g := by
  refine endo_ext fun L => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, lam_eK]
  induction L using Finset.induction_on_min generalizing j with
  | empty => rw [an_eK_empty, map_zero, lamV_empty, anv_eK_empty]
  | insert a s hs ih =>
    have h1 := congrArg (fun A : Module.End ℂ (Fock m) => A (eK s)) (an_cr j a)
    simp only [LinearMap.add_apply, Module.End.mul_apply] at h1
    rw [eK_insert hs, lamV_insert g hs, anv_crv_apply, hg j a, ← ih j, eq_sub_of_add_eq h1,
      map_sub, ← Module.End.mul_apply (lam g) (cr a), lam_cr, Module.End.mul_apply]
    split_ifs <;> simp [lam_eK]

theorem inner_empty_lamV (g : Vec m →ₗ[ℂ] Vec m) (L : Finset (Fin m)) :
    ⟪eK ∅, lamV g L⟫_ℂ = ⟪eK (∅ : Finset (Fin m)), eK L⟫_ℂ := by
  induction L using Finset.induction_on_min with
  | empty => rw [lamV_empty]
  | insert a s hs _ =>
    rw [lamV_insert g hs, ← inner_conj_symm, inner_crv, anv_eK_empty, inner_zero_right, map_zero,
      inner_eK, ite_eq_right (Finset.insert_ne_empty a s).symm]

theorem lamV_inner (g : Vec m →ₗ[ℂ] Vec m)
    (hg : ∀ j k, ⟪col g j, col g k⟫_ℂ = if j = k then 1 else 0) (K : Finset (Fin m)) :
    ∀ y, ⟪lamV g K, lam g y⟫_ℂ = ⟪eK K, y⟫_ℂ := by
  induction K using Finset.induction_on_min with
  | empty =>
    intro y
    have h : (innerₛₗ ℂ (eK (∅ : Finset (Fin m)))) ∘ₗ lam g = innerₛₗ ℂ (eK ∅) := by
      refine (fb m).ext fun L => ?_
      rw [fb_apply, LinearMap.comp_apply, lam_eK]
      exact inner_empty_lamV g L
    rw [lamV_empty]
    exact congrArg (fun f => f y) h
  | insert a s hs ih =>
    intro y
    rw [lamV_insert g hs, inner_crv, ← Module.End.mul_apply (anv (col g a)), ← lam_an g hg,
      Module.End.mul_apply, ih, ← inner_cr, eK_insert hs]

theorem lam_adjoint_mul (g : Vec m →ₗ[ℂ] Vec m)
    (hg : ∀ j k, ⟪col g j, col g k⟫_ℂ = if j = k then 1 else 0) :
    (lam g).adjoint * lam g = 1 := by
  refine endo_ext fun K => ext_inner_left ℂ fun y => ?_
  rw [Module.End.mul_apply, LinearMap.adjoint_inner_right, Module.End.one_apply, lam_eK,
    ← inner_conj_symm, lamV_inner g hg, inner_conj_symm]

theorem inner_lam (g : Vec m →ₗ[ℂ] Vec m)
    (hg : ∀ j k, ⟪col g j, col g k⟫_ℂ = if j = k then 1 else 0) (x y : Fock m) :
    ⟪lam g x, lam g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Module.End.mul_apply, lam_adjoint_mul g hg,
    Module.End.one_apply]

theorem lam_anv (g : Vec m →ₗ[ℂ] Vec m)
    (hg : ∀ j k, ⟪col g j, col g k⟫_ℂ = if j = k then 1 else 0) (v : Vec m) :
    lam g * anv v = anv (g v) * lam g := by
  conv_lhs => rw [anv, Finset.mul_sum]
  rw [apply_eq_sum_col, anv_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, lam_an g hg, anv_smul, smul_mul_assoc]

def cl (v : Vec m) : Module.End ℂ (Fock m) := crv v + anv v

theorem lam_cl (g : Vec m →ₗ[ℂ] Vec m)
    (hg : ∀ j k, ⟪col g j, col g k⟫_ℂ = if j = k then 1 else 0) (v : Vec m) :
    lam g * cl v = cl (g v) * lam g := by
  rw [cl, cl, mul_add, add_mul, lam_crv, lam_anv g hg]

theorem cl_mul_cl (u v : Vec m) :
    cl u * cl v + cl v * cl u = (⟪u, v⟫_ℂ + ⟪v, u⟫_ℂ) • 1 := by
  have h1 := crv_crv u v
  have h2 := anv_crv u v
  have h3 := anv_crv v u
  have h4 : anv u * anv v + anv v * anv u = 0 := by
    refine LinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, inner_add_right,
      inner_zero_right, ← inner_crv]
    rw [← inner_add_left, ← Module.End.mul_apply, ← Module.End.mul_apply, ← LinearMap.add_apply,
      add_comm, crv_crv, LinearMap.zero_apply, inner_zero_left]
  unfold cl
  rw [add_smul, ← h2, ← h3]
  calc (crv u + anv u) * (crv v + anv v) + (crv v + anv v) * (crv u + anv u)
      = (crv u * crv v + crv v * crv u) + (anv u * anv v + anv v * anv u) +
        (anv u * crv v + crv v * anv u) + (anv v * crv u + crv u * anv v) := by noncomm_ring
    _ = _ := by rw [h1, h4, zero_add, zero_add]

theorem inner_cl (v : Vec m) (x y : Fock m) : ⟪cl v x, y⟫_ℂ = ⟪x, cl v y⟫_ℂ := by
  unfold cl
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, inner_crv,
    ← inner_conj_symm (anv v x), ← inner_conj_symm x (crv v y), inner_crv, add_comm]

def par (m : ℕ) : Module.End ℂ (Fock m) := (fb m).constr ℂ fun L => (-1 : ℂ) ^ L.card • eK L

theorem par_eK (L : Finset (Fin m)) : par m (eK L) = (-1 : ℂ) ^ L.card • eK L := by
  rw [← fb_apply, par, Module.Basis.constr_basis, fb_apply]

theorem par_cr (j : Fin m) : par m * cr j = -(cr j * par m) := by
  refine endo_ext fun L => ?_
  rw [Module.End.mul_apply, LinearMap.neg_apply, Module.End.mul_apply, cr_eK, par_eK, map_smul,
    cr_eK]
  split_ifs with h
  · simp
  · rw [map_smul, par_eK, Finset.card_insert_of_notMem h, smul_smul, smul_smul, ← neg_smul,
      pow_succ]; ring_nf

theorem par_an (j : Fin m) : par m * an j = -(an j * par m) := by
  refine endo_ext fun L => ?_
  rw [Module.End.mul_apply, LinearMap.neg_apply, Module.End.mul_apply, an_eK, par_eK, map_smul,
    an_eK]
  split_ifs with h
  · rw [map_smul, par_eK, smul_smul, smul_smul, ← neg_smul]
    congr 1
    rw [← Finset.card_erase_add_one h, pow_succ]; ring
  · simp

theorem par_crv (v : Vec m) : par m * crv v = -(crv v * par m) := by
  rw [crv_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, par_cr, smul_mul_assoc, smul_neg]

theorem par_anv (v : Vec m) : par m * anv v = -(anv v * par m) := by
  rw [anv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, par_an, smul_mul_assoc, smul_neg]

theorem par_cl (v : Vec m) : par m * cl v = -(cl v * par m) := by
  rw [cl, mul_add, add_mul, par_crv, par_anv, neg_add]

theorem par_lamV (g : Vec m →ₗ[ℂ] Vec m) (K : Finset (Fin m)) :
    par m (lamV g K) = (-1 : ℂ) ^ K.card • lamV g K := by
  induction K using Finset.induction_on_min with
  | empty => rw [lamV_empty, par_eK]
  | insert a s hs ih =>
    have ha : a ∉ s := fun h' => lt_irrefl a (hs a h')
    rw [lamV_insert g hs, ← Module.End.mul_apply, par_crv, LinearMap.neg_apply,
      Module.End.mul_apply, ih, map_smul, Finset.card_insert_of_notMem ha, pow_succ, ← neg_smul]
    ring_nf

theorem lam_par (g : Vec m →ₗ[ℂ] Vec m) : lam g * par m = par m * lam g := by
  refine endo_ext fun K => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, par_eK, map_smul, lam_eK, par_lamV]

theorem par_mul_par : par m * par m = 1 := by
  refine endo_ext fun K => ?_
  rw [Module.End.mul_apply, par_eK, map_smul, par_eK, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

theorem inner_par (x y : Fock m) : ⟪par m x, y⟫_ℂ = ⟪x, par m y⟫_ℂ := by
  have h : par m = (par m).adjoint := by
    rw [LinearMap.eq_adjoint_iff_basis (fb m) (fb m)]
    intro K L
    rw [fb_apply, fb_apply, par_eK, par_eK, inner_smul_left, inner_smul_right, inner_eK]
    split_ifs with h
    · subst h; simp
    · simp
  conv_lhs => rw [h]
  rw [LinearMap.adjoint_inner_left]

end Bost.Amenable
