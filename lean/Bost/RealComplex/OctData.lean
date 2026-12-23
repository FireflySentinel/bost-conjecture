module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section

open Matrix

namespace Bost.RealComplex

section Doubling

variable {R S : Type*} [CommRing R] [CommRing S] {κ : Type} [DecidableEq κ] {n : ℕ}

def dblR (i : R) (L : Fin n → Matrix κ κ R) : Fin (n + 2) → Matrix (κ ⊕ κ) (κ ⊕ κ) R :=
  Fin.cons (fromBlocks (-(i • 1)) 0 0 (i • 1))
    (Fin.cons (fromBlocks 0 (i • 1) (i • 1) 0)
      (fun j => fromBlocks 0 (i • L j) (-(i • L j)) 0))

theorem dblR_map (f : R →+* S) (i : R) (L : Fin n → Matrix κ κ R) (j : Fin (n + 2)) :
    (dblR i L j).map f = dblR (f i) (fun k => (L k).map f) j := by
  have hs (M : Matrix κ κ R) : (i • M).map f = f i • M.map f := by
    ext a b
    simp
  have hn (M : Matrix κ κ R) : (-M).map f = -M.map f := by
    ext a b
    simp
  have h1 : (1 : Matrix κ κ R).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
  have h0 : (0 : Matrix κ κ R).map f = 0 := Matrix.map_zero _ (map_zero f)
  induction j using Fin.cases with
  | zero => simp only [dblR, Fin.cons_zero, fromBlocks_map, hn, hs, h1, h0]
  | succ j =>
    induction j using Fin.cases with
    | zero => simp only [dblR, Fin.cons_succ, Fin.cons_zero, fromBlocks_map, hs, h1, h0]
    | succ j => simp only [dblR, Fin.cons_succ, fromBlocks_map, hn, hs, h0]

end Doubling

abbrev K1 := Fin 1 ⊕ Fin 1

abbrev K2 := K1 ⊕ K1

abbrev K3 := K2 ⊕ K2

def gi : GaussianInt := Zsqrtd.sqrtd

def L3G : Fin 7 → Matrix K3 K3 GaussianInt :=
  dblR gi (dblR gi (dblR gi fun _ => gi • (1 : Matrix (Fin 1) (Fin 1) GaussianInt)))

def e3F : Fin 8 → K3 :=
  ![.inl (.inl (.inl 0)),
    .inl (.inl (.inr 0)),
    .inl (.inr (.inl 0)),
    .inl (.inr (.inr 0)),
    .inr (.inl (.inl 0)),
    .inr (.inl (.inr 0)),
    .inr (.inr (.inl 0)),
    .inr (.inr (.inr 0))]

def e3I : K3 → Fin 8 :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (fun _ => 2) fun _ => 3))
    (Sum.elim (Sum.elim (fun _ => 4) fun _ => 5) (Sum.elim (fun _ => 6) fun _ => 7))

def e3 : Fin 8 ≃ K3 where
  toFun := e3F
  invFun := e3I
  left_inv := by decide
  right_inv := by decide

def octG : Fin 7 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![!![0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0],
    !![0, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0;
      0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1;
      0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0],
    !![0, 0, 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0],
    !![0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 1; 1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0;
      0, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 0, 0, -1, 0; 0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, -1, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 0;
      0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
      0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]]

def UG : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![-1, 0, 0, 0, 0, -1, 0, 0;
    -gi, 0, 0, 0, 0, gi, 0, 0;
    0, gi, 0, 0, gi, 0, 0, 0;
    0, -1, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0, -1, 0;
    0, 0, 0, gi, 0, 0, gi, 0;
    0, 0, gi, 0, 0, 0, 0, -gi;
    0, 0, 1, 0, 0, 0, 0, 1]

def VG : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![-1, gi, 0, 0, 0, 0, 0, 0;
    0, 0, -gi, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -gi, 1;
    0, 0, 0, 0, 1, -gi, 0, 0;
    0, 0, -gi, 1, 0, 0, 0, 0;
    -1, -gi, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, -gi, 0, 0;
    0, 0, 0, 0, 0, 0, gi, 1]

theorem UG_VG : UG * VG = (2 : GaussianInt) • 1 := by decide +kernel

theorem intertwine (j : Fin 7) :
    (octG j).map (Int.castRingHom GaussianInt) * UG = UG * (L3G j).submatrix e3 e3 := by
  revert j
  decide +kernel

end Bost.RealComplex
