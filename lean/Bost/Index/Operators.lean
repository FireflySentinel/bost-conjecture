module

public import Bost.Index.Coefficients
public import Bost.Index.RemaindersAnalytic
public import Bost.An.Ops.Kernels

@[expose] public section

noncomputable section

namespace Bost.Index

open Bost.An Bost.An.Gr

namespace Setting

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (S : Setting G X Gh 𝒟)

def series (B : ℝ) (a : ℕ → Form X ℝ) (f : Form X 𝒟) : Form X 𝒟 :=
  fun b v => gsum fun m => S.T m B (a m) f b v

def Q (f : Form X 𝒟) : Form X 𝒟 := S.D f + S.series 9 (fun m => cut Kernel.cut m (S.coeffW m)) f

def R (f : Form X 𝒟) : Form X 𝒟 := -S.series 9 (S.coeffC Kernel.cut) f

def SR (f : Form X 𝒟) : Form X 𝒟 := S.Q (S.R f)

end Setting

end Bost.Index
