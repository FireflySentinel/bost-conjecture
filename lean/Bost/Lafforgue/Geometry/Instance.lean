module

public import Bost.Lafforgue.Poincare.Chart
public import Bost.Lafforgue.Geometry.FrameDeriv
public import Bost.Lafforgue.Geometry.Jacobi

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open Set Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.SymGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def chart (S : SymGroup ι) : Chart S.V ↥S.G where
  frame := S.frameV
  frame_zero := frameV_zero
  contDiff_frame := contDiff_frameV
  contDiff_frame_symm := contDiff_frameV_symm
  frame_self := frameV_self
  frame_deriv_le := S.frameV_deriv_le
  dist := S.distV
  dist_self A := pdist_self _
  dist_comm A B := pdist_comm (valL_symm A) (valL_symm B)
  dist_triangle A B C := pdist_triangle (valL_symm A) (valL_symm B) (valL_symm C)
  eq_of_dist_eq_zero A B h := ext_valL (eq_of_pdist_eq_zero (valL_symm A) (valL_symm B) h)
  dist_zero_left A := by
    change pdist (S.valL 0) (S.valL A) = ‖A‖
    rw [map_zero, pdist_zero_left (valL_symm A), norm_valL]
  continuous_dist := continuous_distV
  contDiff_dist_sq := contDiff_distV_sq
  continuous_smul := continuous_smulV
  contDiff_smul g := contDiff_smulV g
  norm_frame_fderiv_smul := norm_frameV_fderiv_smul
  frame_fderiv_smul_lip := frameV_fderiv_smul_lip
  dist_smul := distV_smul
  sec := S.sec
  continuous_sec := continuous_sec
  sec_smul_zero := sec_smul_zero
  geod := S.geodV
  contDiff_geod := contDiff_geodV
  geod_zero_left := geodV_zero_left
  smul_geod := smul_geodV
  geod_symm := geodV_symm
  dist_geod u x s t _ _ := distV_geodV u x s t
  dist_geod_geod_le x u v t ht := distV_geodV_geodV_le x u v ht
  curv := 2
  curv_pos := two_pos
  norm_frame_smul_le A t ht := norm_frameV_smul_le A ht
  norm_frame_smul_symm_le A t ht hA := norm_frameV_smul_symm_le A ht hA
  norm_frame_deriv_geod := norm_frameV_deriv_geodV
  radial_close := radial_closeV
  jacobi_close := jacobi_closeV

end Bost.Lafforgue.SymGroup
