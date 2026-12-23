module

public import Bost.KK.Bott11.Plane.DiracSquare

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

theorem product_of_resolvent {V : Type*} [AddCommGroup V] [Module ℝ V] (Q Qt R Rt : V → V) (s : ℝ)
    (h1 : ∀ y, Q (y - s • Qt y) = Qt y) (h2 : ∀ y, Rt y = R (y - s • Qt y))
    (h3 : ∀ w, R (R w) = Q w - Q (Q w)) (h4 : ∀ y, Qt (Q y) = Q (Qt y))
    (hQ : ∀ y z, Q (y - s • z) = Q y - s • Q z) (y : V) :
    R (Rt y) = Q y - (1 + s) • Qt (Q y) := by
  have h := h1 y
  rw [hQ] at h
  rw [h2, h3, h1, h4, sub_eq_iff_eq_add.mp h, add_smul, one_smul]
  abel

attribute [local irreducible] diracQ diracR

theorem diracR_one_R (t : ℝ) (y : HS ℝ) :
    diracR 1 zero_lt_one (diracR (lam t) (lam_pos t) y) =
      diracQ 1 zero_lt_one y -
        (1 + t ^ 2) • diracQ (lam t) (lam_pos t) (diracQ 1 zero_lt_one y) :=
  product_of_resolvent (fun y => diracQ 1 zero_lt_one y)
    (fun y => diracQ (lam t) (lam_pos t) y) (fun y => diracR 1 zero_lt_one y)
    (fun y => diracR (lam t) (lam_pos t) y) (t ^ 2)
    (fun y => DFunLike.congr_fun (diracQ_resolvent t) y)
    (fun y => (DFunLike.congr_fun (diracR_resolvent t) y).symm)
    (fun w => DFunLike.congr_fun diracR_square w)
    (fun y => DFunLike.congr_fun (diracQ_commute _ _ _ _) y)
    (fun y z => by rw [map_sub, map_smul]) y

end Bost.KK.Bott11.Plane
