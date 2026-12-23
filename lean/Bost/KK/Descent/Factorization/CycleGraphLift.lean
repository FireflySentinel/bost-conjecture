module

public import Bost.KK.Descent.Factorization.CycleGraphData
public import Bost.KK.Descent.Factorization.Matrix2Map

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X X' Y Y' : Obj.{u} 𝕜 G}
  (c : X.Cycle Y) (d : X'.Cycle Y') (f : EquivHom X X')

local notation "D" => c.E.hilbert.adjointable
local notation "D'" => d.E.hilbert.adjointable
local notation "K" => compact (Matrix2.E X)

set_option backward.isDefEq.respectTransparency false

local instance cycleGraphLiftCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleGraphLiftTargetCStar : Fact (IsCStar 𝕜 Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩
local instance cycleGraphLiftRealAlgebra : NormedAlgebra ℝ ↥D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleGraphLiftTargetRealAlgebra : NormedAlgebra ℝ ↥D' := NormedAlgebra.restrictScalars ℝ 𝕜 _

namespace CycleGraphMapData

variable {c d f} (H : CycleGraphMapData c d f)

theorem amp_liftedProjection_mul (i : Fin 2) (T : D) :
    H.amp (liftedProjection c i * T) = liftedProjection d i * H.amp T := by
  by_cases hi : i=0
  · have hc : liftedProjection c i = evenProjection c := ite_eq_left hi
    have hd : liftedProjection d i = evenProjection d := ite_eq_left hi
    calc
      _ = H.amp (evenProjection c*T) := congrArg (fun z : D => H.amp (z*T)) hc
      _ = evenProjection d*H.amp T := H.left T
      _ = _ := congrArg (fun z : D' => z*H.amp T) hd.symm
  · have hc : liftedProjection c i = 1-evenProjection c := ite_eq_right hi
    have hd : liftedProjection d i = 1-evenProjection d := ite_eq_right hi
    calc
      _ = H.amp ((1-evenProjection c)*T) := congrArg (fun z : D => H.amp (z*T)) hc
      _ = H.amp (T-evenProjection c*T) := congrArg (fun z : D => H.amp z) (by rw [sub_mul,one_mul])
      _ = H.amp T-H.amp (evenProjection c*T) := map_sub H.amp T (evenProjection c*T)
      _ = H.amp T-evenProjection d*H.amp T := congrArg (fun z : D' => H.amp T-z) (H.left T)
      _ = (1-evenProjection d)*H.amp T := by rw [sub_mul,one_mul]
      _ = _ := congrArg (fun z : D' => z*H.amp T) hd.symm

theorem amp_mul_liftedSwitch (i j : Fin 2) (T : D) :
    H.amp (T * liftedSwitch c i j) = H.amp T * liftedSwitch d i j := by
  by_cases h : i=j
  · have hc : liftedSwitch c i j = 1 := ite_eq_left h
    have hd : liftedSwitch d i j = 1 := ite_eq_left h
    calc
      _ = H.amp (T*1) := congrArg (fun z : D => H.amp (T*z)) hc
      _ = H.amp T := congrArg (fun z : D => H.amp z) (mul_one T)
      _ = H.amp T*1 := (mul_one _).symm
      _ = _ := congrArg (fun z : D' => H.amp T*z) hd.symm
  · have hc : liftedSwitch c i j = c.operator := ite_eq_right h
    have hd : liftedSwitch d i j = d.operator := ite_eq_right h
    calc
      _ = H.amp (T*c.operator) := congrArg (fun z : D => H.amp (T*z)) hc
      _ = H.amp T*d.operator := H.operator T
      _ = _ := congrArg (fun z : D' => H.amp T*z) hd.symm

theorem amp_liftedEntry (i j : Fin 2) (a : X.alg.carrier) :
    H.amp (liftedEntry c i j a) = liftedEntry d i j (f.toHom a) := by
  calc
    _ = H.amp ((liftedProjection c i * repHom c a) * liftedSwitch c i j) :=
      congrArg (fun z : D => H.amp z) (liftedEntry_apply c i j a)
    _ = H.amp (liftedProjection c i * repHom c a) * liftedSwitch d i j := H.amp_mul_liftedSwitch i j _
    _ = (liftedProjection d i * H.amp (repHom c a)) * liftedSwitch d i j :=
      congrArg (fun z : D' => z * liftedSwitch d i j) (H.amp_liftedProjection_mul i (repHom c a))
    _ = _ := by rw [H.rep, liftedEntry_apply]

theorem amp_liftMatrix (T : K) : H.amp (liftMatrix c T) = liftMatrix d ((matrix2Map f).toHom T) := by
  calc
    _ = H.amp (∑ i : Fin 2, ∑ j : Fin 2, liftedEntry c i j (Matrix2.entry X T i j)) :=
      congrArg (fun z : D => H.amp z) (liftMatrix_apply c T)
    _ = ∑ i : Fin 2, ∑ j : Fin 2, H.amp (liftedEntry c i j (Matrix2.entry X T i j)) := by
      simp only [map_sum]
    _ = ∑ i : Fin 2, ∑ j : Fin 2, liftedEntry d i j (Matrix2.entry X' ((matrix2Map f).toHom T) i j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [matrix2Map_entry]
      exact H.amp_liftedEntry i j (Matrix2.entry X T i j)
    _ = _ := (liftMatrix_apply d ((matrix2Map f).toHom T)).symm

end CycleGraphMapData

end Bost.KK.Factorization
