module

public import Bost.Lafforgue.Poincare.EquivariantPointCompact

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

section Graph

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def AnticommutatorOn (D : Submodule ℂ (X × X)) (S B : X →L[ℂ] X) : Prop :=
  ∀ x ∈ D, (S x.1,B x.1-S x.2) ∈ D

def CommutatorOn (D : Submodule ℂ (X × X)) (M B : X →L[ℂ] X) : Prop :=
  ∀ x ∈ D, (M x.1,M x.2+B x.1) ∈ D

theorem AnticommutatorOn.sub {D : Submodule ℂ (X × X)} {S T B C' : X →L[ℂ] X}
    (hS : AnticommutatorOn D S B) (hT : AnticommutatorOn D T C') : AnticommutatorOn D (S-T) (B-C') := by
  intro x hx
  have h := D.sub_mem (hS x hx) (hT x hx)
  have he : (S x.1,B x.1-S x.2) - (T x.1,C' x.1-T x.2) = ((S-T) x.1,(B-C') x.1-(S-T) x.2) := by
    apply Prod.ext
    · rfl
    · change B x.1-S x.2-(C' x.1-T x.2) = _
      simp only [sub_apply]
      abel
  exact he ▸ h

theorem AnticommutatorOn.conj {D : Submodule ℂ (X × X)} {M Mi A B Bi : X →L[ℂ] X}
    (hMi : ∀ x, Mi (M x) = x) (hM : CommutatorOn D M B) (hMiD : CommutatorOn D Mi Bi)
    (hA : AnticommutatorOn D A (ContinuousLinearMap.id ℂ X)) :
    AnticommutatorOn D (Mi.comp (A.comp M)) (ContinuousLinearMap.id ℂ X + Bi.comp (A.comp M) - Mi.comp (A.comp B)) := by
  intro x hx
  have h := hMiD _ (hA _ (hM x hx))
  change (Mi (A (M x.1)), Mi (M x.1-A (M x.2+B x.1)) + Bi (A (M x.1))) ∈ D at h
  rw [map_add,map_sub,map_add,hMi] at h
  have he : (Mi (A (M x.1)), x.1 - (Mi (A (M x.2)) + Mi (A (B x.1))) + Bi (A (M x.1))) =
      ((Mi.comp (A.comp M)) x.1,(ContinuousLinearMap.id ℂ X + Bi.comp (A.comp M) - Mi.comp (A.comp B)) x.1-(Mi.comp (A.comp M)) x.2) := by
    apply Prod.ext
    · rfl
    · simp only [ContinuousLinearMap.comp_apply,add_apply,sub_apply,ContinuousLinearMap.id_apply]
      abel
  exact he ▸ h

theorem AnticommutatorOn.conj_difference {D : Submodule ℂ (X × X)} {M Mi A J B Bi : X →L[ℂ] X}
    (hMi : ∀ x, Mi (M x) = x) (hM : CommutatorOn D M B) (hMiD : CommutatorOn D Mi Bi)
    (hA : AnticommutatorOn D A (ContinuousLinearMap.id ℂ X)) (hJ : AnticommutatorOn D J (ContinuousLinearMap.id ℂ X)) :
    AnticommutatorOn D (Mi.comp (A.comp M)-J) (Bi.comp (A.comp M) - Mi.comp (A.comp B)) := by
  have h := (AnticommutatorOn.conj hMi hM hMiD hA).sub hJ
  have he : ContinuousLinearMap.id ℂ X + Bi.comp (A.comp M) - Mi.comp (A.comp B) - ContinuousLinearMap.id ℂ X =
      Bi.comp (A.comp M) - Mi.comp (A.comp B) := by abel
  rwa [he] at h

theorem AnticommutatorOn.conj_chain {D : Submodule ℂ (X × X)} {M Mi J : X →L[ℂ] X}
    (hMi : ∀ x, Mi (M x) = x) (hM : ∀ x ∈ D, (M x.1,M x.2) ∈ D) (hMiD : ∀ x ∈ D, (Mi x.1,Mi x.2) ∈ D)
    (hJ : AnticommutatorOn D J (ContinuousLinearMap.id ℂ X)) :
    AnticommutatorOn D (Mi.comp (J.comp M)) (ContinuousLinearMap.id ℂ X) := by
  intro x hx
  have h := hMiD _ (hJ _ (hM x hx))
  change (Mi (J (M x.1)), Mi (M x.1-J (M x.2))) ∈ D at h
  rw [map_sub,hMi] at h
  exact h

theorem AnticommutatorOn.sandwich {D : Submodule ℂ (X × X)} {S B P C' : X →L[ℂ] X}
    (hS : AnticommutatorOn D S B) (hP : CommutatorOn D P C') :
    AnticommutatorOn D (P.comp (S.comp P)) (P.comp (B.comp P) + C'.comp (S.comp P) - P.comp (S.comp C')) := by
  intro x hx
  have h := hP _ (hS _ (hP x hx))
  change (P (S (P x.1)), P (B (P x.1)-S (P x.2+C' x.1)) + C' (S (P x.1))) ∈ D at h
  rw [map_add,map_sub,map_add] at h
  have he : (P (S (P x.1)), P (B (P x.1)) - (P (S (P x.2)) + P (S (C' x.1))) + C' (S (P x.1))) =
      ((P.comp (S.comp P)) x.1,(P.comp (B.comp P) + C'.comp (S.comp P) - P.comp (S.comp C')) x.1-(P.comp (S.comp P)) x.2) := by
    apply Prod.ext
    · rfl
    · simp only [ContinuousLinearMap.comp_apply,add_apply,sub_apply]
      abel
  exact he ▸ h

theorem AnticommutatorOn.finite_sandwich {D : Submodule ℂ (X × X)} {S B F G L R : X →L[ℂ] X}
    (hS : AnticommutatorOn D S B) (hF : ∀ x, (F x,L x) ∈ D) (hG : ∀ x ∈ D, G x.2 = R x.1) :
    AnticommutatorOn D (S-F.comp (S.comp G)) (B-(L.comp (S.comp G)+F.comp (S.comp R))) := by
  apply hS.sub
  intro x hx
  have h := hF (S (G x.1))
  have he : (L.comp (S.comp G)+F.comp (S.comp R)) x.1-(F.comp (S.comp G)) x.2 = L (S (G x.1)) := by
    simp only [ContinuousLinearMap.comp_apply,add_apply,hG x hx,add_sub_cancel_right]
  rw [he]
  exact h

end Graph

end Bost.Lafforgue
