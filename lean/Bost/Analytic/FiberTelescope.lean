module

public import Bost.Analytic.EventualTelescope

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped BigOperators

namespace Bost.Analytic.Approximation

universe u v u' v'


variable {C : Type u} [Category.{v} C] [Preadditive C]


namespace Sequence

variable [HasCountableCoproducts C] {A B : C} (T : Sequence A)

def evaluate : (∐ T.X) ⟶ A := Sigma.desc T.e

theorem shift_evaluate : telescopeMap T.X T.r ≫ T.evaluate = 0 := by
  apply Sigma.hom_ext
  intro n
  simp only [telescopeMap, sub_comp, comp_sub, Category.id_comp, Category.assoc,
    telescopeShift, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, comp_zero, sub_eq_zero, evaluate]
  exact (T.comm n).symm

variable {E : Type u'} [Category.{v'} E] [Preadditive E]
    (F : C ⥤ E) [F.Additive] [PreservesColimitsOfShape (Discrete ℕ) F]

theorem split_iso {m : ℕ} (hs : T.SplitAfter F m) (g : (∐ T.X) ⟶ B)
    (hz : telescopeMap T.X T.r ≫ g = 0)
    (hepi : Mono (F.map (telescopeMap T.X T.r)) → Epi (F.map g))
    (f : B ⟶ A) (hf : g ≫ f = T.evaluate) : IsIso (F.map f) := by
  obtain ⟨σ,hσ⟩ := hs
  let j := fun n => F.map (Sigma.ι T.X n)
  let p := fun n => F.map (T.e n)
  let ρ := fun n => F.map (T.r n)
  let d := F.map (telescopeMap T.X T.r)
  have hJ : IsColimit (Cofan.mk (F.obj (∐ T.X)) j) :=
    (Cofan.isColimitMapCoconeEquiv F T.X _).toFun
      (isColimitOfPreserves F (coproductIsCoproduct T.X))
  have hp (n : ℕ) : ρ n ≫ p (n+1) = p n := by
    rw [show ρ n = F.map (T.r n) from rfl, show p (n+1) = F.map (T.e (n+1)) from rfl,
      ← F.map_comp,T.comm]
  have hd (n : ℕ) : j n ≫ d = j n - ρ n ≫ j (n + 1) := by
    change F.map (Sigma.ι T.X n) ≫ F.map (telescopeMap T.X T.r) =
      F.map (Sigma.ι T.X n) - F.map (T.r n) ≫ F.map (Sigma.ι T.X (n + 1))
    rw [← F.map_comp, ← F.map_comp, ← F.map_sub, telescopeMap, comp_sub, Category.comp_id,
      telescopeShift, Sigma.ι_comp_desc]
  have hk (n : ℕ) : j n ≫ F.map g ≫ F.map f = p n := by
    change F.map (Sigma.ι T.X n) ≫ F.map g ≫ F.map f = F.map (T.e n)
    rw [← F.map_comp, hf, ← F.map_comp, evaluate, Sigma.ι_comp_desc]
  exact isIso_splitTelescope j hJ ρ p σ m (fun n hn => (hσ n hn).1) hp
    (fun n hn => (hσ n hn).2) d hd (v := F.map g)
    (by rw [← F.map_comp, hz, F.map_zero]) hepi (F.map f) hk

end Sequence

end Bost.Analytic.Approximation
