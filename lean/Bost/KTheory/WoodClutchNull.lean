module

public import Bost.KTheory.WoodClutchTransportCore
public import Bost.KTheory.ProjectionClutch

@[expose] public section
noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Analytic
open Bost.KTheory.WoodProjection Bost.KTheory.WoodClutchProjection Bost.KTheory.WoodClutchTransport

namespace Bost.KTheory.WoodClutchNull

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency true

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]

abbrev upperIndices (ι : Type) (n : ℕ) := (width ι ⊕ width ι)⊕Fin n

def extensionHomeo (T : Type) [TopologicalSpace T] :
    I × ((T⊕Unit)×I) ≃ₜ (I×(T×I))⊕(I×(Unit×I)) :=
  ((Homeomorph.refl I).prodCongr Homeomorph.sumProdDistrib).trans Homeomorph.prodSumDistrib

def woodUnitPad (n : ℕ) (z t : I) (p : Proj A ι) :
    (Matrix (upperIndices ι n⊕upperIndices ι n) (upperIndices ι n⊕upperIndices ι n) (Cplx A))ˣ :=
  paddedUnit (A:=Cplx A) (τ:=width ι⊕width ι) (Fin n) (woodClutchUnit z t p)

theorem continuous_woodUnitPad (n : ℕ) : Continuous fun w : I×(I×Proj A ι) => woodUnitPad n w.1 w.2.1 w.2.2 :=
  (continuous_paddedUnit (A:=Cplx A) (τ:=width ι⊕width ι) (Fin n)).comp continuous_woodClutchUnit

omit [CompleteSpace A] in
@[simp] theorem woodUnitPad_zero (n : ℕ) (z : I) (p : Proj A ι) : woodUnitPad n z 0 p=1 := by
  unfold woodUnitPad; rw [woodClutchUnit_zero,paddedUnit_one]

omit [CompleteSpace A] in
@[simp] theorem woodUnitPad_ref (n : ℕ) (z t : I) : woodUnitPad n z t (reference A ι)=1 := by
  unfold woodUnitPad; rw [woodClutchUnit_ref,paddedUnit_one]

omit [CompleteSpace A] in
theorem woodUnitPad_intertwines (n : ℕ) (z t : I) (p : Proj A ι) :
    (woodUnitPad n z t p).val * Bost.Spec.base (upperIndices ι n) (Cplx A) =
      (blockSum (clutchDifference z t p) (reference (Cplx A) (Fin n))).val * (woodUnitPad n z t p).val :=
  paddedUnit_intertwines_aux _ _ (woodClutchUnit_conjugation _ _ _)

theorem woodUnitPad_fixed (n : ℕ) (z t : I) (p : Proj A ι) (hz : z=0∨z=1) :
    (conjugateAlg (A:=A)).toRingHom.mapMatrix (woodUnitPad n z t p).val=(woodUnitPad n z t p).val :=
  paddedUnit_fixed (κ:=Fin n) _ _ (woodClutchUnit_fixed z t p hz)

omit [Fintype N] in
theorem halfClutchNull (p : Cubes A ι N) (n : ℕ)
    (F : I × (I × ((N→I)×I)) → Proj (Cplx A) (upperIndices ι n)) (hFc : Continuous F)
    (hF₀ : ∀ t x z, F (0,t,(x,z))=blockSum (clutchDifference z t (p x)) (reference (Cplx A) (Fin n)))
    (hF₁ : ∀ t x z, F (1,t,(x,z))=reference (Cplx A) _)
    (hFbot : ∀ s x z, F (s,0,(x,z))=reference (Cplx A) _)
    (hFtop : ∀ s x z, F (s,1,(x,z))=reference (Cplx A) _)
    (hFb : ∀ s t x z, x∈Cube.boundary N → F (s,t,(x,z))=reference (Cplx A) _)
    (hFreal : ∀ s t x z, z=0∨z=1 → onProj conjugateUnit (F (s,t,(x,z)))=F (s,t,(x,z))) :
    ∃ J : C(I×(((N→I)⊕Unit)×I),(Matrix (upperIndices ι n) (upperIndices ι n) (Cplx A))ˣ),
      (∀ x z, (J (0,x,z)).val = (woodUnitPad n z 1 (Sum.elim p (fun _ : Unit => reference A ι) x)).val.toBlocks₁₁) ∧
      (∀ x z, J (1,x,z)=1) ∧
      (∀ x∈Cube.boundary N,∀ s z,J (s,.inl x,z)=J (s,.inr (),z)) ∧
      (∀ s x z,z=0∨z=1 → (conjugateAlg (A:=A)).toRingHom.mapMatrix (J (s,x,z)).val=(J (s,x,z)).val) := by
  let κ := upperIndices ι n
  let ZZ := (N→I)×I
  let MF := Matrix (κ⊕κ) (κ⊕κ) (Cplx A)
  let R := Matrix κ κ (Cplx A)
  let FF : C(I×(I×ZZ),MF) := ⟨fun w => (F w).val,hFc.subtype_val⟩
  have hFF (w : I×(I×ZZ)) : FF w * FF w=FF w := (F w).property
  have hbot (s : I) (w : ZZ) : FF (s,0,w)=Bost.Spec.base κ (Cplx A) := congrArg Subtype.val (hFbot s w.1 w.2)
  have htop (s : I) (w : ZZ) : FF (s,1,w)=Bost.Spec.base κ (Cplx A) := congrArg Subtype.val (hFtop s w.1 w.2)
  have hend (t : I) (w : ZZ) : FF (1,t,w)=Bost.Spec.base κ (Cplx A) := congrArg Subtype.val (hF₁ t w.1 w.2)
  let uArg : I×ZZ → I×(I×Proj A ι) := fun w => (w.2.2,w.1,p w.2.1)
  have huArg : Continuous uArg := continuous_snd.snd.prodMk (continuous_fst.prodMk (p.val.continuous.comp continuous_snd.fst))
  have hUcont := (continuous_woodUnitPad (A:=A) (ι:=ι) n).comp huArg
  let U : C(I×ZZ,MFˣ) := ⟨(fun w : I×(I×Proj A ι) => woodUnitPad n w.1 w.2.1 w.2.2) ∘ uArg,hUcont⟩
  have hU₀ (w : ZZ) : U (0,w)=1 := by change woodUnitPad n w.2 0 (p w.1)=1; rw [woodUnitPad_zero]
  have hU (w : I×ZZ) : (U w).val * Bost.Spec.base κ (Cplx A) = FF (0,w) * (U w).val := by
    change (woodUnitPad n w.2.2 w.1 (p w.2.1)).val * _ = (F (0,w)).val * _
    rw [hF₀]
    exact woodUnitPad_intertwines _ _ _ _
  let S : Set ZZ := {w | w.1∈Cube.boundary N}
  have hFS (w : ZZ) (hw : w∈S) (s t : I) : FF (s,t,w)=Bost.Spec.base κ (Cplx A) := congrArg Subtype.val (hFb s t w.1 w.2 hw)
  have hUS (w : ZZ) (hw : w∈S) (t : I) : U (t,w)=1 := by
    change woodUnitPad n w.2 t (p w.1)=1
    have he : p w.1=reference A ι := p.property w.1 hw
    exact (congrArg (woodUnitPad n w.2 t) he).trans (woodUnitPad_ref n w.2 t)
  let Tfix : Set ZZ := {w | w.2=0∨w.2=1}
  let c := (conjugateAlg (A:=A)).toRingHom
  have hFFreal (w : ZZ) (hw : w∈Tfix) (s t : I) : c.mapMatrix (FF (s,t,w))=FF (s,t,w) := congrArg Subtype.val (hFreal s t w.1 w.2 hw)
  have hUreal (w : ZZ) (hw : w∈Tfix) (t : I) : c.mapMatrix (U (t,w)).val=(U (t,w)).val := by
    change c.mapMatrix (woodUnitPad n w.2 t (p w.1)).val = _
    exact woodUnitPad_fixed n w.2 t (p w.1) hw
  obtain ⟨J,hJ₀,hJ₁,hJS,hJreal⟩ := projection_clutch_null_fixed FF hFF hbot htop hend U hU₀ hU S hFS hUS c Tfix hFFreal hUreal
  let E : (I×ZZ)⊕(I×(Unit×I)) → Rˣ := Sum.elim J (fun _ => 1)
  have hE : Continuous E := by
    apply continuous_sum_dom.mpr
    exact ⟨J.continuous,continuous_const⟩
  let JJ : C(I×(((N→I)⊕Unit)×I),Rˣ) := ⟨E ∘ extensionHomeo (N→I),hE.comp (extensionHomeo _).continuous⟩
  refine ⟨JJ,?_,?_,?_,?_⟩
  · intro x z
    rcases x with x|⟨⟩
    · exact congrArg Units.val (hJ₀ (x,z))
    · change (1:R) = (woodUnitPad n z 1 (reference A ι)).val.toBlocks₁₁
      rw [woodUnitPad_ref]
      apply Matrix.ext
      intro i j
      change (1:Matrix κ κ (Cplx A)) i j = (1:Matrix (κ⊕κ) (κ⊕κ) (Cplx A)) (.inl i) (.inl j)
      by_cases he : i=j <;> simp [Matrix.one_apply,he]
  · intro x z; rcases x with x|⟨⟩; exact hJ₁ (x,z); rfl
  · intro x hx s z; exact hJS (x,z) hx s
  · intro s x z hz; rcases x with x|⟨⟩; exact hJreal (x,z) hz s; exact map_one _

end Bost.KTheory.WoodClutchNull
