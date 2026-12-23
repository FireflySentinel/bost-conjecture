module

public import Bost.Almost.DeRhamCorrectedCycleD
public import Bost.Almost.DeRhamHilbertCorrectionAmbient
public import Bost.Almost.DiracDualGraphTransport
public import Bost.Almost.DeRhamHilbertCycle
public import Bost.Almost.GraphShiftEquiv

@[expose] public section

noncomputable section
open Set MeasureTheory ContinuousLinearMap LinearPMap
open scoped ENNReal

namespace Bost.Lafforgue

section GraphCoordinates

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D : Submodule ℂ (X × X)} {U Z : Submodule ℂ (Y × Y)}

theorem unitCLE_conjugate_cancel (S : (X →L[ℂ] X)ˣ) (T : X →L[ℂ] X) (x : X) :
    unitCLE S ((S⁻¹.val*T*S.val) x) = T (unitCLE S x) :=
  (unitCLE S).apply_symm_apply (T (unitCLE S x))

theorem correctedGraph_coordinates (e : X ≃L[ℂ] Y) (H : D ≃L[ℂ] U) (J : U ≃L[ℂ] Z)
    (Sg : D ≃L[ℂ] D) (Sa : X ≃L[ℂ] X) (T W : X →L[ℂ] X) (W' : Y →L[ℂ] Y)
    (hH : ∀ y : D, (H y).val = (e y.val.1,e y.val.2))
    (hJ : ∀ y : U, (J y).val = (y.val.1,y.val.2+W' y.val.1))
    (hW : ∀ x : X, W' (e x)=e (W x))
    (h₁ : ∀ y : D, (Sg y).val.1=Sa y.val.1)
    (h₂ : ∀ y : D, (Sg y).val.2+W (Sg y).val.1=Sa (y.val.2+T y.val.1)) (x : U) :
    (J (H (Sg (H.symm x)))).val =
      (e (Sa (e.symm x.val.1)),e (Sa (e.symm (x.val.2+e (T (e.symm x.val.1)))))) := by
  let y := H.symm x
  have h : (H y).val=x.val := congrArg Subtype.val (H.apply_symm_apply x)
  rw [hH] at h
  have hx₁ : e.symm x.val.1=y.val.1 := by rw [← congrArg Prod.fst h,e.symm_apply_apply]
  have hx₂ : e.symm x.val.2=y.val.2 := by rw [← congrArg Prod.snd h,e.symm_apply_apply]
  change (J (H (Sg y))).val=_
  rw [hJ,hH]
  apply Prod.ext
  · rw [hx₁,h₁]
  · change e (Sg y).val.2+W' (e (Sg y).val.1)=_
    rw [_root_.map_add,e.symm_apply_apply,hx₁,hx₂,hW,← _root_.map_add,h₂]

theorem correctedGraph_mem_of_equiv (J : U ≃L[ℂ] Z) (S : Y ≃L[ℂ] Y) (B : Y →L[ℂ] Y)
    (hJ : ∀ u : U, (J u).val=(S u.val.1,S (u.val.2+B u.val.1))) (x y : Y) :
    (x,y) ∈ U ↔ (S x,S (y+B x)) ∈ Z := by
  constructor
  · intro h
    have he := (J ⟨(x,y),h⟩).property
    rwa [hJ] at he
  · intro h
    let z : Z := ⟨_,h⟩
    let w := J.symm z
    have he : (J w).val=z.val := congrArg Subtype.val (J.apply_symm_apply z)
    rw [hJ] at he
    have h₁ : w.val.1=x := S.injective (congrArg Prod.fst he)
    have h₂ : w.val.2+B w.val.1=y+B x := S.injective (congrArg Prod.snd he)
    rw [h₁,add_left_inj] at h₂
    have heq : w.val=(x,y) := Prod.ext h₁ h₂
    exact heq ▸ w.property

theorem correctedGraph_mem_of_step {D : Type*} [AddCommMonoid D] [Module ℂ D] [TopologicalSpace D]
    (vD : D → X × X) (U Z : Set (Y × Y)) (e : X ≃L[ℂ] Y) (Sa : X ≃L[ℂ] X) (T W : X →L[ℂ] X)
    (W' : Y →L[ℂ] Y) (Sg : D ≃L[ℂ] D)
    (hU : ∀ a b : X, (e a,e b) ∈ U ↔ ∃ d : D, vD d=(a,b))
    (hZ : ∀ a b : Y, (a,b) ∈ Z ↔ (a,b-W' a) ∈ U)
    (hW : ∀ x : X, W' (e x)=e (W x))
    (h₁ : ∀ d : D, (vD (Sg d)).1=Sa (vD d).1)
    (h₂ : ∀ d : D, (vD (Sg d)).2+W (vD (Sg d)).1=Sa ((vD d).2+T (vD d).1)) (x y : Y) :
    (x,y) ∈ U ↔ (e (Sa (e.symm x)),e (Sa (e.symm (y+e (T (e.symm x)))))) ∈ Z := by
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  have hb : e.symm (e b+e (T a))=b+T a := by rw [← _root_.map_add,e.symm_apply_apply]
  rw [e.symm_apply_apply,hb,hZ,hW,← _root_.map_sub,hU,hU]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨Sg d,Prod.ext ?_ ?_⟩
    · rw [h₁,hd]
    · have h := h₂ d
      rw [h₁,hd] at h
      exact eq_sub_of_add_eq h
  · rintro ⟨d',hd'⟩
    obtain ⟨d,rfl⟩ := Sg.surjective d'
    have ha : (vD d).1=a := Sa.injective ((h₁ d).symm.trans (congrArg Prod.fst hd'))
    have h := h₂ d
    rw [congrArg Prod.fst hd',congrArg Prod.snd hd',sub_add_cancel,ha] at h
    exact ⟨d,Prod.ext ha (add_right_cancel (Sa.injective h)).symm⟩

end GraphCoordinates

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) (n : ℕ)

local instance correctedHilbertExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "X" => C.wLp 0 2
local notation "D" => C.Edom 0 2
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
local instance correctedHilbertGraphComplete : CompleteSpace D := (C.testGraph 0 2).isClosed_topologicalClosure.completeSpace_coe

variable (hG : ‖((s/n:ℝ):ℂ) • C.rhoWedgeGraph (t:=0) (p:=2)*C.localKGraph (s:=0) hp‖ < 1)
    (hA : ‖((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp‖ < 1)

local notation "Sg" => unitCLE (C.deRhamCorrectionGraph (t:=0) (p:=2) hp s n hG)
local notation "Sa" => unitCLE (C.deRhamCorrectionAmbient (t:=0) (p:=2) hp s n hA)
local notation "T" => C.deRhamCorrectedT (t:=0) (p:=2) hp s n hA
local notation "e" => LinearIsometryEquiv.toContinuousLinearEquiv (C.wLpToLp 0 2)

def correctedHilbertGraph : (C.unweightedExteriorDerivative hs).graph ≃L[ℂ] (C.twistedExteriorDerivative hs).graph :=
  (((C.rightGraphToUnweighted hs).symm.trans Sg).trans (C.rightGraphToUnweighted hs)).trans (C.unweightedToTwistedGraph hs)

attribute [local irreducible] Edom testGraph deRhamCorrectionGraph deRhamCorrectionAmbient deRhamCorrectedT thetaGraphDifferential rhoWedgeOp

theorem correctedRight_second (hn : n≠0) (x : D) :
    ((Sg x).val.2+(s:ℂ) • C.rhoWedgeOp 0 2 (Sg x).val.1) = Sa (x.val.2+T x.val.1) := by
  have h₂ : Sg (C.deRhamCorrectedD (t:=0) (p:=2) hp s n hG x)=C.thetaGraphDifferential (t:=0) (p:=2) s (Sg x) := by
    delta Chart.deRhamCorrectedD
    exact unitCLE_conjugate_cancel _ (C.thetaGraphDifferential (t:=0) (p:=2) s) x
  have h₃ := C.deRhamCorrection_first (t:=0) (p:=2) hp s n hG hA (C.deRhamCorrectedD (t:=0) (p:=2) hp s n hG x)
  have h₄ := C.deRhamCorrectedD_first (t:=0) (p:=2) (by norm_num) hp s n hG hA hn x
  exact (C.thetaGraphDifferential_first (t:=0) (p:=2) s (Sg x)).symm.trans
    ((congrArg (fun v : D => v.val.1) h₂).symm.trans (h₃.trans (congrArg (fun v => Sa v) h₄)))

include hG in
theorem correctedHilbertGraph_mem (hn : n≠0) (x y : L2) : (x,y) ∈ (C.unweightedExteriorDerivative hs).graph ↔
    (C.correctedHilbertAmbient n hA x,C.correctedHilbertAmbient n hA (y+C.correctedHilbertRemainder n hA x)) ∈ (C.twistedExteriorDerivative hs).graph := by
  have hW (x : X) : C.unweightedDiracPerturbation (s:=s) (e x)=e ((s:ℂ) • C.rhoWedgeOp 0 2 x) := by
    change (s:ℂ) • e (C.rhoWedgeOp 0 2 ((e).symm (e x))) = _
    rw [(e).symm_apply_apply,_root_.map_smul]
  have hU (a b : X) : (e a,e b) ∈ (C.unweightedExteriorDerivative hs).graph ↔ ∃ d : D, d.val=(a,b) :=
    (C.rightGraphToUnweighted_mem hs a b).trans
      ⟨fun h => ⟨⟨(a,b),h⟩,rfl⟩,fun ⟨d,hd⟩ => hd ▸ d.2⟩
  have h₁ : ∀ d : D, (Sg d).val.1=Sa d.val.1 := fun d =>
    C.deRhamCorrection_first (t:=0) (p:=2) hp s n hG hA d
  have h₂ : ∀ d : D, (Sg d).val.2+((s:ℂ) • C.rhoWedgeOp 0 2) (Sg d).val.1=Sa (d.val.2+T d.val.1) :=
    fun d => C.correctedRight_second n hG hA hn d
  exact correctedGraph_mem_of_step (fun d : D => d.val)
    (C.unweightedExteriorDerivative hs).graph (C.twistedExteriorDerivative hs).graph
    (C.wLpToLp 0 2).toContinuousLinearEquiv Sa T ((s:ℂ) • C.rhoWedgeOp 0 2)
    (C.unweightedDiracPerturbation (s:=s)) Sg hU (C.twistedExteriorDerivative_graph_iff hs) hW h₁ h₂ x y

end Chart

end Bost.Lafforgue
