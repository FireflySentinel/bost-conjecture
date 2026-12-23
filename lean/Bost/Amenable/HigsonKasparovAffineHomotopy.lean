module

public import Bost.Amenable.HigsonKasparovAffineStrongContinuity
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public noncomputable section

open Topology Filter ContinuousLinearMap
open scoped unitInterval

namespace Bost.Amenable.HigsonKasparov

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Group G]
    (A : AffineData H G)

def linearTranslationAut : G →* MulAut (Multiplicative H) where
  toFun g := (A.linear g).toLinearEquiv.toAddEquiv.toMultiplicative
  map_one' := MulEquiv.ext fun x => by
    change Multiplicative.ofAdd (A.linear 1 x.toAdd)=x
    rw [map_one]
    rfl
  map_mul' g h := MulEquiv.ext fun x => by
    change Multiplicative.ofAdd (A.linear (g*h) x.toAdd)=
      Multiplicative.ofAdd (A.linear g (A.linear h x.toAdd))
    rw [map_mul]
    rfl

abbrev AffineMotion := Multiplicative H ⋊[linearTranslationAut A] G

def motionCoordinates : AffineMotion A ≃ H × G where
  toFun x := (x.left.toAdd,x.right)
  invFun x := ⟨Multiplicative.ofAdd x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def motionAffineData : AffineData H (AffineMotion A) where
  linear := A.linear.comp SemidirectProduct.rightHom
  cocycle g := g.left.toAdd
  cocycle_mul g h := by
    change g.left.toAdd+A.linear g.right h.left.toAdd =
      A.linear g.right h.left.toAdd+g.left.toAdd
    exact add_comm _ _

def scaleCocycle (s : ℝ) : AffineData H G where
  linear := A.linear
  cocycle g := s • A.cocycle g
  cocycle_mul g h := by
    rw [A.cocycle_mul,smul_add,map_smul]

def scaledMotion (s : ℝ) : G →* AffineMotion A where
  toFun g := ⟨Multiplicative.ofAdd (s • A.cocycle g),g⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd (s • A.cocycle 1)=Multiplicative.ofAdd 0
      rw [cocycle_one,smul_zero]
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd (s • A.cocycle (g*h))=
        Multiplicative.ofAdd (s • A.cocycle g+A.linear g (s • A.cocycle h))
      rw [A.cocycle_mul,smul_add,map_smul]
      exact congrArg Multiplicative.ofAdd (add_comm _ _)
    · rfl

variable [TopologicalSpace G]

instance motionTopology : TopologicalSpace (AffineMotion A) :=
  TopologicalSpace.induced (motionCoordinates A) inferInstance

theorem continuous_motionCoordinates : Continuous (motionCoordinates A) :=
  continuous_induced_dom

theorem continuous_linearMotion (hlinear : ∀ x, Continuous fun g => A.linear g x) :
    Continuous (fun p : G × H => A.linear p.1 p.2) :=
  Bost.Analytic.continuous_uncurry_isometric (fun g x => A.linear g x)
    (fun g => (A.linear g).isometry) hlinear

theorem motionTopologicalGroup [IsTopologicalGroup G]
    (hlinear : ∀ x, Continuous fun g => A.linear g x) :
    IsTopologicalGroup (AffineMotion A) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have hl := (continuous_motionCoordinates A).comp
      (continuous_fst : Continuous (Prod.fst : AffineMotion A × AffineMotion A → AffineMotion A))
    have hr := (continuous_motionCoordinates A).comp
      (continuous_snd : Continuous (Prod.snd : AffineMotion A × AffineMotion A → AffineMotion A))
    change Continuous (fun p : AffineMotion A × AffineMotion A =>
      (p.1.left.toAdd+A.linear p.1.right p.2.left.toAdd,p.1.right*p.2.right))
    exact (hl.fst.add ((continuous_linearMotion A hlinear).comp (hl.snd.prodMk hr.fst))).prodMk
      (hl.snd.mul hr.snd)
  continuous_inv := by
    apply continuous_induced_rng.mpr
    have h := continuous_motionCoordinates A
    change Continuous (fun p : AffineMotion A => (A.linear p.right⁻¹ (-p.left.toAdd),p.right⁻¹))
    exact ((continuous_linearMotion A hlinear).comp (h.snd.inv.prodMk h.fst.neg)).prodMk h.snd.inv

theorem continuous_scaledMotion (hcocycle : Continuous A.cocycle) :
    Continuous (fun p : I × G => scaledMotion A p.1.val p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : I × G => (p.1.val • A.cocycle p.2,p.2))
  exact (((continuous_subtype_val.comp continuous_fst).smul (hcocycle.comp continuous_snd))).prodMk
    continuous_snd

private theorem hilbertStageInclude_transport {P Q : FiniteAffineStage H} (e : P=Q)
    (f : finiteAffineAlg P) :
    hilbertStageInclude H P f=hilbertStageInclude H Q (e ▸ f) := by
  subst Q
  rfl

omit [TopologicalSpace G] in
theorem scaledMotion_action (s : ℝ) (g : G) (x : HilbertAlgebra H) :
    hilbertAlgebraAction (motionAffineData A) (scaledMotion A s g) x =
      hilbertAlgebraAction (scaleCocycle A s) g x := by
  let D := motionAffineData A
  let S := scaleCocycle A s
  let p := scaledMotion A s g
  have ha : affineIsometry D p = affineIsometry S g := by
    apply AffineIsometryEquiv.ext
    intro v
    simp only [affineIsometry_apply,D,S,p,motionAffineData,scaleCocycle,MonoidHom.comp_apply]
    rfl
  have h : (fun x => hilbertAlgebraAction D p x) = fun x => hilbertAlgebraAction S g x :=
    Continuous.ext_on (dense_hilbertStageIncludes H) ((hilbertAlgebraAction D).continuous p)
      ((hilbertAlgebraAction S).continuous g) fun y hy => by
        obtain ⟨P,⟨f,rfl⟩⟩ := Set.mem_iUnion.mp hy
        rw [hilbertAlgebraAction_stage,hilbertAlgebraAction_stage]
        have e : finiteAffineMove D p P=finiteAffineMove S g P := by
          apply Subtype.ext
          change P.val.map (affineIsometry D p).toAffineEquiv.toAffineMap =
            P.val.map (affineIsometry S g).toAffineEquiv.toAffineMap
          rw [ha]
        have hr : (finiteAffineMoveRestrict D p P).trans (finiteAffineSubsetCast e) =
            finiteAffineMoveRestrict S g P := by
          apply AffineIsometryEquiv.ext
          intro v
          apply Subtype.ext
          change (finiteAffineSubsetCast e (finiteAffineMoveRestrict D p P v) : H) =
            (finiteAffineMoveRestrict S g P v : H)
          rw [finiteAffineSubsetCast_apply,finiteAffineMoveRestrict_apply,
            finiteAffineMoveRestrict_apply,ha]
        have hf : (e ▸ finiteAffineMoveAlgEquiv D p P f) = finiteAffineMoveAlgEquiv S g P f := by
          change (e ▸ finiteAffineIsoAlgEquiv (finiteAffineMoveRestrict D p P) f) = _
          rw [← finiteAffineIsoAlgEquiv_cast e]
          change (finiteAffineIsoAlgEquiv (finiteAffineMoveRestrict D p P)).trans
            (finiteAffineIsoAlgEquiv (finiteAffineSubsetCast e)) f = _
          rw [← finiteAffineIsoAlgEquiv_comp,hr]
          rfl
        exact (hilbertStageInclude_transport e (finiteAffineMoveAlgEquiv D p P f)).trans
          (congrArg (hilbertStageInclude H _) hf)
  exact congrFun h x

theorem continuous_scaledAffineOrbit [IsTopologicalGroup G]
    (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
    (x : HilbertAlgebra H) :
    Continuous (fun p : I × G => hilbertAlgebraAction (scaleCocycle A p.1.val) p.2 x) := by
  let _ : IsTopologicalGroup (AffineMotion A) := motionTopologicalGroup A hlinear
  let D := motionAffineData A
  have hl (x : H) : Continuous (fun p : AffineMotion A => D.linear p x) := by
    change Continuous (fun p : AffineMotion A => A.linear (motionCoordinates A p).2 x)
    exact (hlinear x).comp (continuous_motionCoordinates A).snd
  have hc : Continuous D.cocycle := by
    change Continuous (fun p : AffineMotion A => (motionCoordinates A p).1)
    exact (continuous_motionCoordinates A).fst
  have h := (hilbertAlgebraAction_stronglyContinuous D hl hc).continuous_orbit x
  exact (h.comp (continuous_scaledMotion A hcocycle)).congr fun p =>
    scaledMotion_action A p.1.val p.2 x

variable [IsTopologicalGroup G]
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

def scaledAffineEval (p : (I × G) × HilbertAlgebra H) : HilbertAlgebra H :=
  hilbertAlgebraAction (scaleCocycle A p.1.1.val) p.1.2 p.2

include hlinear hcocycle in
theorem continuous_scaledAffineOn : Continuous (scaledAffineEval A) := by
  let U (p : I × G) (x : HilbertAlgebra H) :=
    hilbertAlgebraAction (scaleCocycle A p.1.val) p.2 x
  have hu (p : I × G) : Isometry (U p) :=
    (hilbertAlgebraAction (scaleCocycle A p.1.val)).isometry p.2
  have hc (x : HilbertAlgebra H) : Continuous (fun p : I × G => U p x) :=
    continuous_scaledAffineOrbit A hlinear hcocycle x
  change Continuous (Function.uncurry U)
  exact Bost.Analytic.continuous_uncurry_isometric U hu hc

def homotopyActionArguments (g : G) (f : C(I,HilbertAlgebra H)) :
    C(I,(I × G) × HilbertAlgebra H) :=
  (ContinuousMap.id I).prodMk (ContinuousMap.const I g) |>.prodMk f

def homotopyActionOn (g : G) (f : C(I,HilbertAlgebra H)) : C(I,HilbertAlgebra H) :=
  (⟨scaledAffineEval A,continuous_scaledAffineOn A hlinear hcocycle⟩ :
    C((I × G) × HilbertAlgebra H,HilbertAlgebra H)).comp (homotopyActionArguments g f)

theorem homotopyActionOn_one (f : C(I,HilbertAlgebra H)) :
    homotopyActionOn A hlinear hcocycle 1 f=f :=
  ContinuousMap.ext fun s => (hilbertAlgebraAction (scaleCocycle A s.val)).one_apply (f s)

theorem homotopyActionOn_mul (g h : G) (f : C(I,HilbertAlgebra H)) :
    homotopyActionOn A hlinear hcocycle (g*h) f=
      homotopyActionOn A hlinear hcocycle g (homotopyActionOn A hlinear hcocycle h f) :=
  ContinuousMap.ext fun s => (hilbertAlgebraAction (scaleCocycle A s.val)).mul_apply g h (f s)

def homotopyAction : Bost.IsometricAction ℂ G C(I,HilbertAlgebra H) where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := homotopyActionOn A hlinear hcocycle g
          invFun := homotopyActionOn A hlinear hcocycle g⁻¹
          left_inv f := by
            rw [← homotopyActionOn_mul,inv_mul_cancel,homotopyActionOn_one]
          right_inv f := by
            rw [← homotopyActionOn_mul,mul_inv_cancel,homotopyActionOn_one]
          map_mul' f h := ContinuousMap.ext fun s =>
            map_mul (hilbertAlgebraAction (scaleCocycle A s.val) g) (f s) (h s)
          map_add' f h := ContinuousMap.ext fun s =>
            map_add (hilbertAlgebraAction (scaleCocycle A s.val) g) (f s) (h s) }
      map_one' := RingEquiv.ext (homotopyActionOn_one A hlinear hcocycle)
      map_mul' g h := RingEquiv.ext (homotopyActionOn_mul A hlinear hcocycle g h) }
  norm_toMonoidHom g f := by
    change ‖homotopyActionOn A hlinear hcocycle g f‖=‖f‖
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun s =>
        ((hilbertAlgebraAction (scaleCocycle A s.val)).norm_apply g (f s)).trans_le
          (f.norm_coe_le_norm s)
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro s
      exact ((hilbertAlgebraAction (scaleCocycle A s.val)).norm_apply g (f s)).symm.trans_le
        ((homotopyActionOn A hlinear hcocycle g f).norm_coe_le_norm s)
  smul_toMonoidHom g r f := ContinuousMap.ext fun s =>
    (hilbertAlgebraAction (scaleCocycle A s.val)).map_smul g r (f s)

theorem homotopyAction_apply (g : G) (f : C(I,HilbertAlgebra H)) (s : I) :
    homotopyAction A hlinear hcocycle g f s=
      hilbertAlgebraAction (scaleCocycle A s.val) g (f s) := rfl

theorem homotopyAction_preservesStar : (homotopyAction A hlinear hcocycle).PreservesStar where
  map_star g f := ContinuousMap.ext fun s =>
    (hilbertAlgebraAction_preservesStar (scaleCocycle A s.val)).map_star g (f s)

theorem homotopyAction_stronglyContinuous : (homotopyAction A hlinear hcocycle).StronglyContinuous where
  continuous_orbit f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (scaledAffineEval A ∘ fun p : G × I => ((p.2,p.1),f p.2))
    have h₁ : Continuous (fun p : G × I => (p.2,p.1)) := continuous_snd.prodMk continuous_fst
    have h₂ : Continuous (fun p : G × I => ((p.2,p.1),f p.2)) :=
      h₁.prodMk (f.continuous.comp continuous_snd)
    exact (continuous_scaledAffineOn A hlinear hcocycle).comp h₂

omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem scaleCocycle_one : scaleCocycle A 1=A := by
  cases A with
  | mk L b hb =>
    simp only [scaleCocycle,one_smul]

end Bost.Amenable.HigsonKasparov
