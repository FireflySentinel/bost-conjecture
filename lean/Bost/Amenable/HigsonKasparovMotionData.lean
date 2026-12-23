module

public import Bost.Amenable.HigsonKasparovAffineHomotopy
public import Bost.Amenable.HigsonKasparovAdaptedWeight

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace unitInterval

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type*} [Group G] {h : CompactWeight H} {A : AffineData H G}
  (hA : h.Adapted A)

def graphLinear (g : G) (u : H) : H :=
  h.preimage ⟨A.linear g (h.resolvent u),hA.linear_mem g _ ⟨u,rfl⟩⟩

omit [SeparableSpace H] in
theorem resolvent_graphLinear (g : G) (u : H) :
    h.resolvent (graphLinear hA g u)=A.linear g (h.resolvent u) :=
  h.resolvent_preimage _

omit [SeparableSpace H] in
theorem graphLinear_one (u : H) : graphLinear hA 1 u=u := by
  refine h.injective ?_
  rw [resolvent_graphLinear,map_one]
  rfl

omit [SeparableSpace H] in
theorem graphLinear_mul (g k : G) (u : H) :
    graphLinear hA (g*k) u=graphLinear hA g (graphLinear hA k u) := by
  refine h.injective ?_
  rw [resolvent_graphLinear,resolvent_graphLinear,resolvent_graphLinear,map_mul]
  rfl

omit [SeparableSpace H] in
theorem graphLinear_add (g : G) (u v : H) :
    graphLinear hA g (u+v)=graphLinear hA g u+graphLinear hA g v := by
  refine h.injective ?_
  rw [map_add h.resolvent,resolvent_graphLinear,resolvent_graphLinear,resolvent_graphLinear,
    map_add,map_add]

omit [SeparableSpace H] in
theorem graphLinear_smul (g : G) (s : ℝ) (u : H) :
    graphLinear hA g (s • u)=s • graphLinear hA g u := by
  refine h.injective ?_
  rw [map_smul h.resolvent,resolvent_graphLinear,resolvent_graphLinear,map_smul,map_smul]

def graphAut : G →* MulAut (Multiplicative H) where
  toFun g :=
    { toFun := fun u => Multiplicative.ofAdd (graphLinear hA g u.toAdd)
      invFun := fun u => Multiplicative.ofAdd (graphLinear hA g⁻¹ u.toAdd)
      left_inv := fun u => by
        change Multiplicative.ofAdd (graphLinear hA g⁻¹ (graphLinear hA g u.toAdd))=u
        rw [← graphLinear_mul,inv_mul_cancel,graphLinear_one]
        rfl
      right_inv := fun u => by
        change Multiplicative.ofAdd (graphLinear hA g (graphLinear hA g⁻¹ u.toAdd))=u
        rw [← graphLinear_mul,mul_inv_cancel,graphLinear_one]
        rfl
      map_mul' := fun u v => congrArg Multiplicative.ofAdd (graphLinear_add hA g u.toAdd v.toAdd) }
  map_one' := MulEquiv.ext fun u => congrArg Multiplicative.ofAdd (graphLinear_one hA u.toAdd)
  map_mul' g k := MulEquiv.ext fun u =>
    congrArg Multiplicative.ofAdd (graphLinear_mul hA g k u.toAdd)

abbrev GraphMotion := Multiplicative H ⋊[graphAut hA] G

def graphCoordinates : GraphMotion hA ≃ H × G where
  toFun x := (x.left.toAdd,x.right)
  invFun x := ⟨Multiplicative.ofAdd x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def graphData : AffineData H (GraphMotion hA) where
  linear := A.linear.comp SemidirectProduct.rightHom
  cocycle p := h.resolvent p.left.toAdd
  cocycle_mul p q := by
    change h.resolvent (p.left.toAdd+graphLinear hA p.right q.left.toAdd)=
      A.linear p.right (h.resolvent q.left.toAdd)+h.resolvent p.left.toAdd
    rw [map_add,resolvent_graphLinear,add_comm]

omit [SeparableSpace H] in
theorem adapted_graphData : h.Adapted (graphData hA) :=
  hA.comap (graphData hA) (fun p => p.right) (fun _ => rfl) fun p => ⟨p.left.toAdd,rfl⟩

omit [SeparableSpace H] in
theorem adapted_scaleCocycle (hA : h.Adapted A) (s : ℝ) : h.Adapted (scaleCocycle A s) :=
  hA.comap (scaleCocycle A s) id (fun _ => rfl) fun g => h.domain.smul_mem s (hA.cocycle_mem g)

def graphCocycle (g : G) : H := h.preimage ⟨A.cocycle g,hA.cocycle_mem g⟩

omit [SeparableSpace H] in
theorem resolvent_graphCocycle (g : G) : h.resolvent (graphCocycle hA g)=A.cocycle g :=
  h.resolvent_preimage _

omit [SeparableSpace H] in
theorem graphCocycle_one : graphCocycle hA 1=0 := by
  refine h.injective ?_
  rw [resolvent_graphCocycle,cocycle_one,map_zero]

omit [SeparableSpace H] in
theorem graphCocycle_mul (g k : G) :
    graphCocycle hA (g*k)=graphCocycle hA g+graphLinear hA g (graphCocycle hA k) := by
  refine h.injective ?_
  rw [map_add h.resolvent,resolvent_graphCocycle,resolvent_graphCocycle,resolvent_graphLinear,
    resolvent_graphCocycle,A.cocycle_mul,add_comm]

def graphLift (s : ℝ) : G →* GraphMotion hA where
  toFun g := ⟨Multiplicative.ofAdd (s • graphCocycle hA g),g⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    change Multiplicative.ofAdd (s • graphCocycle hA 1)=Multiplicative.ofAdd 0
    rw [graphCocycle_one,smul_zero]
  map_mul' g k := by
    refine SemidirectProduct.ext ?_ rfl
    change Multiplicative.ofAdd (s • graphCocycle hA (g*k))=
      Multiplicative.ofAdd (s • graphCocycle hA g+graphLinear hA g (s • graphCocycle hA k))
    rw [graphCocycle_mul,smul_add,graphLinear_smul]

omit [SeparableSpace H] in
theorem graphData_linear_graphLift (s : ℝ) (g : G) :
    (graphData hA).linear (graphLift hA s g)=A.linear g := rfl

omit [SeparableSpace H] in
theorem graphData_cocycle_graphLift (s : ℝ) (g : G) :
    (graphData hA).cocycle (graphLift hA s g)=s • A.cocycle g := by
  change h.resolvent (s • graphCocycle hA g)=s • A.cocycle g
  rw [map_smul,resolvent_graphCocycle]

variable [TopologicalSpace G]

instance graphMotionTopology : TopologicalSpace (GraphMotion hA) :=
  TopologicalSpace.induced (graphCoordinates hA) inferInstance

def graphHomeomorph : GraphMotion hA ≃ₜ H × G where
  __ := graphCoordinates hA
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_id.congr fun x => ((graphCoordinates hA).apply_symm_apply x).symm)

omit [SeparableSpace H] in
theorem continuous_graphData_linear (hlinear : ∀ x,Continuous fun g => A.linear g x) (x : H) :
    Continuous fun p : GraphMotion hA => (graphData hA).linear p x :=
  (hlinear x).comp (graphHomeomorph hA).continuous.snd

omit [SeparableSpace H] in
theorem continuous_graphData_cocycle : Continuous (graphData hA).cocycle :=
  h.resolvent.continuous.comp (graphHomeomorph hA).continuous.fst

omit [SeparableSpace H] in
theorem graphMotionTopologicalGroup [IsTopologicalGroup G]
    (hL : Continuous fun p : G × H => graphLinear hA p.1 p.2) :
    IsTopologicalGroup (GraphMotion hA) where
  continuous_mul := by
    refine continuous_induced_rng.mpr ?_
    have hl := (graphHomeomorph hA).continuous.comp
      (continuous_fst : Continuous (Prod.fst : GraphMotion hA × GraphMotion hA → GraphMotion hA))
    have hr := (graphHomeomorph hA).continuous.comp
      (continuous_snd : Continuous (Prod.snd : GraphMotion hA × GraphMotion hA → GraphMotion hA))
    change Continuous (fun p : GraphMotion hA × GraphMotion hA =>
      (p.1.left.toAdd+graphLinear hA p.1.right p.2.left.toAdd,p.1.right*p.2.right))
    exact (hl.fst.add (hL.comp (hl.snd.prodMk hr.fst))).prodMk (hl.snd.mul hr.snd)
  continuous_inv := by
    refine continuous_induced_rng.mpr ?_
    have hp := (graphHomeomorph hA).continuous
    change Continuous (fun p : GraphMotion hA =>
      (graphLinear hA p.right⁻¹ (-p.left.toAdd),p.right⁻¹))
    exact (hL.comp (hp.snd.inv.prodMk hp.fst.neg)).prodMk hp.snd.inv

theorem baireSpace_graphMotion [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] :
    BaireSpace (GraphMotion hA) := by
  have : PolishSpace G := by
    let := IsTopologicalGroup.rightUniformSpace G
    have : IsRightUniformGroup G := { ‹IsTopologicalGroup G› with uniformity_eq := rfl }
    have : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
    have : (uniformity G).IsCountablyGenerated := by
      rw [uniformity_eq_comap_nhds_one']
      infer_instance
    infer_instance
  have : PolishSpace (GraphMotion hA) := (graphHomeomorph hA).isClosedEmbedding.polishSpace
  infer_instance

omit [SeparableSpace H] in
theorem continuous_graphLift (hk : Continuous (graphCocycle hA)) :
    Continuous fun p : I × G => graphLift hA p.1.val p.2 := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun p : I × G => (p.1.val • graphCocycle hA p.2,p.2)
  exact ((continuous_subtype_val.comp continuous_fst).smul (hk.comp continuous_snd)).prodMk
    continuous_snd

end Bost.Amenable.HigsonKasparov
