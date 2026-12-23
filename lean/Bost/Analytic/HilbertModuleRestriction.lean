module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  (M : HilbertModule 𝕜 B) (D : NonUnitalStarSubalgebra 𝕜 B) (V : Submodule 𝕜 M.V)

local instance : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

variable (hD : ∀ (d : D) (v : V), M.right d.val v.val ∈ V)
  (hInner : ∀ (v w : V), M.inner v.val w.val ∈ D)

def restrictRight : D →ₗ[𝕜] V →ₗ[𝕜] V :=
  LinearMap.mk₂ 𝕜 (fun d v => ⟨M.right d.val v.val, hD d v⟩)
    (fun d e v => Subtype.ext (by change M.right (d.val+e.val) v.val = _; rw [map_add]; rfl))
    (fun a d v => Subtype.ext (by change M.right (a • d.val) v.val = _; rw [map_smul]; rfl))
    (fun d v w => Subtype.ext ((M.right d.val).map_add v.val w.val))
    (fun a d v => Subtype.ext ((M.right d.val).map_smul a v.val))

def restrictCoefficients (hV : IsClosed (V : Set M.V))
    (hPos : ∀ v : V, ∃ d : D, M.inner v.val v.val = star d.val * d.val) :
    HilbertModule 𝕜 D where
  V := V
  complete := hV.completeSpace_coe
  right := (restrictRight M D V hD).mkContinuous₂ 1 (fun d v => by
    rw [one_mul]
    exact M.right_bound d.val v.val)
  right_mul d e v := Subtype.ext (M.right_mul d.val e.val v.val)
  right_bound d v := M.right_bound d.val v.val
  inner v w := ⟨M.inner v.val w.val,hInner v w⟩
  inner_add v w z := Subtype.ext (M.inner_add v.val w.val z.val)
  inner_smul a v w := Subtype.ext (M.inner_smul a v.val w.val)
  inner_right v w d := Subtype.ext (M.inner_right v.val w.val d.val)
  inner_star v w := Subtype.ext (M.inner_star v.val w.val)
  inner_positive v := ⟨(hPos v).choose,Subtype.ext (hPos v).choose_spec⟩
  inner_norm v := M.inner_norm v.val
  inner_bound v w := M.inner_bound v.val w.val

def restrictOperator (T : M.V →L[𝕜] M.V) (hT : MapsTo T (V : Set M.V) (V : Set M.V)) :
    V →L[𝕜] V where
  toFun v := ⟨T v.val,hT v.property⟩
  map_add' v w := Subtype.ext (T.map_add v.val w.val)
  map_smul' a v := Subtype.ext (T.map_smul a v.val)
  cont := (T.continuous.comp continuous_subtype_val).subtype_mk _

theorem norm_restrictOperator_le (T : M.V →L[𝕜] M.V) (hT : MapsTo T (V : Set M.V) (V : Set M.V)) :
    ‖M.restrictOperator V T hT‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro v
  exact T.le_opNorm v.val

variable {T S : M.V →L[𝕜] M.V}
  (hT : MapsTo T (V : Set M.V) (V : Set M.V)) (hS : MapsTo S (V : Set M.V) (V : Set M.V))
  (hV : IsClosed (V : Set M.V))
  (hPos : ∀ v : V, ∃ d : D, M.inner v.val v.val = star d.val * d.val)

theorem isAdjoint_restrictOperator (h : M.IsAdjoint T S) :
    (M.restrictCoefficients D V hD hInner hV hPos).IsAdjoint
      (M.restrictOperator V T hT) (M.restrictOperator V S hS) :=
  fun x y => Subtype.ext (h x.val y.val)

theorem restrictOperator_rankOne (x y : V) :
    M.restrictOperator V (M.rankOne x.val y.val)
      (fun z hz => hD ⟨M.inner y.val z,hInner y ⟨z,hz⟩⟩ x) =
      (M.restrictCoefficients D V hD hInner hV hPos).rankOne x y := by
  ext z
  rfl

def preservingOperators : Submodule 𝕜 (M.V →L[𝕜] M.V) where
  carrier := {T | MapsTo T (V : Set M.V) (V : Set M.V)}
  zero_mem' := fun _ _ => V.zero_mem
  add_mem' hT hS := fun _ hx => V.add_mem (hT hx) (hS hx)
  smul_mem' a _ hT := fun _ hx => V.smul_mem a (hT hx)

def restrictOperatorL : M.preservingOperators V →L[𝕜] (V →L[𝕜] V) :=
  ({ toFun := fun T => M.restrictOperator V T.val T.property
     map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
     map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl } :
      M.preservingOperators V →ₗ[𝕜] (V →L[𝕜] V)).mkContinuous 1 (fun T => by
    rw [one_mul]
    exact M.norm_restrictOperator_le V T.val T.property)

def preservingOperatorAlgebra : Subalgebra 𝕜 (M.V →L[𝕜] M.V) where
  carrier := M.preservingOperators V
  add_mem' := (M.preservingOperators V).add_mem
  zero_mem' := (M.preservingOperators V).zero_mem
  one_mem' := fun _ hx => hx
  mul_mem' hT hS := fun _ hx => hT (hS hx)
  algebraMap_mem' a := fun _ hx => V.smul_mem a hx

def restrictOperatorAlgHom : M.preservingOperatorAlgebra V →ₐ[𝕜] (V →L[𝕜] V) where
  toFun T := M.restrictOperator V T.val T.property
  map_zero' := ContinuousLinearMap.ext fun _ => rfl
  map_add' _ _ := ContinuousLinearMap.ext fun _ => rfl
  map_one' := ContinuousLinearMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => rfl
  commutes' _ := ContinuousLinearMap.ext fun _ => rfl

theorem continuous_restrictOperatorAlgHom : Continuous (M.restrictOperatorAlgHom V) :=
  (M.restrictOperatorL V).continuous

section Adjointables

variable [StarModule 𝕜 B] [StarModule 𝕜 D]

def restrictAdjointable (T : M.adjointable)
    (hT : MapsTo T.val (V : Set M.V) (V : Set M.V))
    (hT' : MapsTo (star T).val (V : Set M.V) (V : Set M.V)) :
    (M.restrictCoefficients D V hD hInner hV hPos).adjointable :=
  ⟨M.restrictOperator V T.val hT, M.restrictOperator V (star T).val hT',
    M.isAdjoint_restrictOperator D V hD hInner hT hT' hV hPos (M.isAdjoint_star T)⟩

theorem restrictAdjointable_star_val (T : M.adjointable)
    (hT : MapsTo T.val (V : Set M.V) (V : Set M.V))
    (hT' : MapsTo (star T).val (V : Set M.V) (V : Set M.V)) :
    (star (M.restrictAdjointable D V hD hInner hV hPos T hT hT')).val =
      M.restrictOperator V (star T).val hT' :=
  ((M.restrictCoefficients D V hD hInner hV hPos).isAdjoint_star _).unique
    (M.isAdjoint_restrictOperator D V hD hInner hT hT' hV hPos (M.isAdjoint_star T))

end Adjointables

private def preservingRankOne (x y : V) : M.preservingOperators V :=
  ⟨M.rankOne x.val y.val, fun z hz => hD ⟨M.inner y.val z,hInner y ⟨z,hz⟩⟩ x⟩

theorem restrictOperator_mem_compact {T : M.V →L[𝕜] M.V}
    (hT : MapsTo T (V : Set M.V) (V : Set M.V))
    (h : T ∈ (Submodule.span 𝕜 (range fun p : V × V => M.rankOne p.1.val p.2.val)).topologicalClosure) :
    M.restrictOperator V T hT ∈ (M.restrictCoefficients D V hD hInner hV hPos).compactOperators := by
  let N := M.restrictCoefficients D V hD hInner hV hPos
  let F := M.restrictOperatorL V
  let R := Submodule.span 𝕜 (range fun p : V × V => M.preservingRankOne D V hD hInner p.1 p.2)
  let L := (M.preservingOperators V).subtype
  have him : Subtype.val '' (R : Set (M.preservingOperators V)) =
      (Submodule.span 𝕜 (range fun p : V × V => M.rankOne p.1.val p.2.val) : Set _) := by
    change (R.map L : Set (M.V →L[𝕜] M.V)) = _
    rw [show R.map L = Submodule.span 𝕜 (L '' range fun p : V × V =>
      M.preservingRankOne D V hD hInner p.1 p.2) from Submodule.map_span _ _, ← range_comp]
    rfl
  have hR : (⟨T,hT⟩ : M.preservingOperators V) ∈ closure (R : Set (M.preservingOperators V)) := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,him]
    exact h
  have hmap : R ≤ N.compactOperators.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change M.restrictOperator V (M.rankOne x.val y.val)
      (fun z hz => hD ⟨M.inner y.val z,hInner y ⟨z,hz⟩⟩ x) ∈ N.compactOperators
    rw [M.restrictOperator_rankOne D V hD hInner hV hPos]
    exact N.rankOne_mem_compact x y
  exact closure_minimal hmap (N.isClosed_compactOperators.preimage F.continuous) hR

section Generated

def closedVectorSpan (W : Set M.V) : Submodule 𝕜 M.V := (Submodule.span 𝕜 W).topologicalClosure

theorem subset_closedVectorSpan (W : Set M.V) : W ⊆ M.closedVectorSpan W :=
  Submodule.subset_span.trans subset_closure

private theorem continuous_innerRight (x : M.V) : Continuous (M.inner x) :=
  ((M.innerLinear x).mkContinuous ‖x‖ (M.inner_bound x)).continuous

theorem inner_closedVectorSpan (W : Set M.V) (hClosed : IsClosed (D : Set B))
    (h : ∀ x ∈ W, ∀ y ∈ W, M.inner x y ∈ D)
    {x y : M.V} (hx : x ∈ M.closedVectorSpan W) (hy : y ∈ M.closedVectorSpan W) :
    M.inner x y ∈ D := by
  have h₁ (x : M.V) (hx : x ∈ W) : ∀ y ∈ M.closedVectorSpan W, M.inner x y ∈ D := by
    apply closure_minimal _ (hClosed.preimage (M.continuous_innerRight x))
    intro y hy
    refine Submodule.span_induction (p := fun y _ => M.inner x y ∈ D) (h x hx)
      (by simp) ?_ ?_ hy
    · intro a b _ _ ha hb
      rw [M.inner_add]
      exact D.add_mem ha hb
    · intro a b _ hb
      rw [M.inner_smul]
      exact D.smul_mem a hb
  rw [← M.inner_star y]
  apply D.star_mem'
  apply closure_minimal _ (hClosed.preimage (M.continuous_innerRight y)) hx
  intro z hz
  refine Submodule.span_induction (p := fun z _ => M.inner y z ∈ D) ?_ (by simp) ?_ ?_ hz
  · intro w hw
    rw [← M.inner_star w]
    exact D.star_mem' (h₁ w hw y hy)
  · intro a b _ _ ha hb
    rw [M.inner_add]
    exact D.add_mem ha hb
  · intro a b _ hb
    rw [M.inner_smul]
    exact D.smul_mem a hb

theorem mapsTo_closedVectorSpan (W : Set M.V) (T : M.V →L[𝕜] M.V)
    (hT : MapsTo T W (M.closedVectorSpan W : Set M.V)) :
    MapsTo T (M.closedVectorSpan W : Set M.V) (M.closedVectorSpan W : Set M.V) := by
  apply closure_minimal _ ((isClosed_closure (s := (Submodule.span 𝕜 W : Set M.V))).preimage T.continuous)
  intro x hx
  refine Submodule.span_induction (p := fun x _ => T x ∈ M.closedVectorSpan W) hT
    (by simp) ?_ ?_ hx
  · intro y z _ _ hy hz
    rw [map_add]
    exact (M.closedVectorSpan W).add_mem hy hz
  · intro a y _ hy
    rw [map_smul]
    exact (M.closedVectorSpan W).smul_mem a hy

theorem preserves_of_dense_family {J : Type*} [TopologicalSpace J] {P : Set J}
    (hP : Dense P) (hV : IsClosed (V : Set M.V)) (T : J → M.V → M.V)
    (hT : ∀ x, Continuous (fun j => T j x))
    (h : ∀ j ∈ P, MapsTo (T j) (V : Set M.V) (V : Set M.V)) :
    ∀ j, MapsTo (T j) (V : Set M.V) (V : Set M.V) := by
  intro j x hx
  exact closure_minimal (fun k hk => h k hk hx) (hV.preimage (hT x)) (hP j)

def coefficientVectors (W : Set M.V) : Set M.V :=
  W ∪ range (fun z : W × D => M.right z.2.val z.1.val)

theorem subset_coefficientVectors (W : Set M.V) : W ⊆ M.coefficientVectors D W := subset_union_left

theorem right_coefficientVectors (W : Set M.V) (d : D) :
    MapsTo (M.right d.val) (M.coefficientVectors D W) (M.coefficientVectors D W) := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inr ⟨(⟨x,hx⟩,d),rfl⟩
  · obtain ⟨⟨w,e⟩,rfl⟩ := hx
    exact Or.inr ⟨(w,e*d),M.right_mul e.val d.val w.val⟩

theorem inner_coefficientVectors (W : Set M.V) (h : ∀ x ∈ W, ∀ y ∈ W, M.inner x y ∈ D)
    {x y : M.V} (hx : x ∈ M.coefficientVectors D W) (hy : y ∈ M.coefficientVectors D W) :
    M.inner x y ∈ D := by
  have hy' (z : M.V) (hz : z ∈ W) : M.inner z y ∈ D := by
    rcases hy with hy | hy
    · exact h z hz y hy
    · obtain ⟨⟨v,e⟩,rfl⟩ := hy
      rw [M.inner_right]
      exact D.mul_mem (h z hz v.val v.property) e.property
  rcases hx with hx | hx
  · exact hy' x hx
  · obtain ⟨⟨w,d⟩,rfl⟩ := hx
    rw [M.inner_right_left]
    exact D.mul_mem (D.star_mem' d.property) (hy' w.val w.property)

theorem right_closedCoefficientSpan (W : Set M.V) (d : D) :
    MapsTo (M.right d.val) (M.closedVectorSpan (M.coefficientVectors D W) : Set M.V)
      (M.closedVectorSpan (M.coefficientVectors D W) : Set M.V) :=
  M.mapsTo_closedVectorSpan _ _ fun _ hx => M.subset_closedVectorSpan _ (M.right_coefficientVectors D W d hx)

theorem inner_closedCoefficientSpan (W : Set M.V) (hClosed : IsClosed (D : Set B))
    (h : ∀ x ∈ W, ∀ y ∈ W, M.inner x y ∈ D) {x y : M.V}
    (hx : x ∈ M.closedVectorSpan (M.coefficientVectors D W))
    (hy : y ∈ M.closedVectorSpan (M.coefficientVectors D W)) : M.inner x y ∈ D :=
  M.inner_closedVectorSpan D _ hClosed (fun _ hx _ hy => M.inner_coefficientVectors D W h hx hy) hx hy

theorem mapsTo_closedCoefficientSpan (W : Set M.V) (T : M.V →L[𝕜] M.V)
    (ρ : D → D) (hT : MapsTo T W W)
    (hρ : ∀ (d : D) (x : M.V), T (M.right d.val x) = M.right (ρ d).val (T x)) :
    MapsTo T (M.closedVectorSpan (M.coefficientVectors D W) : Set M.V)
      (M.closedVectorSpan (M.coefficientVectors D W) : Set M.V) := by
  apply M.mapsTo_closedVectorSpan
  intro x hx
  apply M.subset_closedVectorSpan
  rcases hx with hx | ⟨⟨w,d⟩,rfl⟩
  · exact Or.inl (hT hx)
  · exact Or.inr ⟨(⟨T w.val, hT w.property⟩,ρ d),(hρ d w.val).symm⟩

end Generated

end Bost.Analytic.HilbertModule
