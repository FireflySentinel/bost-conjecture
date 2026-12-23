module

public import Bost.Analytic.IdempotentPathLifting
public import Bost.Analytic.RelativeIdealK

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator Topology.Homotopy unitInterval
open Bost.TopK Bost.Spec Topology

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {F E K Q : Type*} [NormedRing F] [NormedRing E] [NormedRing K] [NormedRing Q]
    [NormedAlgebra 𝕜 F] [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 K] [NormedAlgebra 𝕜 Q]
    [CompleteSpace E] {ι N : Type} [Fintype ι] [DecidableEq ι]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem exists_normalizedCube_of_linearly_split (q : E →A[𝕜] Q) (s : Q → E)
    (hs : Continuous s) (hs₀ : s 0 = 0) (hsq : ∀ a, q (s a) = a)
    (v : Cubes E ι N) (hv : GenLoop.Homotopic (onCubes q v) GenLoop.const) :
    ∃ w : Cubes E ι N, IsNormalized q w ∧ GenLoop.Homotopic v w := by
  obtain ⟨H⟩ := hv
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) E →+* Matrix (ι ⊕ ι) (ι ⊕ ι) Q :=
    q.toAlgHom.toRingHom.mapMatrix
  let L (x : Matrix (ι ⊕ ι) (ι ⊕ ι) Q) : Matrix (ι ⊕ ι) (ι ⊕ ι) E := x.map s
  have hL : Continuous L :=
    continuous_matrix fun i j => hs.comp (continuous_id.matrix_elem i j)
  have hL₀ : L 0 = 0 := Matrix.ext fun i j => hs₀
  have hML (x) : M (L x) = x := Matrix.ext fun i j => hsq (x i j)
  let d : C(I × (N → I), Matrix (ι ⊕ ι) (ι ⊕ ι) Q) :=
    ⟨fun w => (H w).val,H.continuous.subtype_val⟩
  let a : C((N → I), Matrix (ι ⊕ ι) (ι ⊕ ι) E) :=
    ⟨fun x => (v x).val,v.val.continuous.subtype_val⟩
  have ha (x) : M (a x) = d (0,x) :=
    congrArg Subtype.val (H.apply_zero x).symm
  obtain ⟨P,h₀,hP,hq,hr⟩ := lift_compact_idempotent_homotopy M L hL hL₀ hML
    d (fun w => (H w).property) a (fun x => (v x).property) ha
  have hFixed (x : N → I) (hx : x ∈ Cube.boundary N) (t : I) : P (t,x) = (reference E ι).val := by
    have he (u : I) : d (u,x) = d (0,x) := by
      change (H (u,x)).val = (H (0,x)).val
      have hb := H.prop' u x hx
      change H (u,x) = onCubes q v x at hb
      exact congrArg Subtype.val (hb.trans (H.apply_zero x).symm)
    exact (hr x he t).trans (congrArg Subtype.val (v.property x hx))
  let w : Cubes E ι N := ⟨⟨fun x => ⟨P (1,x),hP (1,x)⟩,
    (P.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    fun x hx => Subtype.ext (hFixed x hx 1)⟩
  refine ⟨w,fun x => Subtype.ext ?_,?_⟩
  · change M (P (1,x)) = (reference Q ι).val
    exact (hq (1,x)).trans (congrArg Subtype.val (H.apply_one x))
  · exact post_hom (fun z => ⟨P z,hP z⟩) (P.continuous.subtype_mk _)
      (fun x => Subtype.ext (h₀ x)) (fun x => rfl) (fun t x hx => Subtype.ext (hFixed x hx t))

variable (p : F →A[𝕜] K) (q : E →A[𝕜] Q) (f : F →A[𝕜] E) (k : K →A[𝕜] Q)
    (h : q.comp f = k.comp p) (hf : IsEmbedding f)
    (liftZero : ∀ e, q e = 0 → ∃ a, p a = 0 ∧ f a = e)

omit [NeZero (BottData.c 𝕜)] in
include h hf liftZero in
theorem exists_relative_preimage_of_linearSplit
    (s : Q → E) (hs : Continuous s) (hs₀ : s 0 = 0) (hsq : ∀ a, q (s a) = a)
    (j : ℤ) {x : TopK.K 𝕜 E j} (hx : TopK.map q j x = 0) :
    ∃ y : RelativeK p j, TopK.map f j y.val = x := by
  obtain ⟨a,v,rfl⟩ := exists_family x
  rw [map_classOf] at hx
  obtain ⟨b,hab,hb⟩ := laterFamily_null (onFamily q v) hx
  rw [← onFamily_laterFamily] at hb
  let v' := laterFamily hab v
  obtain ⟨w,hw,hvw⟩ := exists_normalizedCube_of_linearly_split q s hs hs₀ hsq v' hb
  let u := liftNormalizedCube p q f k h hf liftZero w hw
  have hu := liftNormalizedCube_normalized p q f k h hf liftZero w hw
  have hmap : onCubes f u = w := liftNormalizedCube_apply p q f k h hf liftZero w hw
  have hy : TopK.map p j (classOf u) = 0 := by
    rw [map_classOf]
    change classOf (onCubes p u) = 0
    rw [onCubes_eq_const_of_normalized p hu, classOf_const]
  refine ⟨⟨classOf u,hy⟩,?_⟩
  rw [map_classOf]
  change classOf (onCubes f u) = _
  rw [hmap, ← classOf_hom hvw, classOf_laterFamily hab v]

end Bost.Analytic
