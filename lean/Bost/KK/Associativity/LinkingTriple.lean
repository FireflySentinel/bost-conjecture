module

public import Bost.KK.Associativity.CreationRankOne
public import Bost.KK.Associativity.AmplificationContinuity

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (M N P : HilbertModule 𝕜 B)

local notation "L" => sumModule M N
local notation "H" => sumModule (L) P


def diag3 (a : M.adjointable) (b : N.adjointable) (c : P.adjointable) : (H).adjointable :=
  diagAdj (L) P (diagAdj M N (a,b),c)

theorem diag3_mul (a a' : M.adjointable) (b b' : N.adjointable) (c c' : P.adjointable) :
    diag3 M N P a b c*diag3 M N P a' b' c'=diag3 M N P (a*a') (b*b') (c*c') := by
  unfold diag3
  rw [← map_mul,Prod.mk_mul_mk,← map_mul,Prod.mk_mul_mk]

theorem diag3_add (a a' : M.adjointable) (b b' : N.adjointable) (c c' : P.adjointable) :
    diag3 M N P a b c+diag3 M N P a' b' c'=diag3 M N P (a+a') (b+b') (c+c') := by
  unfold diag3
  rw [← map_add,Prod.mk_add_mk,← map_add,Prod.mk_add_mk]

theorem diag3_sub (a a' : M.adjointable) (b b' : N.adjointable) (c c' : P.adjointable) :
    diag3 M N P a b c-diag3 M N P a' b' c'=diag3 M N P (a-a') (b-b') (c-c') := by
  unfold diag3
  rw [← map_sub,Prod.mk_sub_mk,← map_sub,Prod.mk_sub_mk]

theorem diag3_star (a : M.adjointable) (b : N.adjointable) (c : P.adjointable) :
    star (diag3 M N P a b c)=diag3 M N P (star a) (star b) (star c) := by
  unfold diag3
  rw [← map_star]
  change diagAdj (L) P (star (diagAdj M N (a,b)),star c)=_
  rw [← map_star]
  rfl

@[simp] theorem diag3_zero : diag3 M N P 0 0 0=0 := by
  unfold diag3
  change diagAdj (L) P (diagAdj M N 0,0)=0
  simp only [map_zero]
  exact map_zero _

@[simp] theorem diag3_one : diag3 M N P 1 1 1=1 := by
  unfold diag3
  change diagAdj (L) P (diagAdj M N 1,1)=1
  simp only [map_one]
  exact map_one _

theorem diagAdj_continuous : Continuous (diagAdj M N) := by
  apply Continuous.subtype_mk
  exact (diagOpCLM M N).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

theorem diag3_continuous {I : Type*} [TopologicalSpace I]
    (a : I → M.adjointable) (b : I → N.adjointable) (c : I → P.adjointable)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun i => diag3 M N P (a i) (b i) (c i)) :=
  (diagAdj_continuous (L) P).comp (((diagAdj_continuous M N).comp (ha.prodMk hb)).prodMk hc)

theorem diag3_compact {a : M.adjointable} {b : N.adjointable} {c : P.adjointable}
    (ha : a.val ∈ M.compactOperators) (hb : b.val ∈ N.compactOperators) (hc : c.val ∈ P.compactOperators) :
    (diag3 M N P a b c).val ∈ (H).compactOperators :=
  diagOp_mem_compact (L) P (diagOp_mem_compact M N ha hb) hc

def link12 (T : N.V →L[𝕜] M.V) (T' : M.V →L[𝕜] N.V)
    (h : ∀ x y, M.inner (T x) y=N.inner x (T' y)) : (H).adjointable :=
  diagAdj (L) P (mixedCornerAdjointable M N T T' h,0)

def linkInl (T : P.V →L[𝕜] M.V) : P.V →L[𝕜] (L).V :=
  (prodToSum M N).comp ((ContinuousLinearMap.inl 𝕜 M.V N.V).comp T)

def linkFst (T' : M.V →L[𝕜] P.V) : (L).V →L[𝕜] P.V :=
  T'.comp ((ContinuousLinearMap.fst 𝕜 M.V N.V).comp (sumToProd M N))

def linkInr (T : P.V →L[𝕜] N.V) : P.V →L[𝕜] (L).V :=
  (prodToSum M N).comp ((ContinuousLinearMap.inr 𝕜 M.V N.V).comp T)

def linkSnd (T' : N.V →L[𝕜] P.V) : (L).V →L[𝕜] P.V :=
  T'.comp ((ContinuousLinearMap.snd 𝕜 M.V N.V).comp (sumToProd M N))

theorem linkInl_isAdjoint (T : P.V →L[𝕜] M.V) (T' : M.V →L[𝕜] P.V)
    (h : ∀ x y, M.inner (T x) y=P.inner x (T' y)) :
    ∀ x y, (L).inner (linkInl M N P T x) y=P.inner x (linkFst M N P T' y) := by
  intro x y
  change M.inner (T x) y.1+N.inner 0 y.2=P.inner x (T' y.1)
  rw [N.inner_zero_left,add_zero,h]

theorem linkInr_isAdjoint (T : P.V →L[𝕜] N.V) (T' : N.V →L[𝕜] P.V)
    (h : ∀ x y, N.inner (T x) y=P.inner x (T' y)) :
    ∀ x y, (L).inner (linkInr M N P T x) y=P.inner x (linkSnd M N P T' y) := by
  intro x y
  change M.inner 0 y.1+N.inner (T x) y.2=P.inner x (T' y.2)
  rw [M.inner_zero_left,zero_add,h]

def link13 (T : P.V →L[𝕜] M.V) (T' : M.V →L[𝕜] P.V)
    (h : ∀ x y, M.inner (T x) y=P.inner x (T' y)) : (H).adjointable :=
  mixedCornerAdjointable (L) P (linkInl M N P T) (linkFst M N P T') (linkInl_isAdjoint M N P T T' h)

def link23 (T : P.V →L[𝕜] N.V) (T' : N.V →L[𝕜] P.V)
    (h : ∀ x y, N.inner (T x) y=P.inner x (T' y)) : (H).adjointable :=
  mixedCornerAdjointable (L) P (linkInr M N P T) (linkSnd M N P T') (linkInr_isAdjoint M N P T T' h)

theorem link12_mul_link23 (T : N.V →L[𝕜] M.V) (T' : M.V →L[𝕜] N.V)
    (hT : ∀ x y, M.inner (T x) y=N.inner x (T' y))
    (U : P.V →L[𝕜] N.V) (U' : N.V →L[𝕜] P.V)
    (hU : ∀ x y, N.inner (U x) y=P.inner x (U' y))
    (V : P.V →L[𝕜] M.V) (V' : M.V →L[𝕜] P.V)
    (hV : ∀ x y, M.inner (V x) y=P.inner x (V' y)) (hv : ∀ x, V x=T (U x)) :
    link12 M N P T T' hT*link23 M N P U U' hU=link13 M N P V V' hV := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · exact (hv z.2).symm
    · rfl
  · rfl

theorem link12_square (T U : N.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] N.V)
    (hT : ∀ x y, M.inner (T x) y=N.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=N.inner x (U' y))
    (a : M.adjointable) (ha : ∀ z, a.val z=T (U' z)) :
    link12 M N P T T' hT*star (link12 M N P U U' hU)=diag3 M N P a 0 0 := by
  unfold link12
  rw [← map_star,← map_mul]
  change diagAdj (L) P (mixedCornerAdjointable M N T T' hT*star (mixedCornerAdjointable M N U U' hU),0)=_
  apply congrArg (fun a => diagAdj (L) P (a,0))
  apply Subtype.ext
  change (mixedCornerAdjointable M N T T' hT).val*(star (mixedCornerAdjointable M N U U' hU)).val=_
  rw [mixedCorner_star_val]
  ext z
  apply SumSpace.ext
  · exact (ha z.1).symm
  · rfl

theorem link13_square (T U : P.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] P.V)
    (hT : ∀ x y, M.inner (T x) y=P.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=P.inner x (U' y))
    (a : M.adjointable) (ha : ∀ z, a.val z=T (U' z)) :
    link13 M N P T T' hT*star (link13 M N P U U' hU)=diag3 M N P a 0 0 := by
  apply Subtype.ext
  change (link13 M N P T T' hT).val*(star (link13 M N P U U' hU)).val=_
  unfold link13
  rw [mixedCorner_star_val]
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · exact (ha z.1.1).symm
    · rfl
  · rfl

theorem link12_gram (T U : N.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] N.V)
    (hT : ∀ x y, M.inner (T x) y=N.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=N.inner x (U' y))
    (a : N.adjointable) (ha : ∀ z, a.val z=T' (U z)) :
    star (link12 M N P T T' hT)*link12 M N P U U' hU=diag3 M N P 0 a 0 := by
  unfold link12
  rw [← map_star,← map_mul]
  rw [show star ((mixedCornerAdjointable M N T T' hT,0) : (L).adjointable × P.adjointable)=
      (star (mixedCornerAdjointable M N T T' hT),0) from Prod.ext rfl (star_zero P.adjointable),Prod.mk_mul_mk,zero_mul]
  apply congrArg (fun a => diagAdj (L) P (a,0))
  apply Subtype.ext
  change (star (mixedCornerAdjointable M N T T' hT)).val*(mixedCornerAdjointable M N U U' hU).val=_
  rw [mixedCorner_star_val]
  ext z
  apply SumSpace.ext
  · rfl
  · exact (ha z.2).symm

theorem link13_gram (T U : P.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] P.V)
    (hT : ∀ x y, M.inner (T x) y=P.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=P.inner x (U' y))
    (a : P.adjointable) (ha : ∀ z, a.val z=T' (U z)) :
    star (link13 M N P T T' hT)*link13 M N P U U' hU=diag3 M N P 0 0 a := by
  apply Subtype.ext
  change (star (link13 M N P T T' hT)).val*(link13 M N P U U' hU).val=_
  unfold link13
  rw [mixedCorner_star_val]
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext <;> rfl
  · exact (ha z.2).symm



theorem link12_left_eq (a : M.adjointable) (b : N.adjointable) (c : P.adjointable)
    (T U : N.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] N.V)
    (hT : ∀ x y, M.inner (T x) y=N.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=N.inner x (U' y))
    (h : ∀ z, a.val (T z)=U z) : diag3 M N P a b c*link12 M N P T T' hT=link12 M N P U U' hU := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · exact h z.1.2
    · change b.val 0=0
      rw [map_zero]
  · change c.val 0=0
    rw [map_zero]

theorem link12_intertwine (a : M.adjointable) (b : N.adjointable) (c : P.adjointable)
    (T U : N.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] N.V)
    (hT : ∀ x y, M.inner (T x) y=N.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=N.inner x (U' y))
    (h : ∀ z, a.val (T z)=U (b.val z)) :
    diag3 M N P a b c*link12 M N P T T' hT=link12 M N P U U' hU*diag3 M N P a b c := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · exact h z.1.2
    · change b.val 0=0
      rw [map_zero]
  · change c.val 0=0
    rw [map_zero]

theorem link13_left_eq (a : M.adjointable) (b : N.adjointable) (c : P.adjointable)
    (T U : P.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] P.V)
    (hT : ∀ x y, M.inner (T x) y=P.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=P.inner x (U' y))
    (h : ∀ z, a.val (T z)=U z) : diag3 M N P a b c*link13 M N P T T' hT=link13 M N P U U' hU := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · exact h z.2
    · change b.val 0=0
      rw [map_zero]
  · change c.val 0=0
    rw [map_zero]

theorem link13_intertwine (a : M.adjointable) (b : N.adjointable) (c : P.adjointable)
    (T U : P.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] P.V)
    (hT : ∀ x y, M.inner (T x) y=P.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=P.inner x (U' y))
    (h : ∀ z, a.val (T z)=U (c.val z)) :
    diag3 M N P a b c*link13 M N P T T' hT=link13 M N P U U' hU*diag3 M N P a b c := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · exact h z.2
    · change b.val 0=0
      rw [map_zero]
  · change c.val 0=0
    rw [map_zero]

theorem link12_defect (a a' : M.adjointable) (b b' : N.adjointable) (c c' : P.adjointable)
    (T U : N.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] N.V)
    (hT : ∀ x y, M.inner (T x) y=N.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=N.inner x (U' y))
    (R : N.V →L[𝕜] M.V) (R' : M.V →L[𝕜] N.V) (hR : ∀ x y, M.inner (R x) y=N.inner x (R' y))
    (h : ∀ z, a.val (T z)-U (b'.val z)=R z) :
    diag3 M N P a b c*link12 M N P T T' hT-link12 M N P U U' hU*diag3 M N P a' b' c'=link12 M N P R R' hR := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · exact h z.1.2
    · change b.val 0-0=0
      rw [map_zero,sub_zero]
  · change c.val 0-0=0
    rw [map_zero,sub_zero]

theorem link13_defect (a a' : M.adjointable) (b b' : N.adjointable) (c c' : P.adjointable)
    (T U : P.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] P.V)
    (hT : ∀ x y, M.inner (T x) y=P.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=P.inner x (U' y))
    (R : P.V →L[𝕜] M.V) (R' : M.V →L[𝕜] P.V) (hR : ∀ x y, M.inner (R x) y=P.inner x (R' y))
    (h : ∀ z, a.val (T z)-U (c'.val z)=R z) :
    diag3 M N P a b c*link13 M N P T T' hT-link13 M N P U U' hU*diag3 M N P a' b' c'=link13 M N P R R' hR := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · exact h z.2
    · change b.val 0-0=0
      rw [map_zero,sub_zero]
  · change c.val 0-0=0
    rw [map_zero,sub_zero]

theorem link12_compact {T : N.V →L[𝕜] M.V} {T' : M.V →L[𝕜] N.V}
    (hT : ∀ x y, M.inner (T x) y=N.inner x (T' y)) (h : T ∈ N.mixedCompactOperators M) :
    (link12 M N P T T' hT).val ∈ (H).compactOperators :=
  diagOp_mem_compact (L) P (upperCorner_compact M N h) P.compactOperators.zero_mem

theorem linkInl_compact {T : P.V →L[𝕜] M.V} (h : T ∈ P.mixedCompactOperators M) :
    linkInl M N P T ∈ P.mixedCompactOperators (L) := by
  let R := (prodToSum M N).comp (ContinuousLinearMap.inl 𝕜 M.V N.V)
  exact comp_mem_mixedCompact (M := L) (N := M) (Y := P) R (fun x b => by
    apply SumSpace.ext
    · rfl
    · change 0=N.right b 0; rw [map_zero]) h

theorem link13_compact {T : P.V →L[𝕜] M.V} {T' : M.V →L[𝕜] P.V}
    (hT : ∀ x y, M.inner (T x) y=P.inner x (T' y)) (h : T ∈ P.mixedCompactOperators M) :
    (link13 M N P T T' hT).val ∈ (H).compactOperators :=
  upperCorner_compact (L) P (linkInl_compact M N P h)

theorem link13_compact_iff {T : P.V →L[𝕜] M.V} {T' : M.V →L[𝕜] P.V}
    (hT : ∀ x y, M.inner (T x) y=P.inner x (T' y)) :
    (link13 M N P T T' hT).val ∈ (H).compactOperators ↔ T ∈ P.mixedCompactOperators M := by
  refine ⟨fun h => ?_,link13_compact M N P hT⟩
  let R := (ContinuousLinearMap.fst 𝕜 M.V N.V).comp (sumToProd M N)
  have hh := upperRestriction_mem_mixedCompact (L) P h
  have hh' : linkInl M N P T ∈ P.mixedCompactOperators (L) := by
    simpa only [link13,mixedCornerAdjointable,upperRestriction_corner] using hh
  have hC : R.comp (linkInl M N P T)=T := by ext; rfl
  rw [← hC]
  exact comp_mem_mixedCompact (M := M) (N := L) (Y := P) R (fun x b => rfl) hh'

end Bost.KK.Associativity
