module

public import Bost.KK.Existence.TensorConnection
public import Bost.Analytic.HilbertModuleMixedIdeal

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Fiber Bost.KK.RealCStar Bost.Statement ContinuousLinearMap Filter TopologicalSpace
open scoped Topology

section

variable {𝕜 : Type} [RCLike 𝕜] {C : Type*}
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]

theorem exists_reflectionConnection (X : HilbertModule 𝕜 C) {E ι : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (H : X.adjointable) (hH : star H=H) (P F : E →L[𝕜] E) (hPF : P+P=1+F)
    (I : Submodule 𝕜 (E →L[𝕜] X.V)) (J : ι → E →L[𝕜] X.V) (hJ : ∀ x, H.val.comp (J x)-(J x).comp P ∈ I) :
    ∃ Q : X.adjointable, IsSelfAdjoint Q ∧ ∀ x, Q.val.comp (J x)-(J x).comp F ∈ I := by
  refine ⟨H+H-1,?_,fun x => ?_⟩
  · show star (H+H-1)=H+H-1
    rw [star_sub,star_add,hH,star_one]
  · have h : (H+H-1 : X.adjointable).val.comp (J x)-(J x).comp F =
        (H.val.comp (J x)-(J x).comp P)+(H.val.comp (J x)-(J x).comp P) := by
      change (H.val+H.val-1).comp (J x)-(J x).comp F=_
      rw [sub_comp,add_comp,ContinuousLinearMap.one_def,id_comp]
      have heq : (J x).comp P+(J x).comp P=J x+(J x).comp F := by
        rw [← comp_add,hPF,comp_add,ContinuousLinearMap.one_def,comp_id]
      calc _ = H.val.comp (J x)+H.val.comp (J x)-(J x+(J x).comp F) := by abel
        _ = _ := by rw [← heq]; abel
    rw [h]
    exact I.add_mem (hJ x) (hJ x)

theorem exists_oddConnection (L X : HilbertModule 𝕜 C) {Y : Type*} (J : Y → L.V →L[𝕜] X.V)
    (γ : Y → Y) (hγ : ∀ y, γ (γ y)=y)
    (A D H : X.adjointable) (hAs : star A=A) (hDs : star D=D) (hD₂ : D*D=1) (hHs : star H=H)
    (g S : L.adjointable) (hg : g*g=1) (hgS : g*S=-(S*g))
    (hA : ∀ y, A.val.comp (J y)=J (γ y)) (hD : ∀ y, D.val.comp (J y)=(J (γ y)).comp g.val)
    (hH : ∀ y, H.val.comp (J y)-(J y).comp S.val ∈ L.mixedCompactOperators X) :
    ∃ Q : X.adjointable, IsSelfAdjoint Q ∧ D*Q=-(Q*D) ∧
      ∀ x, Q.val.comp (J x)-(J (γ x)).comp S.val ∈ L.mixedCompactOperators X := by
  let I := L.mixedCompactOperators X
  let r : 𝕜 := ((1/2 : ℝ) : 𝕜)
  let K : X.adjointable := r • (A*H+H*A)
  let Q : X.adjointable := r • (K-D*K*D)
  have hrStar : star r=r := by unfold r; rw [RCLike.star_def,RCLike.conj_ofReal]
  have hrAdd : r+r=1 := by unfold r; rw [← RCLike.ofReal_add]; norm_num
  have hKStar : star K=K := by
    unfold K
    rw [star_smul,hrStar,star_add,star_mul,star_mul,hAs,hHs,add_comm]
  have hQStar : star Q=Q := by
    unfold Q
    rw [star_smul,hrStar,star_sub,hKStar,star_mul,star_mul,hDs,hKStar,mul_assoc]
  have hOdd : D*Q = -(Q*D) := by
    have h₁ : D*(D*K*D) = K*D := by
      calc
        _ = (D*D)*K*D := by simp only [mul_assoc]
        _ = _ := by rw [hD₂,one_mul]
    have h₂ : D*K*D*D = D*K := by rw [mul_assoc (D*K),hD₂,mul_one]
    unfold Q
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h₁,h₂,← smul_neg]
    abel_nf
  have hK (y : Y) : K.val.comp (J y)-(J (γ y)).comp S.val ∈ I := by
    have hPost : A.val.comp (H.val.comp (J y)-(J y).comp S.val) ∈ I :=
      L.adjointable_postcomp_mixedCompact X A (hH y)
    have hSum := I.smul_mem r (I.add_mem hPost (hH (γ y)))
    have hEq : K.val.comp (J y)-(J (γ y)).comp S.val =
        r • (A.val.comp (H.val.comp (J y)-(J y).comp S.val)+
          (H.val.comp (J (γ y))-(J (γ y)).comp S.val)) := by
      let U := A.val.comp (H.val.comp (J y))
      let V := H.val.comp (J (γ y))
      let W := (J (γ y)).comp S.val
      have hW : W=r • W+r • W := by rw [← add_smul,hrAdd,one_smul]
      calc
        _ = r • (U+V)-W := by
          change (r • (A.val.comp H.val+H.val.comp A.val)).comp (J y)-W = _
          simp only [smul_comp,add_comp,ContinuousLinearMap.comp_assoc,hA,U,V]
        _ = r • (U+V)-(r • W+r • W) := congrArg (fun l => r • (U+V)-l) hW
        _ = r • ((U-W)+(V-W)) := by simp only [smul_add,smul_sub]; abel
        _ = _ := by
          simp only [U,V,W,comp_sub,← ContinuousLinearMap.comp_assoc A.val (J y) S.val,hA]
    rw [hEq]
    exact hSum
  have hgSg : g.val.comp (S.val.comp g.val) = -S.val := by
    have h := congrArg Subtype.val hgS
    have hs := congrArg Subtype.val hg
    change g.val*S.val = -(S.val*g.val) at h
    change g.val*g.val = 1 at hs
    change g.val*(S.val*g.val) = -S.val
    rw [← mul_assoc,h,neg_mul,mul_assoc,hs,mul_one]
  have hDC (x : Y) : (D*K*D).val.comp (J x)+(J (γ x)).comp S.val ∈ I := by
    have hi := L.adjointable_precomp_mixedCompact X g (hK (γ x))
    have hi' := L.adjointable_postcomp_mixedCompact X D hi
    have hEq : D.val.comp ((K.val.comp (J (γ x))-(J (γ (γ x))).comp S.val).comp g.val) =
        (D*K*D).val.comp (J x)+(J (γ x)).comp S.val := by
      have hComp : D.val.comp ((K.val.comp (J (γ x))).comp g.val) = (D*K*D).val.comp (J x) := by
        change _ = ((D.val.comp K.val).comp D.val).comp (J x)
        simp only [ContinuousLinearMap.comp_assoc,hD]
      have hDL : D.val.comp (((J x).comp S.val).comp g.val) = -((J (γ x)).comp S.val) := by
        rw [ContinuousLinearMap.comp_assoc (J x),← ContinuousLinearMap.comp_assoc D.val,
          hD,ContinuousLinearMap.comp_assoc,hgSg,comp_neg]
      rw [sub_comp,comp_sub,hγ,hComp,hDL,sub_neg_eq_add]
    rw [← hEq]
    exact hi'
  have hEq (x : Y) : Q.val.comp (J x)-(J (γ x)).comp S.val =
      r • ((K.val.comp (J x)-(J (γ x)).comp S.val)-((D*K*D).val.comp (J x)+(J (γ x)).comp S.val)) := by
    change (r • (K.val-(D*K*D).val)).comp (J x)-_ = _
    rw [smul_comp,sub_comp]
    let W := (J (γ x)).comp S.val
    change r • (K.val.comp (J x)-(D*K*D).val.comp (J x))-W =
      r • ((K.val.comp (J x)-W)-((D*K*D).val.comp (J x)+W))
    have hW : W=r • W+r • W := by rw [← add_smul,hrAdd,one_smul]
    calc
      _ = r • (K.val.comp (J x)-(D*K*D).val.comp (J x))-(r • W+r • W) :=
        congrArg (fun l => r • (K.val.comp (J x)-(D*K*D).val.comp (J x))-l) hW
      _ = _ := by simp only [smul_add,smul_sub]; abel
  refine ⟨Q,hQStar,hOdd,fun x => ?_⟩
  rw [hEq]
  exact I.smul_mem r (I.sub_mem (hK x) (hDC x))

end

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)


local notation "N" => c.E.hilbert
local notation "T" => c.tensorHilbert M
local notation "J" => c.generalTensorCreation M

local instance tensorConnectionSecondReal : NormedAlgebra ℝ (N).adjointable := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance tensorConnectionSecondStar : StarModule ℝ (N).adjointable where
  star_smul r S := by change star ((r:𝕜) • S)=(r:𝕜) • star S; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

theorem exists_tensorConnectionBounded [SeparableSpace M.V] (F : (N).adjointable)
    (hF : IsSelfAdjoint F) (hNorm : ‖F‖ ≤ 1)
    (hComm : ∀ b, F.val*c.representation b-c.representation b*F.val ∈ (N).compactOperators) :
    ∃ Q : (T).adjointable, IsSelfAdjoint Q ∧
      ∀ x, Q.val.comp (J x)-(J x).comp F.val ∈ (N).mixedCompactOperators (T) := by
  let r : 𝕜 := ((1/2 : ℝ) : 𝕜)
  have hr : r+r=1 := by unfold r; rw [← RCLike.ofReal_add]; norm_num
  let P : (N).adjointable := r • (1+F)
  have hpNorm : ‖algebraMap ℝ (N).adjointable 1-(1+F)‖≤1 := by
    rw [map_one,sub_add_cancel_left,norm_neg]
    exact hNorm
  have hnNorm : ‖algebraMap ℝ (N).adjointable 1-(1-F)‖≤1 := by
    rw [map_one,sub_sub_cancel]
    exact hNorm
  obtain ⟨u,hu,huu,-,-⟩ := exists_sqrt_of_norm_sub_le ((IsSelfAdjoint.one _).add hF) zero_lt_one hpNorm
  obtain ⟨v,hv,hvv,-,-⟩ := exists_sqrt_of_norm_sub_le ((IsSelfAdjoint.one _).sub hF) zero_lt_one hnNorm
  have hp : IsPos (1+F) := ⟨u,by rw [hu.star_eq,huu]⟩
  have hn : IsPos (1-F) := ⟨v,by rw [hv.star_eq,hvv]⟩
  have hP : IsPos P := IsPos.smul_real (𝕜 := 𝕜) hp (by norm_num : (0:ℝ) ≤ 1/2)
  have hComp : 1-P=r • (1-F) := by
    dsimp only [P]
    rw [smul_sub,smul_add]
    have he : r • (1:(N).adjointable)+r • (1:(N).adjointable)=1 := by rw [← add_smul,hr,one_smul]
    calc _ = (r • (1:(N).adjointable)+r • 1)-(r • 1+r • F) := congrArg (·-(r • 1+r • F)) he.symm
      _ = _ := by abel
  have hP₁ : IsPos (1-P) := hComp.symm ▸ IsPos.smul_real (𝕜 := 𝕜) hn (by norm_num : (0:ℝ) ≤ 1/2)
  have hPV : P.val = r • (1+F.val) := rfl
  have hC (b : B) : P.val*c.representation b-c.representation b*P.val ∈ (N).compactOperators := by
    rw [hPV,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,← smul_sub]
    rw [show c.representation b+F.val*c.representation b-(c.representation b+c.representation b*F.val)=
       F.val*c.representation b-c.representation b*F.val by abel]
    exact (N).compactOperators.smul_mem _ (hComm b)
  obtain ⟨H,hH,hConn⟩ := c.exists_tensorConnectionPositive M P hP hP₁ hC
  have hRec : P.val+P.val=1+F.val := by rw [hPV,← add_smul,hr,one_smul]
  exact exists_reflectionConnection (T) H hH P.val F.val hRec ((N).mixedCompactOperators (T)) (fun x => J x) hConn

theorem exists_tensorConnection [SeparableSpace M.V] (F : (N).adjointable)
    (hF : IsSelfAdjoint F)
    (hComm : ∀ b : B, F.val*c.representation b-c.representation b*F.val ∈ (N).compactOperators) :
    ∃ G : (T).adjointable, IsSelfAdjoint G ∧
      ∀ x, G.val.comp ((J) x) - (show (N).V →L[𝕜] (T).V from (J) x).comp F.val ∈ (N).mixedCompactOperators (T) := by
  let r : ℝ := 1+‖F‖
  let s : 𝕜 := (r : 𝕜)
  have hr : 0 < r := by unfold r; positivity
  have hs : s ≠ 0 := by
    intro hz
    have hr₀ : r=0 := RCLike.ofReal_eq_zero.mp hz
    exact (ne_of_gt hr) hr₀
  have hstar : star s=s := by dsimp only [s]; rw [RCLike.star_def,RCLike.conj_ofReal]
  let F₁ := s⁻¹ • F
  have hF₁ : IsSelfAdjoint F₁ := by
    show star (s⁻¹ • F)=s⁻¹ • F
    rw [star_smul,star_inv₀,hstar,hF.star_eq]
  have hNorm : ‖F₁‖ ≤ 1 := by
    change ‖s⁻¹ • F.val‖ ≤ 1
    rw [norm_smul,norm_inv,show ‖s‖=|r| from RCLike.norm_ofReal r,abs_of_nonneg hr.le,inv_mul_eq_div]
    exact (div_le_one hr).mpr ((le_add_of_nonneg_left zero_le_one : ‖F‖ ≤ 1+‖F‖))
  have hComm' (b : B) : F₁.val*c.representation b-c.representation b*F₁.val ∈ (N).compactOperators := by
    change (s⁻¹ • F.val)*c.representation b-c.representation b*(s⁻¹ • F.val) ∈ (N).compactOperators
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact (N).compactOperators.smul_mem _ (hComm b)
  obtain ⟨Q,hQ,hConn⟩ := c.exists_tensorConnectionBounded M F₁ hF₁ hNorm hComm'
  refine ⟨s • Q,?_,fun x => ?_⟩
  · show star (s • Q)=s • Q
    rw [star_smul,hstar,hQ.star_eq]
  · let Jx : (N).V →L[𝕜] (T).V := (J) x
    have h : (s • Q).val.comp Jx-Jx.comp F.val=s • (Q.val.comp Jx-Jx.comp F₁.val) := by
      change (s • Q.val).comp Jx-Jx.comp F.val=s • (Q.val.comp Jx-Jx.comp (s⁻¹ • F.val))
      rw [smul_comp,comp_smul,smul_sub,smul_smul,mul_inv_cancel₀ hs,one_smul]
    rw [h]
    exact (N).mixedCompactOperators (T) |>.smul_mem _ (hConn x)

theorem exists_tensorGradedConnection [SeparableSpace M.V] (S : (N).adjointable)
    (hF : IsSelfAdjoint S) (hComm : ∀ b : B, S.val*c.representation b-c.representation b*S.val ∈ (N).compactOperators)
    (hOddS : c.grading*S=-(S*c.grading))
    (Γ : M.adjointable) (hΓstar : star Γ=Γ) (hΓsq : Γ*Γ=1) :
    ∃ Q : (T).adjointable, IsSelfAdjoint Q ∧
      c.tensorGrading M Γ hΓstar hΓsq * Q = -(Q * c.tensorGrading M Γ hΓstar hΓsq) ∧
      ∀ x, Q.val.comp ((J) x)-((J) (Γ.val x)).comp S.val ∈ (N).mixedCompactOperators (T) := by
  obtain ⟨H,hH,hConnection⟩ := c.exists_tensorConnection M S hF hComm
  exact exists_oddConnection (N) (T) (fun y => (J) y) (fun y => Γ.val y)
    (fun y => congrArg (fun U : M.adjointable => U.val y) hΓsq)
    (c.tensorAmpHom M Γ) (c.tensorGrading M Γ hΓstar hΓsq) H
    (((c.tensorAmpHom M).map_star' Γ).symm.trans (congrArg (c.tensorAmpHom M) hΓstar))
    (c.tensorGrading_star M Γ hΓstar hΓsq) (c.tensorGrading_square M Γ hΓstar hΓsq) hH.star_eq
    c.grading S c.grading_square hOddS
    (fun y => ContinuousLinearMap.ext (c.tensorAmpHom_creation M Γ y))
    (fun y => ContinuousLinearMap.ext (c.tensorGrading_creation M Γ hΓstar hΓsq y))
    hConnection

end Bost.Analytic.KasparovCycle
