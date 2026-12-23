module

public import Bost.Almost.DiracGraphBounded
public import Bost.Lafforgue.Dirac.CompactOrder

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem isCompactOperator_of_adjoint_mul {A : E →L[ℂ] E}
    (h : IsCompactOperator (star A * A)) : IsCompactOperator A := by
  refine isCompactOperator_of_norm_sq_le h fun x => ?_
  have he : ⟪(star A * A) x,x⟫_ℂ = ⟪A x,A x⟫_ℂ := by
    rw [star_eq_adjoint, mul_apply_eq_comp, adjoint_inner_left]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← he]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem isCompactOperator_of_mul_adjoint {A : E →L[ℂ] E}
    (h : IsCompactOperator (A * star A)) : IsCompactOperator A := by
  have h' : IsCompactOperator (star (star A) * star A) := by simpa only [star_star] using h
  exact isCompactOperator_of_adjoint_mul
    (isCompactOperator_mul_right (isCompactOperator_of_adjoint_mul h') A)

theorem localizedContraction_compact {d : E →ₗ.[ℂ] E} (hd : Dense (d.domain : Set E))
    (J P M N S U A : E →L[ℂ] E) (hN : IsSelfAdjoint N)
    (hM : M * N = M) (hA : N * A = A)
    (hJ : IsCompactOperator (N * J)) (hP : IsCompactOperator P)
    (hS : ∀ x, S x ∈ d.domain) (hU : ∀ x, tot d (S x) = U x)
    (hAdm : ∀ y, (star M * M * S) y ∈ d†.domain)
    (hAval : ∀ y, tot (d†) ((star M * M * S) y) = A y)
    (hJcontraction : ∀ x ∈ d.domain, (J x,x-J (tot d x)-P x) ∈ d.graph) :
    IsCompactOperator (M * S) := by
  apply isCompactOperator_of_adjoint_mul
  have he : star (M*S)*(M*S) = star A * (N*J)*S + star (M*S)*M*(N*J)*U + star (M*S)*M*P*S := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    let v := (star M * M * S) y
    have hV : v ∈ d†.domain := hAdm y
    have hv : tot (d†) v = A y := hAval y
    have hg := hJcontraction (S x) (hS x)
    have hJx : J (S x) ∈ d.domain := LinearPMap.mem_domain_of_mem_graph hg
    have h₁ : ⟪tot d (J (S x)),v⟫_ℂ = ⟪J (S x), A y⟫_ℂ := by
      have hh := adjoint_inner hd ⟨v,hV⟩ ⟨J (S x),hJx⟩
      change ⟪d† ⟨v,hV⟩,J (S x)⟫_ℂ = ⟪v,d ⟨J (S x),hJx⟩⟫_ℂ at hh
      rw [← tot_of_mem (T := d†) hV, ← tot_of_mem (T := d) hJx, hv] at hh
      simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) hh).symm
    have h₂ : ⟪N (J (S x)), A y⟫_ℂ = ⟪J (S x), A y⟫_ℂ := by
      rw [sa_inner' hN]
      exact congrArg (inner ℂ (J (S x))) (congrArg (fun f : E →L[ℂ] E => f y) hA)
    have h₃ : M (N (J (U x))) = M (J (U x)) :=
      congrArg (fun f : E →L[ℂ] E => f (J (U x))) hM
    have h₀ : S x = tot d (J (S x)) + J (U x) + P (S x) := by
      rw [← hU x, tot_eq_of_graph hg]
      abel
    calc
      ⟪(star (M*S)*(M*S)) x,y⟫_ℂ = ⟪S x,v⟫_ℂ := by
        change ⟪star (M*S) (M (S x)),y⟫_ℂ = ⟪S x,star M (M (S y))⟫_ℂ
        rw [star_eq_adjoint, adjoint_inner_left, star_eq_adjoint, ← adjoint_inner_right]
        rfl
      _ = ⟪tot d (J (S x)),v⟫_ℂ + ⟪J (U x),v⟫_ℂ + ⟪P (S x),v⟫_ℂ := by
        conv_lhs => rw [h₀]
        rw [inner_add_left,inner_add_left]
      _ = ⟪J (S x),A y⟫_ℂ + ⟪M (J (U x)),M (S y)⟫_ℂ + ⟪M (P (S x)),M (S y)⟫_ℂ := by
        rw [h₁]
        change _ + ⟪_,star M (M (S y))⟫_ℂ + ⟪_,star M (M (S y))⟫_ℂ = _
        rw [star_eq_adjoint, adjoint_inner_right, adjoint_inner_right]
      _ = _ := by
        simp only [_root_.add_apply, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_left,
          inner_add_left, h₂, h₃]
  rw [he]
  exact ((isCompactOperator_mul_right (isCompactOperator_mul_left _ hJ) S).add
    (isCompactOperator_mul_right (isCompactOperator_mul_left _ hJ) U)).add
      (isCompactOperator_mul_right (isCompactOperator_mul_left _ hP) S)

theorem localizedContraction_compact_multiplier {d : E →ₗ.[ℂ] E} (hd : Dense (d.domain : Set E))
    (hsquare : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩ = 0)
    (J P M N W S : E →L[ℂ] E) (hMt : IsSelfAdjoint M) (hNt : IsSelfAdjoint N)
    (hMN : M * N = M) (hWN : W * N = W)
    (hJ : IsCompactOperator (N * J)) (hP : IsCompactOperator P)
    (hJgraph : ∀ x y : E, (x,y) ∈ d.graph → (J x,x-J y-P x) ∈ d.graph)
    (hMgraph : ∀ x y : E, (x,y) ∈ d.graph → (M x,M y+W x) ∈ d.graph)
    (c : ℝ) (hS : ∀ x, S x ∈ (d+d†).domain)
    (hBound : ∀ x, ‖tot (d+d†) (S x)‖ ≤ c * ‖x‖) : IsCompactOperator (M * S) := by
  have hS₁ (x : E) : S x ∈ d.domain := (hS x).1
  have hS₂ (x : E) : S x ∈ d†.domain := (hS x).2
  have hB₁ (x : E) : ‖tot d (S x)‖ ≤ c * ‖x‖ :=
    ((add_adjoint_norm_controls hd hsquare (hS x)).1).trans (hBound x)
  have hB₂ (x : E) : ‖tot (d†) (S x)‖ ≤ c * ‖x‖ :=
    ((add_adjoint_norm_controls hd hsquare (hS x)).2).trans (hBound x)
  let U := boundedAfterPartial d S hS₁ c hB₁
  let V₁ := boundedAfterPartial (d†) S hS₂ c hB₂
  let A : E →L[ℂ] E := M*(M*V₁-star W*S)-star W*(M*S)
  have hNM : N*M=M := by
    simpa only [star_mul,hMt.star_eq,hNt.star_eq] using congrArg star hMN
  have hNW : N*star W=star W := by
    simpa only [star_mul,hNt.star_eq] using congrArg star hWN
  have hNA : N*A=A := by
    dsimp only [A]
    rw [mul_sub,← mul_assoc N M,← mul_assoc N (star W),hNM,hNW]
  have hMg {x y : E} (h : (x,y) ∈ d†.graph) : (M x,M y-star W x) ∈ d†.graph := by
    have hh := adjointGraph_commutator hd M W hMgraph h
    rwa [hMt.star_eq] at hh
  have hAG (x : E) : ((star M * M * S) x,A x) ∈ d†.graph := by
    have h₀ : (S x,V₁ x) ∈ d†.graph := by
      rw [show V₁ x = tot (d†) (S x) from boundedAfterPartial_apply _ _ _ _ _ x]
      exact graph_of_mem_domain (hS₂ x)
    rw [hMt.star_eq]
    exact hMg (hMg h₀)
  exact localizedContraction_compact hd J P M N S U A hNt hMN hNA hJ hP hS₁
    (fun x => (boundedAfterPartial_apply d S hS₁ c hB₁ x).symm)
    (fun x => LinearPMap.mem_domain_of_mem_graph (hAG x)) (fun x => tot_eq_of_graph (hAG x))
    (fun x hx => hJgraph x (tot d x) (graph_of_mem_domain hx))

end Bost.Lafforgue.Dirac
