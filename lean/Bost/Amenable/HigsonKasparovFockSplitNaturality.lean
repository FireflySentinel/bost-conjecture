module

public import Bost.Amenable.HigsonKasparovCoherent
public import Bost.Amenable.HigsonKasparovTwist
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public noncomputable section

open Set ContinuousLinearMap
open scoped InnerProductSpace TensorProduct

namespace Bost.Amenable.HigsonKasparov

namespace TensorHilbert

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℂ H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄]

def rectOp (S : H₁ →L[ℂ] H₃) (T : H₂ →L[ℂ] H₄) :
    TensorCompletion H₁ H₂ →L[ℂ] TensorCompletion H₃ H₄ :=
  liftDense ((embed (H₁:=H₃) (H₂:=H₄)).toContinuousLinearMap.comp (TensorProduct.mapL S T))

theorem rectOp_pure (S : H₁ →L[ℂ] H₃) (T : H₂ →L[ℂ] H₄) (a : H₁) (b : H₂) :
    rectOp S T (pure a b)=pure (S a) (T b) := by
  rw [pure,rectOp,liftDense_embed,comp_apply,TensorProduct.mapL_apply,TensorProduct.map_tmul,pure]
  rfl

section Dense

variable {W X Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [CompleteSpace Y]

omit [CompleteSpace X] in
theorem denseSpan (L : W →ₗᵢ[ℂ] X) (hL : DenseRange L) :
    Dense (Submodule.span ℂ (range L) : Set X) :=
  Dense.mono Submodule.subset_span hL

def denseIsometry (L : W →ₗᵢ[ℂ] X) (R : W →ₗᵢ[ℂ] Y) (hL : DenseRange L) : X →ₗᵢ[ℂ] Y :=
  gramIsometry (u:=L) (v:=R) (denseSpan L hL) fun i j => by
    rw [R.inner_map_map,L.inner_map_map]

omit [CompleteSpace X] in
theorem denseIsometry_apply (L : W →ₗᵢ[ℂ] X) (R : W →ₗᵢ[ℂ] Y) (hL : DenseRange L) (w : W) :
    denseIsometry L R hL (L w)=R w :=
  gramIsometry_apply (u:=L) (v:=R) (denseSpan L hL) _ w

theorem surjective_denseIsometry (L : W →ₗᵢ[ℂ] X) (R : W →ₗᵢ[ℂ] Y) (hL : DenseRange L)
    (hR : DenseRange R) : Function.Surjective (denseIsometry L R hL) := by
  intro y
  have hc : IsClosed (range (denseIsometry L R hL)) :=
    (denseIsometry L R hL).isometry.isClosedEmbedding.isClosed_range
  refine hc.closure_subset_iff.mpr ?_ (hR y)
  rintro _ ⟨w,rfl⟩
  exact ⟨L w,denseIsometry_apply L R hL w⟩

def denseEquiv (L : W →ₗᵢ[ℂ] X) (R : W →ₗᵢ[ℂ] Y) (hL : DenseRange L) (hR : DenseRange R) :
    X ≃ₗᵢ[ℂ] Y :=
  LinearIsometryEquiv.ofSurjective (denseIsometry L R hL) (surjective_denseIsometry L R hL hR)

theorem denseEquiv_apply (L : W →ₗᵢ[ℂ] X) (R : W →ₗᵢ[ℂ] Y) (hL : DenseRange L) (hR : DenseRange R)
    (w : W) : denseEquiv L R hL hR (L w)=R w :=
  denseIsometry_apply L R hL w

end Dense

def tensorCongr (U : H₁ ≃ₗᵢ[ℂ] H₃) (V : H₂ ≃ₗᵢ[ℂ] H₄) :
    TensorCompletion H₁ H₂ ≃ₗᵢ[ℂ] TensorCompletion H₃ H₄ :=
  denseEquiv (embed (H₁:=H₁) (H₂:=H₂))
    ((embed (H₁:=H₃) (H₂:=H₄)).comp (TensorProduct.congrIsometry U V).toLinearIsometry)
    denseRange_embed (denseRange_embed.comp (TensorProduct.congrIsometry U V).surjective.denseRange
      (embed (H₁:=H₃) (H₂:=H₄)).continuous)

theorem tensorCongr_pure (U : H₁ ≃ₗᵢ[ℂ] H₃) (V : H₂ ≃ₗᵢ[ℂ] H₄) (a : H₁) (b : H₂) :
    tensorCongr U V (pure a b)=pure (U a) (V b) :=
  denseEquiv_apply _ _ _ _ (a ⊗ₜ[ℂ] b)

variable (H₁ H₂) in
def tensorComm : TensorCompletion H₁ H₂ ≃ₗᵢ[ℂ] TensorCompletion H₂ H₁ :=
  denseEquiv (embed (H₁:=H₁) (H₂:=H₂))
    ((embed (H₁:=H₂) (H₂:=H₁)).comp (TensorProduct.commIsometry ℂ H₁ H₂).toLinearIsometry)
    denseRange_embed (denseRange_embed.comp
      (TensorProduct.commIsometry ℂ H₁ H₂).surjective.denseRange
      (embed (H₁:=H₂) (H₂:=H₁)).continuous)

theorem tensorComm_pure (a : H₁) (b : H₂) : tensorComm H₁ H₂ (pure a b)=pure b a :=
  denseEquiv_apply _ _ _ _ (a ⊗ₜ[ℂ] b)

theorem dense_span_range_pure :
    Dense (Submodule.span ℂ (range fun p : H₁ × H₂ => pure p.1 p.2) :
      Set (TensorCompletion H₁ H₂)) := by
  have h := dense_span_pure (H₁:=H₁) (H₂:=H₂) (s:=univ) (t:=univ)
    (by rw [Submodule.span_univ]; exact dense_univ)
    (by rw [Submodule.span_univ]; exact dense_univ)
  refine h.mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact ⟨(a.val,b.val),rfl⟩

variable (H₁ H₂ H₃) in
def assocLeft : (H₁ ⊗[ℂ] H₂) ⊗[ℂ] H₃ →ₗᵢ[ℂ]
    TensorCompletion (TensorCompletion H₁ H₂) H₃ :=
  (embed (H₁:=TensorCompletion H₁ H₂) (H₂:=H₃)).comp
    (TensorProduct.mapIsometry (embed (H₁:=H₁) (H₂:=H₂)) LinearIsometry.id)

variable (H₁ H₂ H₃) in
def assocRight : (H₁ ⊗[ℂ] H₂) ⊗[ℂ] H₃ →ₗᵢ[ℂ]
    TensorCompletion H₁ (TensorCompletion H₂ H₃) :=
  (embed (H₁:=H₁) (H₂:=TensorCompletion H₂ H₃)).comp
    ((TensorProduct.mapIsometry LinearIsometry.id (embed (H₁:=H₂) (H₂:=H₃))).comp
      (TensorProduct.assocIsometry ℂ H₁ H₂ H₃).toLinearIsometry)

theorem denseRange_assocLeft : DenseRange (assocLeft H₁ H₂ H₃) := by
  have h := dense_span_pure (H₁:=TensorCompletion H₁ H₂) (H₂:=H₃)
    (s:=range fun p : H₁ × H₂ => pure p.1 p.2) (t:=univ) dense_span_range_pure
    (by rw [Submodule.span_univ]; exact dense_univ)
  change Dense (LinearMap.range (assocLeft H₁ H₂ H₃).toLinearMap :
    Set (TensorCompletion (TensorCompletion H₁ H₂) H₃))
  refine h.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨⟨_,⟨a,b⟩,rfl⟩,⟨c,_⟩⟩,rfl⟩
  exact ⟨(a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c,rfl⟩

theorem denseRange_assocRight : DenseRange (assocRight H₁ H₂ H₃) := by
  have h := dense_span_pure (H₁:=H₁) (H₂:=TensorCompletion H₂ H₃)
    (s:=univ) (t:=range fun p : H₂ × H₃ => pure p.1 p.2)
    (by rw [Submodule.span_univ]; exact dense_univ) dense_span_range_pure
  change Dense (LinearMap.range (assocRight H₁ H₂ H₃).toLinearMap :
    Set (TensorCompletion H₁ (TensorCompletion H₂ H₃)))
  refine h.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨⟨a,_⟩,⟨_,⟨b,c⟩,rfl⟩⟩,rfl⟩
  exact ⟨(a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c,rfl⟩

variable (H₁ H₂ H₃) in
def tensorAssoc : TensorCompletion (TensorCompletion H₁ H₂) H₃ ≃ₗᵢ[ℂ]
    TensorCompletion H₁ (TensorCompletion H₂ H₃) :=
  denseEquiv (W:=(H₁ ⊗[ℂ] H₂) ⊗[ℂ] H₃) (X:=TensorCompletion (TensorCompletion H₁ H₂) H₃)
    (Y:=TensorCompletion H₁ (TensorCompletion H₂ H₃)) (assocLeft H₁ H₂ H₃) (assocRight H₁ H₂ H₃)
    (denseRange_assocLeft (H₁:=H₁) (H₂:=H₂) (H₃:=H₃))
    (denseRange_assocRight (H₁:=H₁) (H₂:=H₂) (H₃:=H₃))

theorem tensorAssoc_pure (a : H₁) (b : H₂) (c : H₃) :
    tensorAssoc H₁ H₂ H₃ (pure (pure a b) c)=pure a (pure b c) :=
  denseEquiv_apply _ _ _ _ ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c)

end TensorHilbert

open TensorHilbert

namespace FockSpace

variable {E F E' F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

def sumIsometry (U : E →ₗᵢ[ℝ] E') (V : F →ₗᵢ[ℝ] F') :
    WithLp 2 (E × F) →ₗᵢ[ℝ] WithLp 2 (E' × F') where
  __ := (WithLp.linearEquiv 2 ℝ (E' × F')).symm.toLinearMap ∘ₗ
    (U.toLinearMap.prodMap V.toLinearMap) ∘ₗ (WithLp.linearEquiv 2 ℝ (E × F)).toLinearMap
  norm_map' x := by
    change ‖WithLp.toLp 2 (U x.fst,V x.snd)‖=‖x‖
    rw [WithLp.prod_norm_eq_of_L2,WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖U x.fst‖^2+‖V x.snd‖^2)=_
    rw [U.norm_map,V.norm_map]

theorem sumIsometry_inl (U : E →ₗᵢ[ℝ] E') (V : F →ₗᵢ[ℝ] F') (x : E) :
    sumIsometry U V (inl E F x)=inl E' F' (U x) := by
  change WithLp.toLp 2 (U x,V 0)=WithLp.toLp 2 (U x,0)
  rw [map_zero]

theorem sumIsometry_inr (U : E →ₗᵢ[ℝ] E') (V : F →ₗᵢ[ℝ] F') (y : F) :
    sumIsometry U V (inr E F y)=inr E' F' (V y) := by
  change WithLp.toLp 2 (U 0,V y)=WithLp.toLp 2 (0,V y)
  rw [map_zero]

def sumEquiv (U : E ≃ₗᵢ[ℝ] E') (V : F ≃ₗᵢ[ℝ] F') :
    WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E' × F') where
  __ := (sumIsometry U.toLinearIsometry V.toLinearIsometry).toLinearMap
  invFun := sumIsometry U.symm.toLinearIsometry V.symm.toLinearIsometry
  left_inv x := by
    change WithLp.toLp 2 (U.symm (U x.fst),V.symm (V x.snd))=x
    rw [U.symm_apply_apply,V.symm_apply_apply]
    rfl
  right_inv x := by
    change WithLp.toLp 2 (U (U.symm x.fst),V (V.symm x.snd))=x
    rw [U.apply_symm_apply,V.apply_symm_apply]
    rfl
  norm_map' := (sumIsometry U.toLinearIsometry V.toLinearIsometry).norm_map

theorem pairVector_ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {S T : Fock (WithLp 2 (E × F)) →L[ℂ] G}
    (h : ∀ (p : Mode E) (q : Mode F),S (vector (pairMode p q))=T (vector (pairMode p q))) : S=T := by
  refine ContinuousLinearMap.ext_on dense_span_pairVector ?_
  rintro _ ⟨⟨p,q⟩,rfl⟩
  exact h p q

theorem pairMode_map (U : E →ₗᵢ[ℝ] E') (V : F →ₗᵢ[ℝ] F') (p : Mode E) (q : Mode F) :
    (pairMode p q).map (sumIsometry U V)=pairMode (p.map U) (q.map V) := by
  have h {a b : ℕ} (x : Fin a → E) (y : Fin b → F) :
      sumIsometry U V ∘ Fin.append (inl E F ∘ x) (inr E F ∘ y)=
        Fin.append (inl E' F' ∘ U ∘ x) (inr E' F' ∘ V ∘ y) := by
    refine funext fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Function.comp_apply,Fin.append_left,Fin.append_left]
      exact sumIsometry_inl U V _
    · rw [Function.comp_apply,Fin.append_right,Fin.append_right]
      exact sumIsometry_inr U V _
  change Mode.mk (p.bosons+q.bosons) (p.fermions+q.fermions)
    (sumIsometry U V ∘ Fin.append (inl E F ∘ p.boson) (inr E F ∘ q.boson))
    (sumIsometry U V ∘ Fin.append (inl E F ∘ p.fermion) (inr E F ∘ q.fermion))=_
  rw [h,h]
  rfl

theorem split_secondQuantization (U : E →ₗᵢ[ℝ] E') (V : F →ₗᵢ[ℝ] F')
    (ξ : Fock (WithLp 2 (E × F))) :
    split (secondQuantization (sumIsometry U V) ξ)=
      rectOp (secondQuantization U).toContinuousLinearMap
        (secondQuantization V).toContinuousLinearMap (split ξ) := by
  have h : (split (E:=E') (F:=F')).toLinearIsometry.toContinuousLinearMap.comp
      (secondQuantization (sumIsometry U V)).toContinuousLinearMap=
      (rectOp (secondQuantization U).toContinuousLinearMap
        (secondQuantization V).toContinuousLinearMap).comp
        (split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap := by
    refine pairVector_ext fun p q => ?_
    change split (secondQuantization (sumIsometry U V) (vector (pairMode p q)))=
      rectOp (secondQuantization U).toContinuousLinearMap
        (secondQuantization V).toContinuousLinearMap (split (vector (pairMode p q)))
    rw [secondQuantization_vector,pairMode_map,split_pairMode,split_pairMode,rectOp_pure]
    change _=TensorHilbert.pure (secondQuantization U (vector p)) (secondQuantization V (vector q))
    rw [secondQuantization_vector,secondQuantization_vector]
  exact congrArg (fun T : Fock (WithLp 2 (E × F)) →L[ℂ] TensorFock E' F' => T ξ) h

theorem split_parity (ξ : Fock (WithLp 2 (E × F))) :
    split (parity (WithLp 2 (E × F)) ξ)=tensorOp (parity E) (parity F) (split ξ) := by
  have h : (split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap.comp
      (parity (WithLp 2 (E × F)))=(tensorOp (parity E) (parity F)).comp
        (split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap := by
    refine pairVector_ext fun p q => ?_
    change split (parity (WithLp 2 (E × F)) (vector (pairMode p q)))=
      tensorOp (parity E) (parity F) (split (vector (pairMode p q)))
    have hs : sign (pairMode p q)=sign p*sign q := pow_add _ _ _
    rw [parity_vector,map_smul,split_pairMode,tensorOp_pure,parity_vector,parity_vector,
      pure_smul_left,pure_smul_right,smul_smul,hs]
  exact congrArg (fun T : Fock (WithLp 2 (E × F)) →L[ℂ] TensorFock E F => T ξ) h

theorem twistOp_tensorOp (S : Fock E →L[ℂ] Fock E) (T : Fock F →L[ℂ] Fock F)
    (hS : parity E*S=S*parity E) (hT : parity F*T=T*parity F) :
    twistOp E F*tensorOp S T=tensorOp S T*twistOp E F := by
  have h₁ : ((1/2 : ℂ) • (1+parity E))*S=S*((1/2 : ℂ) • (1+parity E)) := by
    rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,hS]
  have h₂ : ((1/2 : ℂ) • (1-parity E))*S=S*((1/2 : ℂ) • (1-parity E)) := by
    rw [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,one_mul,mul_one,hS]
  rw [twistOp,add_mul,mul_add,← tensorOp_mul,← tensorOp_mul,← tensorOp_mul,← tensorOp_mul,
    h₁,h₂,one_mul,mul_one,hT]

theorem monomial_cast {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k k' l : ℕ}
    (h : k=k') (u : Fin k' → H) (v : Fin l → H) : monomial (u ∘ Fin.cast h) v=monomial u v := by
  subst h
  rfl

theorem monomial_const_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H)
    (n : ℕ) {l : ℕ} (v : Fin l → H) :
    monomial (fun _ : Fin n => x+y) v=∑ k ∈ Finset.range (n+1),
      (n.choose k : ℂ) • monomial (Fin.append (fun _ : Fin k => x) (fun _ : Fin (n-k) => y)) v := by
  classical
  let g (k : ℕ) := monomial (Fin.append (fun _ : Fin k => x) (fun _ : Fin (n-k) => y)) v
  have h (s : Finset (Fin n)) :
      monomial (s.piecewise (fun _ => x) (fun _ => y)) v=g s.card := by
    have hc : sᶜ.card=n-s.card := by rw [Finset.card_compl,Fintype.card_fin]
    have hn : s.card+(n-s.card)=n := by
      have := s.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    let τ : Fin (s.card+(n-s.card)) ≃ Fin n :=
      finSumFinEquiv.symm.trans (finSumEquivOfFinset rfl hc)
    have hτ : s.piecewise (fun _ => x) (fun _ => y) ∘ τ=
        Fin.append (fun _ : Fin s.card => x) (fun _ : Fin (n-s.card) => y) := by
      refine funext fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have hi : τ (Fin.castAdd _ i) ∈ s := by
          change finSumEquivOfFinset rfl hc (finSumFinEquiv.symm (Fin.castAdd _ i)) ∈ s
          rw [finSumFinEquiv_symm_apply_castAdd,finSumEquivOfFinset_inl]
          exact Finset.orderEmbOfFin_mem _ _ _
        rw [Function.comp_apply,Finset.piecewise_eq_of_mem _ _ _ hi,Fin.append_left]
      · have hi : τ (Fin.natAdd _ i) ∉ s := by
          change finSumEquivOfFinset rfl hc (finSumFinEquiv.symm (Fin.natAdd _ i)) ∉ s
          rw [finSumFinEquiv_symm_apply_natAdd,finSumEquivOfFinset_inr]
          exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)
        rw [Function.comp_apply,Finset.piecewise_eq_of_notMem _ _ _ hi,Fin.append_right]
    have he : s.piecewise (fun _ => x) (fun _ => y)=
        (Fin.append (fun _ : Fin s.card => x) (fun _ : Fin (n-s.card) => y) ∘ Fin.cast hn.symm) ∘
          (τ.symm.trans (finCongr hn) : Equiv.Perm (Fin n)) := by
      rw [← hτ]
      refine funext fun i => ?_
      change _=s.piecewise (fun _ => x) (fun _ => y)
        (τ (Fin.cast hn.symm (Fin.cast hn (τ.symm i))))
      rw [show Fin.cast hn.symm (Fin.cast hn (τ.symm i))=τ.symm i from Fin.ext rfl,
        τ.apply_symm_apply]
    rw [he,monomial_perm,monomial_cast]
  have hs := (bosonMap n v).map_add_univ (fun _ => x) (fun _ => y)
  change monomial (fun _ : Fin n => x+y) v=
    ∑ s : Finset (Fin n),monomial (s.piecewise (fun _ => x) (fun _ => y)) v at hs
  rw [hs,Finset.sum_congr rfl fun s _ => h s,← Finset.powerset_univ,
    Finset.sum_powerset_apply_card,Finset.card_univ,Fintype.card_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ]

theorem coherentCoefficient_mul_choose {n k : ℕ} (h : k ≤ n) :
    coherentCoefficient n*n.choose k=coherentCoefficient k*coherentCoefficient (n-k) := by
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hk : (k.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hm : ((n-k).factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n-k).factorial_ne_zero
  have hn : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hp : Real.sqrt 2^k*Real.sqrt 2^(n-k)=Real.sqrt 2^n := by
    rw [← pow_add,Nat.add_sub_cancel' h]
  unfold coherentCoefficient
  rw [Nat.cast_choose ℝ h,← hp]
  field_simp

theorem split_coherentTerm (a : E) (b : F) {k l : ℕ} (v : Fin k → E) (w : Fin l → F) (n : ℕ) :
    split (coherentTerm (WithLp.toLp 2 (a,b)) (Fin.append (inl E F ∘ v) (inr E F ∘ w)) n)=
      ∑ i ∈ Finset.range (n+1),
        TensorHilbert.pure (coherentTerm a v i) (coherentTerm b w (n-i)) := by
  have hx : WithLp.toLp 2 (a,b)=inl E F a+inr E F b := by
    change _=WithLp.toLp 2 (a,0)+WithLp.toLp 2 (0,b)
    rw [← WithLp.toLp_add,Prod.mk_add_mk,add_zero,zero_add]
  have hp (i : ℕ) : split (monomial (Fin.append (fun _ : Fin i => inl E F a)
      (fun _ : Fin (n-i) => inr E F b)) (Fin.append (inl E F ∘ v) (inr E F ∘ w)))=
      TensorHilbert.pure (monomial (fun _ : Fin i => a) v) (monomial (fun _ : Fin (n-i) => b) w) :=
    split_pairMode ⟨i,k,fun _ => a,v⟩ ⟨n-i,l,fun _ => b,w⟩
  rw [coherentTerm,hx,monomial_const_add,map_smul,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc : (coherentCoefficient n : ℂ)*(n.choose i : ℂ)=
      (coherentCoefficient i : ℂ)*(coherentCoefficient (n-i) : ℂ) := by
    exact_mod_cast coherentCoefficient_mul_choose hi'
  rw [map_smul,hp,smul_smul,hc,coherentTerm,coherentTerm,pure_smul_left,pure_smul_right,smul_smul]

theorem split_coherent (a : E) (b : F) {k l : ℕ} (v : Fin k → E) (w : Fin l → F) :
    split (coherent (WithLp.toLp 2 (a,b)) (Fin.append (inl E F ∘ v) (inr E F ∘ w)))=
      TensorHilbert.pure (coherent a v) (coherent b w) := by
  let x := WithLp.toLp 2 (a,b)
  let z := Fin.append (inl E F ∘ v) (inr E F ∘ w)
  have h : split (∑' n,coherentTerm x z n)=
      TensorHilbert.pure (∑' n,coherentTerm a v n) (∑' n,coherentTerm b w n) := by
    apply (split (E:=E) (F:=F)).symm.injective
    rw [(split (E:=E) (F:=F)).symm_apply_apply]
    refine sub_eq_zero.mp (eq_zero_of_inner (dense_span_pairVector (E:=E) (F:=F)) ?_)
    rintro _ ⟨⟨p,q⟩,rfl⟩
    rw [inner_sub_right,sub_eq_zero]
    have hi (ξ : Fock (WithLp 2 (E × F))) :
        ⟪vector (pairMode p q),ξ⟫_ℂ=⟪TensorHilbert.pure (vector p) (vector q),split ξ⟫_ℂ := by
      rw [← split_pairMode,(split (E:=E) (F:=F)).inner_map_map]
    rw [hi (split.symm _),split.apply_symm_apply,inner_pure]
    let α (n : ℕ) := ⟪vector p,coherentTerm a v n⟫_ℂ
    let β (n : ℕ) := ⟪vector q,coherentTerm b w n⟫_ℂ
    have hα : Summable fun n => ‖α n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_inner_le_norm _ _)
        ((summable_norm_coherentTerm a v).mul_left ‖vector p‖)
    have hβ : Summable fun n => ‖β n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_inner_le_norm _ _)
        ((summable_norm_coherentTerm b w).mul_left ‖vector q‖)
    have ha : ⟪vector p,∑' n,coherentTerm a v n⟫_ℂ=∑' n,α n :=
      (innerSL ℂ (vector p)).map_tsum (summable_coherentTerm a v)
    have hb : ⟪vector q,∑' n,coherentTerm b w n⟫_ℂ=∑' n,β n :=
      (innerSL ℂ (vector q)).map_tsum (summable_coherentTerm b w)
    have hz : ⟪vector (pairMode p q),∑' n,coherentTerm x z n⟫_ℂ=
        ∑' n,⟪vector (pairMode p q),coherentTerm x z n⟫_ℂ :=
      (innerSL ℂ (vector (pairMode p q))).map_tsum (summable_coherentTerm x z)
    rw [ha,hb,hz,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hα hβ]
    refine tsum_congr fun n => ?_
    rw [hi,split_coherentTerm,inner_sum]
    exact Finset.sum_congr rfl fun i _ => inner_pure _ _ _ _
  have hn : ‖x‖^2=‖a‖^2+‖b‖^2 := WithLp.prod_norm_sq_eq_of_L2 x
  have he : (Real.exp (-(‖x‖^2/4)) : ℂ)=
      (Real.exp (-(‖a‖^2/4)) : ℂ)*(Real.exp (-(‖b‖^2/4)) : ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add,hn]
    congr 2
    ring
  rw [coherent,coherent,coherent,map_smul,h,he,pure_smul_left,pure_smul_right,smul_smul]

theorem dense_span_coherent_pair :
    Dense (Submodule.span ℂ (range fun p : CoherentIndex E × CoherentIndex F =>
      coherent (WithLp.toLp 2 (p.1.1,p.2.1))
        (Fin.append (inl E F ∘ p.1.2.2) (inr E F ∘ p.2.2.2))) :
      Set (Fock (WithLp 2 (E × F)))) := by
  have hd := TensorHilbert.dense_span_pure (s:=range (coherentVector (H:=E)))
    (t:=range (coherentVector (H:=F))) dense_span_coherentVector dense_span_coherentVector
  have h := (split (E:=E) (F:=F)).symm.surjective.denseRange.dense_image
    (split (E:=E) (F:=F)).symm.continuous hd
  refine h.mono ?_
  rintro _ ⟨z,hz,rfl⟩
  have hle : Submodule.span ℂ (range fun a : range (coherentVector (H:=E)) ×
      range (coherentVector (H:=F)) => TensorHilbert.pure a.1.val a.2.val) ≤
      Submodule.comap (split (E:=E) (F:=F)).symm.toLinearEquiv.toLinearMap
        (Submodule.span ℂ (range fun p : CoherentIndex E × CoherentIndex F =>
          coherent (WithLp.toLp 2 (p.1.1,p.2.1))
            (Fin.append (inl E F ∘ p.1.2.2) (inr E F ∘ p.2.2.2)))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨⟨_,⟨a,k,v⟩,rfl⟩,⟨_,⟨b,l,w⟩,rfl⟩⟩,rfl⟩
    refine Submodule.subset_span ⟨(⟨a,k,v⟩,⟨b,l,w⟩),?_⟩
    change _=split.symm (TensorHilbert.pure (coherent a v) (coherent b w))
    rw [← split_coherent,split.symm_apply_apply]
  exact hle hz

theorem coherent_pair_ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {S T : Fock (WithLp 2 (E × F)) →L[ℂ] G}
    (h : ∀ (a : E) (b : F) (k l : ℕ) (v : Fin k → E) (w : Fin l → F),
      S (coherent (WithLp.toLp 2 (a,b)) (Fin.append (inl E F ∘ v) (inr E F ∘ w)))=
        T (coherent (WithLp.toLp 2 (a,b)) (Fin.append (inl E F ∘ v) (inr E F ∘ w)))) : S=T := by
  refine ContinuousLinearMap.ext_on dense_span_coherent_pair ?_
  rintro _ ⟨⟨⟨a,k,v⟩,⟨b,l,w⟩⟩,rfl⟩
  exact h a b k l v w

theorem split_translation (a : E) (b : F) (ξ : Fock (WithLp 2 (E × F))) :
    split (translation (WithLp.toLp 2 (a,b)) ξ)=
      tensorOp (translation a).toLinearIsometry.toContinuousLinearMap
        (translation b).toLinearIsometry.toContinuousLinearMap (split ξ) := by
  have h : (split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap.comp
      (translation (WithLp.toLp 2 (a,b))).toLinearIsometry.toContinuousLinearMap=
      (tensorOp (translation a).toLinearIsometry.toContinuousLinearMap
        (translation b).toLinearIsometry.toContinuousLinearMap).comp
        (split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap := by
    refine coherent_pair_ext fun c d k l v w => ?_
    change split (translation (WithLp.toLp 2 (a,b)) (coherent (WithLp.toLp 2 (c,d))
        (Fin.append (inl E F ∘ v) (inr E F ∘ w))))=
      tensorOp (translation a).toLinearIsometry.toContinuousLinearMap
        (translation b).toLinearIsometry.toContinuousLinearMap
        (split (coherent (WithLp.toLp 2 (c,d)) (Fin.append (inl E F ∘ v) (inr E F ∘ w))))
    rw [translation_coherent,← WithLp.toLp_add,Prod.mk_add_mk,split_coherent,split_coherent,
      tensorOp_pure]
    change _=TensorHilbert.pure (translation a (coherent c v)) (translation b (coherent d w))
    rw [translation_coherent,translation_coherent]
  exact congrArg (fun T : Fock (WithLp 2 (E × F)) →L[ℂ] TensorFock E F => T ξ) h

theorem split_affineAction (U : E ≃ₗᵢ[ℝ] E) (V : F ≃ₗᵢ[ℝ] F) (a : E) (b : F)
    (ξ : Fock (WithLp 2 (E × F))) :
    split (affineAction (sumEquiv U V) (WithLp.toLp 2 (a,b)) ξ)=
      tensorOp (affineAction U a).toLinearIsometry.toContinuousLinearMap
        (affineAction V b).toLinearIsometry.toContinuousLinearMap (split ξ) := by
  change split (translation (WithLp.toLp 2 (a,b))
    (secondQuantization (sumIsometry U.toLinearIsometry V.toLinearIsometry) ξ))=_
  rw [split_translation,split_secondQuantization]
  change (tensorOp (translation a).toLinearIsometry.toContinuousLinearMap
      (translation b).toLinearIsometry.toContinuousLinearMap*
      tensorOp (secondQuantization U.toLinearIsometry).toContinuousLinearMap
        (secondQuantization V.toLinearIsometry).toContinuousLinearMap) (split ξ)=_
  rw [← tensorOp_mul]
  rfl

theorem split_secondQuantizationEquiv (U : E ≃ₗᵢ[ℝ] E') (V : F ≃ₗᵢ[ℝ] F')
    (ξ : Fock (WithLp 2 (E × F))) :
    split (secondQuantizationEquiv (sumEquiv U V) ξ)=
      tensorCongr (secondQuantizationEquiv U) (secondQuantizationEquiv V) (split ξ) := by
  change split (secondQuantization (sumIsometry U.toLinearIsometry V.toLinearIsometry) ξ)=_
  rw [split_secondQuantization]
  have h : rectOp (secondQuantization U.toLinearIsometry).toContinuousLinearMap
      (secondQuantization V.toLinearIsometry).toContinuousLinearMap=
      (tensorCongr (secondQuantizationEquiv U)
        (secondQuantizationEquiv V)).toLinearIsometry.toContinuousLinearMap := by
    refine ext_pure fun a b => ?_
    change _=tensorCongr (secondQuantizationEquiv U) (secondQuantizationEquiv V)
      (TensorHilbert.pure a b)
    rw [rectOp_pure,tensorCongr_pure]
    rfl
  rw [h]
  rfl

theorem comp_fin_append {X Y : Type*} {m n : ℕ} (f : X → Y) (a : Fin m → X) (b : Fin n → X) :
    f ∘ Fin.append a b=Fin.append (f ∘ a) (f ∘ b) := by
  refine funext fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Function.comp_apply,Fin.append_left,Fin.append_left,Function.comp_apply]
  · rw [Function.comp_apply,Fin.append_right,Fin.append_right,Function.comp_apply]

theorem monomial_cast₂ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k k' l l' : ℕ}
    (h : k=k') (h' : l=l') (u : Fin k' → H) (v : Fin l' → H) :
    monomial (u ∘ Fin.cast h) (v ∘ Fin.cast h')=monomial u v := by
  subst h h'
  rfl

theorem exists_append_swap {X : Type*} {m n : ℕ} (x : Fin m → X) (y : Fin n → X) :
    ∃ ρ : Equiv.Perm (Fin (m+n)),Equiv.Perm.sign ρ=(-1)^(m*n) ∧
      Fin.append x y=(Fin.append y x ∘ Fin.cast (Nat.add_comm m n)) ∘ ρ := by
  let ρ : Equiv.Perm (Fin (m+n)) := finAddFlip.trans (finCongr (Nat.add_comm n m))
  have hv (N k : ℕ) (i : Fin N) : ((finRotate N^k) i).val=(i.val+k)%N := by
    induction k with
    | zero => rw [pow_zero,Equiv.Perm.one_apply,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      have := i.neZero
      rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.val_add,ih,Fin.val_one',
        Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  have hρ : ρ=finRotate (m+n)^n := by
    refine Equiv.ext fun i => Fin.ext ?_
    rw [hv]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h : (ρ (Fin.castAdd n j)).val=n+j.val := by
        change (finAddFlip (Fin.castAdd n j)).val=_
        rw [finAddFlip_apply_castAdd]
        rfl
      have hj := j.isLt
      rw [h,Fin.val_castAdd,Nat.mod_eq_of_lt (by omega),Nat.add_comm]
    · have h : (ρ (Fin.natAdd m j)).val=j.val := by
        change (finAddFlip (Fin.natAdd m j)).val=_
        rw [finAddFlip_apply_natAdd]
        rfl
      have hj := j.isLt
      rw [h,Fin.val_natAdd,show m+j.val+n=(m+n)+j.val by omega,Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
  refine ⟨ρ,?_,?_⟩
  · have he : (m+n-1)*n=m*n+n*(n-1) := by
      cases n with
      | zero => simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      | succ k =>
        rw [show m+(k+1)-1=m+k from by omega,show k+1-1=k from rfl]
        ring
    rw [hρ,map_pow,sign_finRotate,← pow_mul,he,pow_add,(Nat.even_mul_pred_self n).neg_one_pow,
      mul_one]
  · refine funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change _=Fin.append y x (Fin.cast (Nat.add_comm m n) (ρ (Fin.castAdd n j)))
      have h : Fin.cast (Nat.add_comm m n) (ρ (Fin.castAdd n j))=finAddFlip (Fin.castAdd n j) :=
        Fin.ext rfl
      rw [h,finAddFlip_apply_castAdd,Fin.append_left,Fin.append_right]
    · change _=Fin.append y x (Fin.cast (Nat.add_comm m n) (ρ (Fin.natAdd m j)))
      have h : Fin.cast (Nat.add_comm m n) (ρ (Fin.natAdd m j))=finAddFlip (Fin.natAdd m j) :=
        Fin.ext rfl
      rw [h,finAddFlip_apply_natAdd,Fin.append_right,Fin.append_left]

theorem monomial_append_swap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b c d : ℕ} (x : Fin a → H) (y : Fin b → H) (z : Fin c → H) (w : Fin d → H) :
    monomial (Fin.append x y) (Fin.append z w)=
      (-1 : ℂ)^(c*d) • monomial (Fin.append y x) (Fin.append w z) := by
  obtain ⟨σ,_,hσ⟩ := exists_append_swap x y
  obtain ⟨τ,hs,hτ⟩ := exists_append_swap z w
  rw [hσ,hτ,monomial_perm,monomial_fermion_perm,monomial_cast₂,hs]
  push_cast
  rfl

theorem split_swap (ξ : Fock (WithLp 2 (E × F))) :
    split (secondQuantizationEquiv (LinearIsometryEquiv.withLpProdComm 2 ℝ E F) ξ)=
      tensorComm (Fock E) (Fock F) (twist E F (split ξ)) := by
  have h : (split (E:=F) (F:=E)).toLinearIsometry.toContinuousLinearMap.comp
      (secondQuantizationEquiv
        (LinearIsometryEquiv.withLpProdComm 2 ℝ E F)).toLinearIsometry.toContinuousLinearMap=
      (tensorComm (Fock E) (Fock F)).toLinearIsometry.toContinuousLinearMap.comp
        ((twistOp E F).comp (split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap) := by
    refine pairVector_ext fun p q => ?_
    change split (secondQuantization
        (LinearIsometryEquiv.withLpProdComm 2 ℝ E F).toLinearIsometry (vector (pairMode p q)))=
      tensorComm (Fock E) (Fock F) (twistOp E F (split (vector (pairMode p q))))
    have hv : secondQuantization (LinearIsometryEquiv.withLpProdComm 2 ℝ E F).toLinearIsometry
        (vector (pairMode p q))=
        (-1 : ℂ)^(p.fermions*q.fermions) • vector (pairMode q p) := by
      let c := (LinearIsometryEquiv.withLpProdComm 2 ℝ E F).toLinearIsometry
      have hc {a b : ℕ} (x : Fin a → E) (y : Fin b → F) :
          c ∘ Fin.append (inl E F ∘ x) (inr E F ∘ y)=
            Fin.append (inr F E ∘ x) (inl F E ∘ y) := by
        refine funext fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Function.comp_apply,Fin.append_left,Fin.append_left]
          rfl
        · rw [Function.comp_apply,Fin.append_right,Fin.append_right]
          rfl
      rw [secondQuantization_vector]
      change monomial (c ∘ Fin.append (inl E F ∘ p.boson) (inr E F ∘ q.boson))
        (c ∘ Fin.append (inl E F ∘ p.fermion) (inr E F ∘ q.fermion))=_
      rw [hc,hc,monomial_append_swap]
      rfl
    have ht : twistOp E F (TensorHilbert.pure (vector p) (vector q))=
        (-1 : ℂ)^(p.fermions*q.fermions) • TensorHilbert.pure (vector p) (vector q) := by
      rw [twistOp_pure,parity_vector,parity_vector,pow_mul]
      change TensorHilbert.pure ((1/2 : ℂ) • (vector p+(-1 : ℂ)^p.fermions • vector p)) (vector q)+
        TensorHilbert.pure ((1/2 : ℂ) • (vector p-(-1 : ℂ)^p.fermions • vector p))
          ((-1 : ℂ)^q.fermions • vector q)=_
      rcases neg_one_pow_eq_or ℂ p.fermions with h | h
      · rw [h,one_pow,one_smul,one_smul,sub_self,smul_zero,pure_zero_left,add_zero,
          ← two_smul ℂ (vector p),smul_smul]
        norm_num
      · rw [h,neg_one_smul,add_neg_cancel,smul_zero,pure_zero_left,zero_add,sub_neg_eq_add,
          ← two_smul ℂ (vector p),smul_smul,pure_smul_right]
        norm_num
    rw [hv,map_smul,split_pairMode,split_pairMode,ht,map_smul,tensorComm_pure]
  exact congrArg (fun T : Fock (WithLp 2 (E × F)) →L[ℂ] TensorFock F E => T ξ) h

section Assoc

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem secondQuantization_assoc_pairMode (p : Mode E) (q : Mode F) (r : Mode G) :
    secondQuantization (LinearIsometryEquiv.withLpProdAssoc 2 ℝ E F G).toLinearIsometry
      (vector (pairMode (pairMode p q) r))=vector (pairMode p (pairMode q r)) := by
  let c := (LinearIsometryEquiv.withLpProdAssoc 2 ℝ E F G).toLinearIsometry
  have h₁ (e : E) : c (inl (WithLp 2 (E × F)) G (inl E F e))=inl E (WithLp 2 (F × G)) e := by
    change WithLp.toLp 2 (e,WithLp.toLp 2 ((0:F),(0:G)))=WithLp.toLp 2 (e,0)
    rw [Prod.mk_zero_zero,WithLp.toLp_zero]
  have h₂ (f : F) : c (inl (WithLp 2 (E × F)) G (inr E F f))=
      inr E (WithLp 2 (F × G)) (inl F G f) := rfl
  have h₃ (g : G) : c (inr (WithLp 2 (E × F)) G g)=inr E (WithLp 2 (F × G)) (inr F G g) := rfl
  have h {a b d : ℕ} (x : Fin a → E) (y : Fin b → F) (z : Fin d → G) :
      c ∘ Fin.append (inl (WithLp 2 (E × F)) G ∘ Fin.append (inl E F ∘ x) (inr E F ∘ y))
          (inr (WithLp 2 (E × F)) G ∘ z)=
        Fin.append (inl E (WithLp 2 (F × G)) ∘ x)
          (inr E (WithLp 2 (F × G)) ∘ Fin.append (inl F G ∘ y) (inr F G ∘ z)) ∘
          Fin.cast (Nat.add_assoc a b d) := by
    rw [comp_fin_append (inl (WithLp 2 (E × F)) G),comp_fin_append c,comp_fin_append c,
      comp_fin_append (inr E (WithLp 2 (F × G))),Fin.append_assoc,
      show c ∘ inl (WithLp 2 (E × F)) G ∘ inl E F ∘ x=inl E (WithLp 2 (F × G)) ∘ x from
        funext fun i => h₁ _,
      show c ∘ inl (WithLp 2 (E × F)) G ∘ inr E F ∘ y=
          inr E (WithLp 2 (F × G)) ∘ inl F G ∘ y from funext fun i => h₂ _,
      show c ∘ inr (WithLp 2 (E × F)) G ∘ z=inr E (WithLp 2 (F × G)) ∘ inr F G ∘ z from
        funext fun i => h₃ _]
  rw [secondQuantization_vector]
  change monomial (c ∘ Fin.append
      (inl (WithLp 2 (E × F)) G ∘ Fin.append (inl E F ∘ p.boson) (inr E F ∘ q.boson))
      (inr (WithLp 2 (E × F)) G ∘ r.boson))
    (c ∘ Fin.append
      (inl (WithLp 2 (E × F)) G ∘ Fin.append (inl E F ∘ p.fermion) (inr E F ∘ q.fermion))
      (inr (WithLp 2 (E × F)) G ∘ r.fermion))=_
  rw [h,h,monomial_cast₂]
  rfl

theorem split_assoc (ξ : Fock (WithLp 2 (WithLp 2 (E × F) × G))) :
    tensorAssoc (Fock E) (Fock F) (Fock G)
        (tensorCongr (split (E:=E) (F:=F)) (LinearIsometryEquiv.refl ℂ (Fock G)) (split ξ))=
      tensorCongr (LinearIsometryEquiv.refl ℂ (Fock E)) (split (E:=F) (F:=G))
        (split (secondQuantizationEquiv (LinearIsometryEquiv.withLpProdAssoc 2 ℝ E F G) ξ)) := by
  let L := (tensorAssoc (Fock E) (Fock F) (Fock G)).toLinearIsometry.toContinuousLinearMap.comp
    (tensorCongr (split (E:=E) (F:=F))
      (LinearIsometryEquiv.refl ℂ (Fock G))).toLinearIsometry.toContinuousLinearMap
  let R := (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock E))
      (split (E:=F) (F:=G))).toLinearIsometry.toContinuousLinearMap.comp
    ((split (E:=E) (F:=WithLp 2 (F × G))).toLinearIsometry.toContinuousLinearMap.comp
      ((secondQuantizationEquiv
        (LinearIsometryEquiv.withLpProdAssoc 2 ℝ E F G)).toLinearIsometry.toContinuousLinearMap.comp
        (split (E:=WithLp 2 (E × F)) (F:=G)).symm.toLinearIsometry.toContinuousLinearMap))
  have h : L=R := by
    have hd := dense_span_pure
      (s:=range fun a : Mode E × Mode F => vector (pairMode a.1 a.2)) (t:=range (vector (H:=G)))
      dense_span_pairVector dense_span_vector
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨⟨⟨_,⟨p,q⟩,rfl⟩,⟨_,r,rfl⟩⟩,rfl⟩
    change tensorAssoc (Fock E) (Fock F) (Fock G)
        (tensorCongr (split (E:=E) (F:=F)) (LinearIsometryEquiv.refl ℂ (Fock G))
          (TensorHilbert.pure (vector (pairMode p q)) (vector r)))=
      tensorCongr (LinearIsometryEquiv.refl ℂ (Fock E)) (split (E:=F) (F:=G))
        (split (secondQuantization
          (LinearIsometryEquiv.withLpProdAssoc 2 ℝ E F G).toLinearIsometry
          ((split (E:=WithLp 2 (E × F)) (F:=G)).symm
            (TensorHilbert.pure (vector (pairMode p q)) (vector r)))))
    have hs : (split (E:=WithLp 2 (E × F)) (F:=G)).symm
        (TensorHilbert.pure (vector (pairMode p q)) (vector r))=
        vector (pairMode (pairMode p q) r) := by
      rw [← split_pairMode,split.symm_apply_apply]
    rw [hs,secondQuantization_assoc_pairMode,split_pairMode,tensorCongr_pure,tensorCongr_pure,
      split_pairMode]
    change tensorAssoc (Fock E) (Fock F) (Fock G)
        (TensorHilbert.pure (TensorHilbert.pure (vector p) (vector q)) (vector r))=
      TensorHilbert.pure (vector p) (split (vector (pairMode q r)))
    rw [tensorAssoc_pure,split_pairMode]
  have h' := congrArg (fun T => T (split ξ)) h
  change L (split ξ)=tensorCongr (LinearIsometryEquiv.refl ℂ (Fock E)) (split (E:=F) (F:=G))
    (split (secondQuantizationEquiv (LinearIsometryEquiv.withLpProdAssoc 2 ℝ E F G)
      ((split (E:=WithLp 2 (E × F)) (F:=G)).symm (split ξ)))) at h'
  rw [split.symm_apply_apply] at h'
  exact h'

end Assoc

end FockSpace

end Bost.Amenable.HigsonKasparov
