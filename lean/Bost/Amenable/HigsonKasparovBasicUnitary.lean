module

public import Bost.Amenable.HigsonKasparovBasicBlock

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open TensorHilbert FockSpace

section Geometry

variable {H N M Em En G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup Em] [InnerProductSpace ℝ Em] [NormedAddCommGroup En]
  [InnerProductSpace ℝ En] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def stageIsometry {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (σ : K ≃ₗᵢ[ℝ] WithLp 2 (N × E)) (b : K) :
    TensorFock N E ≃ₗᵢ[ℂ] Fock K :=
  (twist N E).trans (split.symm.trans ((secondQuantizationEquiv σ.symm).trans (translation b)))

theorem split_coordinates (ρ : WithLp 2 (N × En) ≃ₗᵢ[ℝ] M)
    (ec : WithLp 2 (Em × En) ≃ₗᵢ[ℝ] G) (σP : H ≃ₗᵢ[ℝ] WithLp 2 (M × Em))
    (σQ : H ≃ₗᵢ[ℝ] WithLp 2 (N × G))
    (hL : ∀ (u : N) (v : Em) (d : En), σQ.symm (WithLp.toLp 2 (u,ec (WithLp.toLp 2 (v,d))))=
      σP.symm (WithLp.toLp 2 (ρ (WithLp.toLp 2 (u,d)),v)))
    (X : Fock (WithLp 2 (WithLp 2 (N × En) × Em))) :
    secondQuantizationEquiv σQ.symm (secondQuantizationEquiv
        (sumEquiv (LinearIsometryEquiv.refl ℝ N) ec) (secondQuantizationEquiv
          (sumEquiv (LinearIsometryEquiv.refl ℝ N) (LinearIsometryEquiv.withLpProdComm 2 ℝ En Em))
          (secondQuantizationEquiv (LinearIsometryEquiv.withLpProdAssoc 2 ℝ N En Em) X)))=
      secondQuantizationEquiv σP.symm (secondQuantizationEquiv
        (sumEquiv ρ (LinearIsometryEquiv.refl ℝ Em)) X) := by
  change secondQuantization σQ.symm.toLinearIsometry (secondQuantization _
      (secondQuantization _ (secondQuantization _ X)))=
    secondQuantization σP.symm.toLinearIsometry (secondQuantization _ X)
  simp only [secondQuantization_comp]
  refine congrArg (fun f => secondQuantization f X) (LinearIsometry.ext fun x => ?_)
  exact hL x.fst.fst x.snd x.fst.snd

theorem stageIsometry_block (ρ : WithLp 2 (N × En) ≃ₗᵢ[ℝ] M)
    (ec : WithLp 2 (Em × En) ≃ₗᵢ[ℝ] G) (σP : H ≃ₗᵢ[ℝ] WithLp 2 (M × Em))
    (σQ : H ≃ₗᵢ[ℝ] WithLp 2 (N × G)) (bP bQ : H) (be : G)
    (hb : σQ.symm (WithLp.toLp 2 ((0 : N),be))+bQ=bP)
    (hL : ∀ (u : N) (v : Em) (d : En), σQ.symm (WithLp.toLp 2 (u,ec (WithLp.toLp 2 (v,d))))=
      σP.symm (WithLp.toLp 2 (ρ (WithLp.toLp 2 (u,d)),v)))
    (p : Mode N) (q : Mode En) (v : Fock Em) :
    stageIsometry σQ bQ (TensorHilbert.pure (vector p)
        (blockIsometry ec be (TensorHilbert.pure v (vector q))))=
      stageIsometry σP bP (TensorHilbert.pure ((complementIsometry ρ).symm
        (TensorHilbert.pure (vector p) (vector q))) v) := by
  set u : Fock N := vector p with hu
  set d : Fock En := vector q with hd
  have hup : parity N u=(-1:ℂ)^p.fermions • u := parity_vector p
  have hdp : parity En d=(-1:ℂ)^q.fermions • d := parity_vector q
  set d' : Fock En := (parity En^p.fermions) d with hd'
  set v' : Fock Em := (parity Em^p.fermions) v with hv'
  set w : Fock Em := (parity Em^(p.fermions+q.fermions)) v with hw
  have hd'e : d'=(-1:ℂ)^(q.fermions*p.fermions) • d := parity_pow_eigen d _ _ hdp
  have hd'p : parity En d'=(-1:ℂ)^q.fermions • d' := by
    rw [hd'e,map_smul,hdp,smul_comm]
  have hξ : (complementIsometry ρ).symm (TensorHilbert.pure u d)=
      secondQuantizationEquiv ρ (split.symm (TensorHilbert.pure u d')) := by
    rw [complementIsometry_symm_apply,twist_pure_eigen u _ hup]
  have hξp : parity M ((complementIsometry ρ).symm (TensorHilbert.pure u d))=
      (-1:ℂ)^(p.fermions+q.fermions) • (complementIsometry ρ).symm (TensorHilbert.pure u d) := by
    rw [hξ,← parity_secondQuantization,parity_split_symm_pure,hup,hd'p,pure_smul_left,
      pure_smul_right,smul_smul,← pow_add,map_smul,map_smul]
  have hR : stageIsometry σP bP (TensorHilbert.pure ((complementIsometry ρ).symm
        (TensorHilbert.pure u d)) v)=
      translation bP (secondQuantizationEquiv σP.symm (secondQuantizationEquiv
        (sumEquiv ρ (LinearIsometryEquiv.refl ℝ Em))
        (split.symm (TensorHilbert.pure (split.symm (TensorHilbert.pure u d')) w)))) := by
    change translation bP (secondQuantizationEquiv σP.symm (split.symm (twist M Em
      (TensorHilbert.pure ((complementIsometry ρ).symm (TensorHilbert.pure u d)) v))))=_
    rw [twist_pure_eigen _ _ hξp,hξ]
    refine congrArg (fun z => translation bP (secondQuantizationEquiv σP.symm z)) ?_
    refine split.injective ?_
    rw [split.apply_symm_apply,split_secondQuantizationEquiv,split.apply_symm_apply,
      tensorCongr_pure]
    change _=TensorHilbert.pure _ (secondQuantization LinearIsometry.id w)
    rw [secondQuantization_id]
  have hX : secondQuantizationEquiv
        (sumEquiv (LinearIsometryEquiv.refl ℝ N) (LinearIsometryEquiv.withLpProdComm 2 ℝ En Em))
        (secondQuantizationEquiv (LinearIsometryEquiv.withLpProdAssoc 2 ℝ N En Em)
          (split.symm (TensorHilbert.pure (split.symm (TensorHilbert.pure u d')) w)))=
      split.symm (TensorHilbert.pure u (split.symm (TensorHilbert.pure v' d'))) := by
    have h₁ : split (secondQuantizationEquiv (LinearIsometryEquiv.withLpProdAssoc 2 ℝ N En Em)
          (split.symm (TensorHilbert.pure (split.symm (TensorHilbert.pure u d')) w)))=
        TensorHilbert.pure u (split.symm (TensorHilbert.pure d' w)) := by
      have h := split_assoc (E:=N) (F:=En) (G:=Em)
        (split.symm (TensorHilbert.pure (split.symm (TensorHilbert.pure u d')) w))
      rw [split.apply_symm_apply,tensorCongr_pure,split.apply_symm_apply,
        LinearIsometryEquiv.coe_refl,id_eq,tensorAssoc_pure] at h
      have h' := congrArg (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N))
        (split (E:=En) (F:=Em)).symm) h
      rw [tensorCongr_pure] at h'
      refine Eq.trans ?_ h'.symm
      have hc (z : TensorCompletion (Fock N) (Fock (WithLp 2 (En × Em)))) :
          tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N)) (split (E:=En) (F:=Em)).symm
            (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N)) (split (E:=En) (F:=Em)) z)=z := by
        have h : (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N))
              (split (E:=En) (F:=Em)).symm).toLinearIsometry.toContinuousLinearMap.comp
              (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N))
                (split (E:=En) (F:=Em))).toLinearIsometry.toContinuousLinearMap=
            ContinuousLinearMap.id ℂ _ := by
          refine ext_pure fun a b => ?_
          change tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N)) (split (E:=En) (F:=Em)).symm
            (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N)) (split (E:=En) (F:=Em))
              (TensorHilbert.pure a b))=TensorHilbert.pure a b
          rw [tensorCongr_pure,tensorCongr_pure,LinearIsometryEquiv.symm_apply_apply]
          rfl
        exact congrArg (fun T : TensorCompletion (Fock N) (Fock (WithLp 2 (En × Em))) →L[ℂ]
          TensorCompletion (Fock N) (Fock (WithLp 2 (En × Em))) => T z) h
      exact (hc _).symm
    have h₂ : secondQuantizationEquiv (LinearIsometryEquiv.withLpProdComm 2 ℝ En Em)
          (split.symm (TensorHilbert.pure d' w))=split.symm (TensorHilbert.pure v' d') := by
      refine split.injective ?_
      rw [split_swap,split.apply_symm_apply,split.apply_symm_apply,
        twist_pure_eigen d' _ hd'p,tensorComm_pure]
      refine congrArg (fun z => TensorHilbert.pure z d') ?_
      have hs : (parity Em^q.fermions) w=v' := by
        rw [hw,hv',← mul_apply_eq_comp,← pow_add,
          show q.fermions+(p.fermions+q.fermions)=p.fermions+2*q.fermions by omega,pow_add,
          pow_mul,pow_two (parity Em),parity_square,one_pow,mul_one]
      exact hs
    refine split.injective ?_
    rw [split.apply_symm_apply,split_secondQuantizationEquiv,h₁,tensorCongr_pure,h₂]
    change TensorHilbert.pure (secondQuantization LinearIsometry.id u) _=_
    rw [secondQuantization_id]
  have hZ : (parity G^p.fermions) (blockIsometry ec be (TensorHilbert.pure v d))=
      blockIsometry ec be (TensorHilbert.pure v' d') := parity_pow_blockIsometry ec be _ v d
  have h₃ : split.symm (TensorHilbert.pure u
        (blockIsometry ec be (TensorHilbert.pure v' d')))=
      translation (WithLp.toLp 2 ((0 : N),be)) (secondQuantizationEquiv
        (sumEquiv (LinearIsometryEquiv.refl ℝ N) ec)
        (split.symm (TensorHilbert.pure u (split.symm (TensorHilbert.pure v' d'))))) := by
    rw [split_translation_right,split.apply_symm_apply,tensorCongr_pure]
    rfl
  change translation bQ (secondQuantizationEquiv σQ.symm (split.symm (twist N G
    (TensorHilbert.pure u (blockIsometry ec be (TensorHilbert.pure v d))))))=_
  rw [twist_pure_eigen u _ hup,hZ,h₃,secondQuantizationEquiv_translation,hR,
    ← split_coordinates ρ ec σP σQ hL,hX]
  change translationIsometry bQ (translationIsometry _ _)=translation bP _
  rw [translationIsometry_comp,hb]
  rfl

theorem middle_symm_pure (W : Fock M ≃ₗᵢ[ℂ] TensorFock N En) (u : Fock N) (v : Fock Em)
    (d : Fock En) :
    (middleIsometry W).symm (TensorHilbert.pure u (TensorHilbert.pure v d))=
      TensorHilbert.pure (W.symm (TensorHilbert.pure u d)) v := by
  rw [← middleIsometry_pure W,LinearIsometryEquiv.symm_apply_apply]

theorem threefold_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L R : TensorCompletion (Fock N) (TensorFock Em En) →L[ℂ] V)
    (key : ∀ (p : Mode N) (q : Mode En) (v : Fock Em),
      L (TensorHilbert.pure (vector p) (TensorHilbert.pure v (vector q)))=
        R (TensorHilbert.pure (vector p) (TensorHilbert.pure v (vector q)))) : L=R := by
  refine ext_pure fun u t => ?_
  have hu (v : Fock Em) (d : Fock En) :
      L (TensorHilbert.pure u (TensorHilbert.pure v d))=
        R (TensorHilbert.pure u (TensorHilbert.pure v d)) := by
    have hd (p : Mode N) : L (TensorHilbert.pure (vector p) (TensorHilbert.pure v d))=
        R (TensorHilbert.pure (vector p) (TensorHilbert.pure v d)) := by
      have h : (L.comp (Schrodinger.pureRight (vector p))).comp (Schrodinger.pureRight v)=
          (R.comp (Schrodinger.pureRight (vector p))).comp (Schrodinger.pureRight v) :=
        linearMap_ext fun q => key p q v
      exact DFunLike.congr_fun h d
    have h : L.comp (Schrodinger.pureLeft (TensorHilbert.pure v d))=
        R.comp (Schrodinger.pureLeft (TensorHilbert.pure v d)) := linearMap_ext fun p => hd p
    exact DFunLike.congr_fun h u
  have h : L.comp (Schrodinger.pureRight u)=R.comp (Schrodinger.pureRight u) := ext_pure fun v d => hu v d
  exact DFunLike.congr_fun h t

theorem stageIsometry_middle (ρ : WithLp 2 (N × En) ≃ₗᵢ[ℝ] M)
    (ec : WithLp 2 (Em × En) ≃ₗᵢ[ℝ] G) (σP : H ≃ₗᵢ[ℝ] WithLp 2 (M × Em))
    (σQ : H ≃ₗᵢ[ℝ] WithLp 2 (N × G)) (bP bQ : H) (be : G)
    (hb : σQ.symm (WithLp.toLp 2 ((0 : N),be))+bQ=bP)
    (hL : ∀ (u : N) (v : Em) (d : En), σQ.symm (WithLp.toLp 2 (u,ec (WithLp.toLp 2 (v,d))))=
      σP.symm (WithLp.toLp 2 (ρ (WithLp.toLp 2 (u,d)),v)))
    (z : TensorCompletion (Fock N) (TensorFock Em En)) :
    stageIsometry σQ bQ (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N))
        (blockIsometry ec be) z)=
      stageIsometry σP bP ((middleIsometry (complementIsometry ρ)).symm z) := by
  have h := threefold_ext (N:=N) (Em:=Em) (En:=En)
    ((stageIsometry σQ bQ).toLinearIsometry.toContinuousLinearMap.comp
      (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N))
        (blockIsometry ec be)).toLinearIsometry.toContinuousLinearMap)
    ((stageIsometry σP bP).toLinearIsometry.toContinuousLinearMap.comp
      (middleIsometry (complementIsometry ρ)).symm.toLinearIsometry.toContinuousLinearMap)
    (fun p q v => by
      rw [comp_apply,comp_apply]
      simp only [LinearIsometry.coe_toContinuousLinearMap,LinearIsometryEquiv.coe_toLinearIsometry]
      rw [middle_symm_pure,tensorCongr_pure,LinearIsometryEquiv.coe_refl,id_eq]
      exact stageIsometry_block ρ ec σP σQ bP bQ be hb hL p q v)
  exact DFunLike.congr_fun h z

end Geometry

end Bost.Amenable.HigsonKasparov
