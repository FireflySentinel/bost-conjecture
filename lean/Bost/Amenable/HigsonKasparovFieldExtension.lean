module

public import Bost.Amenable.HigsonKasparovContinuousField

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.ContinuousField

open Deformation (Time zeroFilter)

section ZeroAtInftyMap

variable {X K B : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra K] [NonUnitalCStarAlgebra B]
  (ι : K →⋆ₙₐ[ℂ] B) (hι : Isometry ι)

def c0Isometry : C₀(X,K) →⋆ₙₐ[ℂ] C₀(X,B) where
  toFun z := ⟨⟨fun x => ι (z x),hι.continuous.comp z.continuous⟩,by
    have h := hι.continuous.tendsto 0
    rw [map_zero] at h
    exact h.comp (zero_at_infty z)⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero ι
  map_add' z w := ZeroAtInftyContinuousMap.ext fun x => map_add ι (z x) (w x)
  map_mul' z w := ZeroAtInftyContinuousMap.ext fun x => map_mul ι (z x) (w x)
  map_smul' c z := ZeroAtInftyContinuousMap.ext fun x => map_smul ι c (z x)
  map_star' z := ZeroAtInftyContinuousMap.ext fun x => map_star ι (z x)

theorem c0Isometry_apply (z : C₀(X,K)) (x : X) : c0Isometry ι hι z x=ι (z x) := rfl

theorem isometry_c0Isometry : Isometry (c0Isometry (X:=X) ι hι) := by
  have hn (a : K) : ‖ι a‖=‖a‖ := hι.norm_map_of_map_zero (map_zero ι) a
  refine AddMonoidHomClass.isometry_of_norm (c0Isometry ι hι) fun z => ?_
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
      (hn (z x)).trans_le (z.toBCF.norm_coe_le_norm x)
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
      (hn (z x)).symm.trans_le ((c0Isometry ι hι z).toBCF.norm_coe_le_norm x)

theorem mem_range_c0Isometry (z : C₀(X,B)) (hz : ∀ x,z x ∈ range ι) :
    z ∈ range (c0Isometry (X:=X) ι hι) := by
  choose w hw using hz
  have hc : Continuous w := hι.isEmbedding.continuous_iff.mpr (by
    rw [show ι ∘ w=z from funext hw]
    exact z.continuous)
  have h0 : Tendsto w (cocompact X) (𝓝 0) := by
    refine hι.isEmbedding.tendsto_nhds_iff.mpr ?_
    rw [map_zero,show ι ∘ w=z from funext hw]
    exact zero_at_infty z
  exact ⟨⟨⟨w,hc⟩,h0⟩,ZeroAtInftyContinuousMap.ext hw⟩

end ZeroAtInftyMap

section Restriction

variable {A F K B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra F]
  [NonUnitalCStarAlgebra K] [NonUnitalCStarAlgebra B] (ι : K →⋆ₙₐ[ℂ] B) (hι : Isometry ι)
  (σ : F →⋆ₙₐ[ℂ] Sections A B) (hr : ∀ x t,(σ x).2 t ∈ range ι)

def restrictPath (x : F) : Time →ᵇ K :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => Classical.choose (hr x t))
    (hι.isEmbedding.continuous_iff.mpr (by
      rw [show (ι ∘ fun t => Classical.choose (hr x t))=(σ x).2 from
        funext fun t => Classical.choose_spec (hr x t)]
      exact (σ x).2.continuous))
    ‖(σ x).2‖ fun t => by
      rw [← hι.norm_map_of_map_zero (map_zero ι),Classical.choose_spec (hr x t)]
      exact (σ x).2.norm_coe_le_norm t

theorem map_restrictPath (x : F) (t : Time) : ι (restrictPath ι hι σ hr x t)=(σ x).2 t :=
  Classical.choose_spec (hr x t)

def restrictSections : F →⋆ₙₐ[ℂ] Sections A K where
  toFun x := ((σ x).1,restrictPath ι hι σ hr x)
  map_zero' := Prod.ext (by change (σ 0).1=0; rw [map_zero]; rfl)
    (BoundedContinuousFunction.ext fun t => hι.injective (by
      change ι (restrictPath ι hι σ hr 0 t)=ι 0
      rw [map_restrictPath,map_zero,map_zero]
      rfl))
  map_add' x y := Prod.ext (by change (σ (x+y)).1=(σ x).1+(σ y).1; rw [map_add]; rfl)
    (BoundedContinuousFunction.ext fun t => hι.injective (by
      change ι (restrictPath ι hι σ hr (x+y) t)=
        ι (restrictPath ι hι σ hr x t+restrictPath ι hι σ hr y t)
      rw [map_add ι,map_restrictPath,map_restrictPath,map_restrictPath,map_add]
      rfl))
  map_mul' x y := Prod.ext (by change (σ (x*y)).1=(σ x).1*(σ y).1; rw [map_mul]; rfl)
    (BoundedContinuousFunction.ext fun t => hι.injective (by
      change ι (restrictPath ι hι σ hr (x*y) t)=
        ι (restrictPath ι hι σ hr x t*restrictPath ι hι σ hr y t)
      rw [map_mul ι,map_restrictPath,map_restrictPath,map_restrictPath,map_mul]
      rfl))
  map_smul' c x := Prod.ext (by change (σ (c • x)).1=c • (σ x).1; rw [map_smul]; rfl)
    (BoundedContinuousFunction.ext fun t => hι.injective (by
      change ι (restrictPath ι hι σ hr (c • x) t)=ι (c • restrictPath ι hι σ hr x t)
      rw [map_smul ι,map_restrictPath,map_restrictPath,map_smul]
      rfl))
  map_star' x := Prod.ext (by change (σ (star x)).1=star (σ x).1; rw [map_star]; rfl)
    (BoundedContinuousFunction.ext fun t => hι.injective (by
      change ι (restrictPath ι hι σ hr (star x) t)=ι (star (restrictPath ι hι σ hr x t))
      rw [map_star ι,map_restrictPath,map_restrictPath,map_star]
      rfl))

theorem restrictSections_fst (x : F) : (restrictSections ι hι σ hr x).1=(σ x).1 := rfl

theorem map_restrictSections (x : F) (t : Time) : ι ((restrictSections ι hι σ hr x).2 t)=(σ x).2 t :=
  map_restrictPath ι hι σ hr x t

theorem isBasicFamily_restrictSections {I : Type*} [Preorder I] {E : I → Type*}
    [∀ i, NonUnitalCStarAlgebra (E i)] (τ : ∀ i,E i →⋆ₙₐ[ℂ] Sections A B)
    (hτ : IsBasicFamily τ) (hτr : ∀ i x t,(τ i x).2 t ∈ range ι) :
    IsBasicFamily fun i => restrictSections ι hι (τ i) (hτr i) where
  end_zero i x := hι.injective (by
    rw [map_restrictSections,hτ.end_zero,map_zero])
  norm_limit i x := by
    refine (hτ.norm_limit i x).congr fun t => ?_
    rw [← map_restrictSections ι hι (τ i) (hτr i) x t,hι.norm_map_of_map_zero (map_zero ι)]
  compatible i j hij x := by
    obtain ⟨y,h₁,h₂,h₃⟩ := hτ.compatible i j hij x
    have he (t : Time) : ι ((restrictSections ι hι (τ j) (hτr j) y-
        restrictSections ι hι (τ i) (hτr i) x).2 t)=(τ j y-τ i x).2 t := by
      change ι ((restrictSections ι hι (τ j) (hτr j) y).2 t-
        (restrictSections ι hι (τ i) (hτr i) x).2 t)=(τ j y).2 t-(τ i x).2 t
      rw [map_sub,map_restrictSections,map_restrictSections]
    refine ⟨y,h₁,?_,?_⟩
    · refine tendsto_zero_iff_norm_tendsto_zero.mpr
        ((tendsto_zero_iff_norm_tendsto_zero.mp h₂).congr fun t => ?_)
      rw [← he,hι.norm_map_of_map_zero (map_zero ι)]
    · exact hι.injective (by rw [he,h₃,map_zero])
  dense := hτ.dense

end Restriction

section Extension

variable {A C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
  {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {F : I → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)] (σ : ∀ i,F i →⋆ₙₐ[ℂ] Sections A C) (hσ : IsBasicFamily σ)

def suspensionInclusion : C₀(OpenTime,C) →⋆ₙₐ[ℂ] Field σ hσ where
  toFun f := ⟨((nullEquiv (A:=A) (C:=C)).symm f).val,
    nullSections_le_field σ hσ ((nullEquiv (A:=A) (C:=C)).symm f).property⟩
  map_zero' := Subtype.ext (by
    rw [map_zero]
    rfl)
  map_add' f g := Subtype.ext (by
    rw [map_add]
    rfl)
  map_mul' f g := Subtype.ext (by
    rw [map_mul]
    rfl)
  map_smul' c f := Subtype.ext (by
    rw [map_smul]
    rfl)
  map_star' f := Subtype.ext (by
    rw [map_star]
    rfl)

theorem suspensionInclusion_val (f : C₀(OpenTime,C)) :
    (suspensionInclusion σ hσ f).val=(0,openSection f) := rfl

theorem suspensionInclusion_injective : Function.Injective (suspensionInclusion σ hσ) := by
  intro f g h
  exact (nullEquiv (A:=A) (C:=C)).symm.injective
    (Subtype.ext (congrArg (fun z : Field σ hσ => z.val) h))

theorem evaluateZero_eq_zero_iff_mem_range (z : Field σ hσ) :
    evaluateZero σ hσ z=0 ↔ z ∈ range (suspensionInclusion σ hσ) := by
  refine (evaluateZero_eq_zero_iff σ hσ z).trans ⟨fun h => ?_,?_⟩
  · refine ⟨nullEquiv ⟨z.val,h⟩,Subtype.ext ?_⟩
    change ((nullEquiv (A:=A) (C:=C)).symm (nullEquiv ⟨z.val,h⟩)).val=z.val
    rw [StarAlgEquiv.symm_apply_apply]
  · rintro ⟨f,rfl⟩
    exact ((nullEquiv (A:=A) (C:=C)).symm f).property

variable {G : Type*} [Group G] (γ : Time → IsometricAction ℂ G C)
  (hγ : ∀ g (b : Time →ᵇ C),Continuous fun t => γ t g (b t))

def kernelMove (g : G) (f : C₀(OpenTime,C)) : C₀(OpenTime,C) :=
  ⟨⟨fun s => γ (openTime s) g (f s),by
    have h := (hγ g (openSection f)).comp continuous_openTime
    refine h.congr fun s => ?_
    change γ (openTime s) g (openValue f (openTime s))=γ (openTime s) g (f s)
    rw [openValue_open]⟩,by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty f)).congr fun s => ?_)
    exact ((γ (openTime s)).norm_toMonoidHom g _).symm⟩

def kernelAction : IsometricAction ℂ G C₀(OpenTime,C) where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := kernelMove γ hγ g
          invFun := kernelMove γ hγ g⁻¹
          left_inv := fun f => ZeroAtInftyContinuousMap.ext fun s => by
            change ((γ (openTime s)).toMonoidHom g⁻¹*(γ (openTime s)).toMonoidHom g) (f s)=f s
            rw [← map_mul,inv_mul_cancel,map_one]
            rfl
          right_inv := fun f => ZeroAtInftyContinuousMap.ext fun s => by
            change ((γ (openTime s)).toMonoidHom g*(γ (openTime s)).toMonoidHom g⁻¹) (f s)=f s
            rw [← map_mul,mul_inv_cancel,map_one]
            rfl
          map_add' := fun f f' => ZeroAtInftyContinuousMap.ext fun s =>
            map_add (γ (openTime s) g) (f s) (f' s)
          map_mul' := fun f f' => ZeroAtInftyContinuousMap.ext fun s =>
            map_mul (γ (openTime s) g) (f s) (f' s) }
      map_one' := RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun s => by
        change (γ (openTime s)).toMonoidHom 1 (f s)=f s
        rw [map_one]
        rfl
      map_mul' := fun g h => RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun s => by
        change (γ (openTime s)).toMonoidHom (g*h) (f s)=γ (openTime s) g (γ (openTime s) h (f s))
        rw [map_mul]
        rfl }
  norm_toMonoidHom g f := by
    change ‖kernelMove γ hγ g f‖=‖f‖
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply le_antisymm
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun s =>
        ((γ (openTime s)).norm_toMonoidHom g _).trans_le (f.toBCF.norm_coe_le_norm s)
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun s =>
        ((γ (openTime s)).norm_toMonoidHom g _).symm.trans_le
          ((kernelMove γ hγ g f).toBCF.norm_coe_le_norm s)
  smul_toMonoidHom g c f := ZeroAtInftyContinuousMap.ext fun s =>
    (γ (openTime s)).smul_toMonoidHom g c (f s)

theorem kernelAction_apply (g : G) (f : C₀(OpenTime,C)) (s : OpenTime) :
    kernelAction γ hγ g f s=γ (openTime s) g (f s) := rfl

variable (α : IsometricAction ℂ G A)
  (equivariant : ∀ g i x,∃ j y,sectionsAction α γ hγ g (σ i x)-σ j y ∈ nullSections A C)

theorem suspensionInclusion_equivariant (g : G) (f : C₀(OpenTime,C)) :
    fieldAction σ hσ α γ hγ equivariant g (suspensionInclusion σ hσ f)=
      suspensionInclusion σ hσ (kernelAction γ hγ g f) := by
  refine Subtype.ext (Prod.ext ?_ (BoundedContinuousFunction.ext fun t => ?_))
  · change α g 0=0
    rw [map_zero]
  · change γ t g (openValue f t)=openValue (kernelAction γ hγ g f) t
    unfold openValue
    split_ifs with h
    · rfl
    · rw [map_zero]

omit [IsDirectedOrder I] [Nonempty I] in
theorem exists_sectionsAction_basic (hσ : IsBasicFamily σ)
    (h : ∀ g i x,∃ j y,α g (σ i x).1=(σ j y).1 ∧
      Tendsto (fun t => ‖γ t g ((σ i x).2 t)-(σ j y).2 t‖) zeroFilter (𝓝 0))
    (g : G) (i : I) (x : F i) :
    ∃ j y,sectionsAction α γ hγ g (σ i x)-σ j y ∈ nullSections A C := by
  obtain ⟨j,y,h₁,h₂⟩ := h g i x
  refine ⟨j,y,?_,?_,?_⟩
  · change α g (σ i x).1-(σ j y).1=0
    rw [h₁,sub_self]
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr h₂
  · change γ endTime g ((σ i x).2 endTime)-(σ j y).2 endTime=0
    rw [hσ.end_zero,hσ.end_zero,map_zero,sub_zero]

end Extension

end Bost.Amenable.HigsonKasparov.ContinuousField
