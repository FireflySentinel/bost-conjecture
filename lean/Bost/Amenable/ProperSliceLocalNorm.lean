module

public import Bost.Amenable.ProperSliceLocalSmall
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

section Order

variable {D : Type*} [CStarAlgebra D] [Nontrivial D] [PartialOrder D] [StarOrderedRing D]

omit [Nontrivial D] in
private theorem central_mul_mono (e : D) (he : 0 ≤ e) (hc : ∀ x, Commute e x) {a b : D}
    (hab : a≤b) : e*a≤e*b := by
  apply sub_nonneg.mp
  rw [← mul_sub]
  exact (hc (b-a)).mul_nonneg he (sub_nonneg.mpr hab)

omit [Nontrivial D] in
private theorem central_localized_quadratic (e c a : D) (he : 0≤e) (hce : ∀ x, Commute e x)
    (hc : IsSelfAdjoint c) (hcc : ∀ x, Commute c x) (hec : e*c=e)
    (ε : ℝ) (hn : ‖c*a‖≤ε) :
    e*(star a*a) ≤ e*algebraMap ℝ D (ε^2) := by
  have hn' : ‖star (c*a)*(c*a)‖≤ε^2 := by
    rw [CStarRing.norm_star_mul_self,pow_two]
    exact mul_self_le_mul_self (norm_nonneg _) hn
  have hq := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg ε) (star_mul_self_nonneg (c*a))).mp hn'
  have hh := central_mul_mono e he hce hq
  have hh' : e*(star (c*a)*(c*a))=e*(star a*a) := by
    rw [star_mul,hc.star_eq,← (hcc (star a)).eq]
    calc
      _ = e*(c*((star a*c)*a)) := by noncomm_ring
      _ = e*(c*((c*star a)*a)) := by rw [← (hcc (star a)).eq]
      _ = _ := by simp only [← mul_assoc,hec]
  rwa [hh'] at hh

private theorem central_partition_norm (d a : D) (hd : 0≤d) (hdc : ∀ x, Commute d x) (hdn : ‖d‖≤1)
    (ε : ℝ) (hε : 0≤ε) (h : d*(star a*a) ≤ d*algebraMap ℝ D (ε^2)) : ‖d*a‖≤ε := by
  have h' := central_mul_mono d hd hdc h
  have he : star (d*a)*(d*a)=d*(d*(star a*a)) := by
    rw [star_mul,hd.isSelfAdjoint.star_eq,← (hdc (star a)).eq]
    calc
      _ = d*((star a*d)*a) := by noncomm_ring
      _ = _ := by rw [← (hdc (star a)).eq]; noncomm_ring
  rw [← he] at h'
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg h' (star_mul_self_nonneg (d*a))
  have hr : ‖algebraMap ℝ D (ε^2)‖=ε^2 := by
    rw [Algebra.algebraMap_eq_smul_one,norm_smul,norm_one,mul_one,Real.norm_of_nonneg (sq_nonneg ε)]
  have hn' : ‖star (d*a)*(d*a)‖≤ε^2 := hn.trans ((norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right hdn (norm_nonneg _)).trans (by
      rw [one_mul]
      exact (norm_mul_le _ _).trans (by rw [hr]; exact mul_le_of_le_one_left (sq_nonneg ε) hdn))))
  rw [CStarRing.norm_star_mul_self,← pow_two] at hn'
  exact (sq_le_sq₀ (norm_nonneg _) hε).mp hn'

end Order

section CompactScalar

variable {X : Type*} [TopologicalSpace X]

def compactRealC0 (f : C(X,ℝ)) (hfc : HasCompactSupport f) : C₀(X,ℂ) where
  toFun x := (f x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp f.continuous
  zero_at_infty' := (hfc.mono fun x hx hz => hx (by rw [hz,Complex.ofReal_zero])).is_zero_at_infty

theorem compactRealC0_norm_le_one (f : C(X,ℝ)) (hfc : HasCompactSupport f) (h : ∀ x, f x∈Icc 0 1) :
    ‖compactRealC0 f hfc‖≤1 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
  intro x
  change ‖(f x:ℂ)‖≤1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h x).1]
  exact (h x).2

end CompactScalar

namespace ProperSupportedObject

universe u v
variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
local notation "A" => P.obj.alg.carrier
local notation "U" => Unitization ℂ A
local notation "X" => P.space

local instance sliceLocalNormOrder : PartialOrder U := CStarAlgebra.spectralOrder _
local instance sliceLocalNormStarOrder : StarOrderedRing U := CStarAlgebra.spectralOrderedRing _

theorem centerUnit_real_nonneg (f : C(X,ℝ)) (hfc : HasCompactSupport f) (hf : ∀ x, 0≤f x) :
    0≤P.centerUnit (compactRealC0 f hfc) := by
  let s : C(X,ℝ) := ⟨fun x => Real.sqrt (f x), Real.continuous_sqrt.comp f.continuous⟩
  have hs : HasCompactSupport s := hfc.mono fun x hx hz => hx (by change Real.sqrt (f x)=0; rw [hz,Real.sqrt_zero])
  let q := compactRealC0 s hs
  have he : star q*q=compactRealC0 f hfc := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change star ((Real.sqrt (f x) : ℝ):ℂ) * ((Real.sqrt (f x):ℝ):ℂ) = (f x:ℂ)
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (hf x)]
  rw [← he,P.centerUnit_mul,P.centerUnit_star]
  exact star_mul_self_nonneg _

private theorem centerUnit_sum {I : Type*} (s : Finset I) (f : I → C₀(X,ℂ)) :
    P.centerUnit (∑ i ∈ s,f i) = ∑ i ∈ s,P.centerUnit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [centerUnit]
  | @insert i s hi ih => rw [Finset.sum_insert hi,P.centerUnit_add,ih,Finset.sum_insert hi]

theorem localSmallAt_compact_mul_zero (a : U) (ha : ∀ x : X, P.LocalSmallAt a x)
    (f : C₀(X,ℂ)) (hfc : HasCompactSupport f) : P.centerUnit f*a=0 := by
  classical
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/(‖f‖+1)
  have hε : 0<ε := div_pos hδ (by positivity)
  choose O hO hxO hsmall using fun x : X => ha x ε hε
  have hcov : tsupport f ⊆ ⋃ x, O x := fun x _ => mem_iUnion.mpr ⟨x,hxO x⟩
  obtain ⟨t,ht⟩ := hfc.isCompact.elim_finite_subcover O hO hcov
  let I := ↥t
  have ht' : tsupport f ⊆ ⋃ i : I, O i.1 := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨ρ,hρ,hρc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hfc.isCompact
    (fun i : I => O i.1) (fun i => hO i.1) (locallyFinite_of_finite _) ht'
  let g : I → C₀(X,ℂ) := fun i => compactRealC0 (ρ i) (hρc i)
  let z : C₀(X,ℂ) := ∑ i,g i
  let d : U := P.centerUnit z
  have hsum (x : X) : ∑ i : I, ρ i x ≤ 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one x
  have hsum' (x : X) (hx : x∈tsupport f) : ∑ i : I, ρ i x=1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
  have hz (x : X) : z x=((∑ i : I,ρ i x : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    change (∑ i : I,g i) x = ∑ i : I,(ρ i x:ℂ)
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty,ZeroAtInftyContinuousMap.zero_apply]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,ZeroAtInftyContinuousMap.add_apply,ih]
      rfl
  have hdn : ‖d‖≤1 := by
    apply (P.centerUnit_norm_le z).trans
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro x
    change ‖z x‖≤1
    rw [hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ => ρ.nonneg i x)]
    exact hsum x
  have hdEq : d=∑ i : I,P.centerUnit (g i) := P.centerUnit_sum _ _
  have hd : 0≤d := by
    rw [hdEq]
    exact Finset.sum_nonneg fun i _ => P.centerUnit_real_nonneg (ρ i) (hρc i) (ρ.nonneg i)
  have hloc (i : I) : P.centerUnit (g i)*(star a*a) ≤ P.centerUnit (g i)*algebraMap ℝ U (ε^2) := by
    obtain ⟨θ,hθ1,hθ0,hθc,hθI⟩ := exists_continuous_one_zero_of_isCompact (hρc i).isCompact
      (hO i.1).isClosed_compl (disjoint_compl_right_iff_subset.mpr (hρ i))
    let k := compactRealC0 θ hθc
    have hk : ∀ y ∉ O i.1, k y=0 := fun y hy => by change (θ y:ℂ)=0; rw [show θ y=0 from hθ0 hy,Complex.ofReal_zero]
    have hkn := compactRealC0_norm_le_one θ hθc hθI
    have hka := hsmall i.1 k hk hkn
    have hek : g i*k=g i := by
      apply ZeroAtInftyContinuousMap.ext
      intro y
      change (ρ i y:ℂ)*(θ y:ℂ)=(ρ i y:ℂ)
      by_cases hy : y∈tsupport (ρ i)
      · rw [show θ y=1 from hθ1 hy,Complex.ofReal_one,mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,zero_mul]
    have hec : P.centerUnit (g i)*P.centerUnit k=P.centerUnit (g i) := by rw [← P.centerUnit_mul,hek]
    exact central_localized_quadratic (P.centerUnit (g i)) (P.centerUnit k) a
      (P.centerUnit_real_nonneg (ρ i) (hρc i) (ρ.nonneg i)) (P.centerUnit_commute (g i))
      (P.centerUnit_real_nonneg θ hθc (fun y => (hθI y).1)).isSelfAdjoint (P.centerUnit_commute k) hec ε hka
  have horder : d*(star a*a) ≤ d*algebraMap ℝ U (ε^2) := by
    rw [hdEq,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hloc i
  have hda : ‖d*a‖≤ε := central_partition_norm d a hd (P.centerUnit_commute z) hdn ε hε.le horder
  have hef : f*z=f := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change f x*z x=f x
    by_cases hx : x∈tsupport f
    · rw [hz,hsum' x hx,Complex.ofReal_one,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have hed : P.centerUnit f*d=P.centerUnit f := by rw [← P.centerUnit_mul,hef]
  rw [zero_add]
  calc
    ‖P.centerUnit f*a‖ = ‖P.centerUnit f*(d*a)‖ := by rw [← mul_assoc,hed]
    _ ≤ ‖P.centerUnit f‖*‖d*a‖ := norm_mul_le _ _
    _ ≤ ‖f‖*ε := mul_le_mul (P.centerUnit_norm_le f) hda (norm_nonneg _) (norm_nonneg _)
    _ ≤ δ := by
      dsimp [ε]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith

theorem localSmallAt_zero (a : A) (ha : ∀ x : X, P.LocalSmallAt (a : U) x) : a=0 := by
  have h (f : C₀(X,ℂ)) : P.centerHom f*a=0 := by
    have hc : Continuous (P.centerHom : C₀(X,ℂ) → A) :=
      ((P.centerHom : C₀(X,ℂ) →ₗ[ℂ] A).mkContinuous 1
        (fun z => (NonUnitalStarAlgHom.norm_apply_le P.centerHom z).trans_eq (one_mul _).symm)).continuous
    have hj : IsClosed {f : C₀(X,ℂ) | P.centerHom f*a=0} :=
      isClosed_eq (hc.mul continuous_const) continuous_const
    apply closure_minimal (s := {f : C₀(X,ℂ) | HasCompactSupport f})
      (t := {f : C₀(X,ℂ) | P.centerHom f*a=0}) ?_ hj (dense_compactC0 f)
    intro z hz
    have he := P.localSmallAt_compact_mul_zero (a : U) ha z hz
    unfold centerUnit at he
    rw [← Unitization.inr_mul] at he
    exact congrArg (fun y => y.snd) he
  have hh (b : A) : b*a=0 := by
    have hc : IsClosed {b : A | b*a=0} := isClosed_eq (continuous_id.mul continuous_const) continuous_const
    apply closure_minimal (s := {b : A | ∃ f z, P.centerHom f*z=b}) (t := {b : A | b*a=0}) ?_ hc
      (P.nondegenerate b)
    intro b hb
    obtain ⟨f,z,rfl⟩ := hb
    change (P.centerHom f*z)*a=0
    rw [(P.central f z).eq,mul_assoc,h,mul_zero]
  exact star_mul_self_eq_zero.mp (hh (star a))

end ProperSupportedObject
end Bost.Amenable.HigsonKasparov
