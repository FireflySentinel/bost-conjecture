module

public import Bost.Amenable.ProperCutoff
public import Bost.Amenable.ProperSliceCentralAction
public import Bost.Amenable.ProperSliceLocalNorm
public import Mathlib.Analysis.CStarAlgebra.lpSpace

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty ENNReal

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "X" => P.space

abbrev pointIdeal (x : X) := P.sliceIdeal ({x} : Set X)

abbrev pointFiber (x : X) := (P.pointIdeal x).Fiber

abbrev pointQuot (x : X) := (P.pointIdeal x).fiberHom

abbrev FiberProduct := lp P.pointFiber ∞

def fiberProductHom : A →⋆ₙₐ[ℂ] P.FiberProduct where
  toFun a := ⟨fun x => P.pointQuot x a, memℓp_infty ⟨‖a‖, by
    rintro _ ⟨x,rfl⟩
    exact (P.pointIdeal x).fiberHom_norm_le a⟩⟩
  map_zero' := lp.ext (funext fun x => map_zero (P.pointQuot x))
  map_add' a b := lp.ext (funext fun x => map_add (P.pointQuot x) a b)
  map_mul' a b := lp.ext (funext fun x => map_mul (P.pointQuot x) a b)
  map_smul' c a := lp.ext (funext fun x => map_smul (P.pointQuot x) c a)
  map_star' a := lp.ext (funext fun x => map_star (P.pointQuot x) a)

theorem fiberProductHom_apply (a : A) (x : X) :
    P.fiberProductHom a x = P.pointQuot x a := rfl

theorem pointQuot_ext {a b : A} (h : ∀ x, P.pointQuot x a = P.pointQuot x b) : a = b := by
  apply sub_eq_zero.mp
  apply P.localSmallAt_zero
  intro x
  have he : P.pointQuot x (a-b) = 0 := by rw [map_sub,h,sub_self]
  have hc := ((P.pointIdeal x).fiberHom_eq_zero (a-b)).mp he
  exact P.sliceClosure_localSmallAt {x} (mem_singleton x)
    ((P.sliceIdeal_mem {x} _).mp hc)

theorem pointQuot_eq_action {a b : A} (g : G) (x : X)
    (h : P.pointQuot (g⁻¹ • x) a = P.pointQuot (g⁻¹ • x) b) :
    P.pointQuot x (P.obj.alg.action g a)=P.pointQuot x (P.obj.alg.action g b) := by
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub]
  apply P.sliceFiber_action_kernel {g⁻¹ • x} {x} g
  · intro y hy
    exact mem_singleton_iff.mpr (congrArg (fun z => g⁻¹ • z) (mem_singleton_iff.mp hy))
  · rw [map_sub,h,sub_self]

theorem fiberProductHom_injective : Function.Injective P.fiberProductHom :=
  fun _ _ h => P.pointQuot_ext (fun x => congrArg (fun z : P.FiberProduct => z x) h)

theorem fiberProductHom_isometry : Isometry P.fiberProductHom :=
  NonUnitalStarAlgHom.isometry _ P.fiberProductHom_injective

theorem fiberProductHom_closedRange : IsClosed (range P.fiberProductHom) :=
  P.fiberProductHom_isometry.isClosedEmbedding.isClosed_range

theorem norm_le_of_pointQuot_norm_le (a : A) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖P.pointQuot x a‖ ≤ C) : ‖a‖ ≤ C := by
  rw [← P.fiberProductHom_isometry.norm_map_of_map_zero (map_zero _) a]
  exact lp.norm_le_of_forall_le hC h

theorem pointQuot_continuous (x : X) : Continuous (P.pointQuot x) :=
  ((P.pointQuot x : A →ₗ[ℂ] P.pointFiber x).mkContinuous 1 (fun a =>
    ((P.pointIdeal x).fiberHom_norm_le a).trans_eq (one_mul _).symm)).continuous

theorem pointQuot_center_one (x : X) (f : C₀(X,ℂ)) (hf : f x = 1) (a : A) :
    P.pointQuot x (P.centerHom f*a) = P.pointQuot x a := by
  have h : IsClosed {a : A | P.pointQuot x (P.centerHom f*a) = P.pointQuot x a} :=
    isClosed_eq ((P.pointQuot_continuous x).comp (continuous_const.mul continuous_id))
      (P.pointQuot_continuous x)
  apply closure_minimal (s := {a : A | ∃ g b, P.centerHom g*b=a})
    (t := {a : A | P.pointQuot x (P.centerHom f*a) = P.pointQuot x a}) ?_ h (P.nondegenerate a)
  rintro _ ⟨g,b,rfl⟩
  change P.pointQuot x (P.centerHom f * (P.centerHom g*b)) =
    P.pointQuot x (P.centerHom g*b)
  have hz := P.sliceIdeal_center_zero ({x} : Set X) (f*g-g)
    (fun y hy => by
      have hy' : y=x := mem_singleton_iff.mp hy
      subst y
      change f x * g x - g x = 0
      rw [hf,one_mul,sub_self])
  change P.pointQuot x (P.centerHom (f*g-g))=0 at hz
  rw [map_sub,map_sub,sub_eq_zero] at hz
  rw [← mul_assoc,← map_mul P.centerHom,map_mul (P.pointQuot x),hz,map_mul (P.pointQuot x)]

theorem pointQuot_center_mul (x : X) (f : C₀(X,ℂ)) (a : A) :
    P.pointQuot x (P.centerHom f*a) = f x • P.pointQuot x a := by
  obtain ⟨h,hx,_,_,_⟩ := P.cutoff (⊤ : SubMulAction G X) (isCompact_singleton (x:=x))
    isOpen_univ (fun _ _ => trivial)
  have hh : h x = 1 := hx x (mem_singleton x)
  have hz := P.sliceIdeal_center_zero ({x} : Set X) (f - f x • h)
    (fun y hy => by
      have hy' : y = x := mem_singleton_iff.mp hy
      subst y
      change f x - f x * h x = 0
      rw [hh,mul_one,sub_self])
  change P.pointQuot x (P.centerHom (f-f x • h))=0 at hz
  rw [map_sub,map_smul,map_sub,map_smul,sub_eq_zero] at hz
  rw [map_mul,hz,smul_mul_assoc,← map_mul,P.pointQuot_center_one x h hh]

theorem pointQuot_superlevel_closed (a : A) (ε : ℝ) :
    IsClosed {x | ε ≤ ‖P.pointQuot x a‖} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx' : ‖P.pointQuot x a‖ < ε := lt_of_not_ge hx
  let δ := (ε-‖P.pointQuot x a‖)/3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨b,hb,hbn⟩ := (P.pointIdeal x).fiberHom_norm_lt_rep (P.pointQuot x a) hδ
  have hz : P.pointQuot x (a-b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hb.symm
  have hs := ((P.pointIdeal x).fiberHom_eq_zero (a-b)).mp hz
  have hlocal := P.sliceClosure_localSmallAt {x} (mem_singleton x) ((P.sliceIdeal_mem {x} _).mp hs)
  obtain ⟨O,hO,hxO,ho⟩ := hlocal δ hδ
  filter_upwards [hO.mem_nhds hxO] with y hy
  obtain ⟨f,hfy,hfc,hfs,hf⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x:=y)) hO (singleton_subset_iff.mpr hy)
  let k : C₀(X,ℂ) := compactRealC0 f hfc
  have hk : ∀ z ∉ O, k z = 0 := fun z hz => by
    change (f z : ℂ)=0
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hfs hm)),Complex.ofReal_zero]
  have hk1 : k y=1 := by
    change (f y:ℂ)=1
    rw [show f y = (1 : ℝ) from hfy (mem_singleton y),Complex.ofReal_one]
  have hkn : ‖k‖≤1 := compactRealC0_norm_le_one f hfc hf
  have hbound := ho k hk hkn
  rw [show P.centerUnit k * ((a-b : A) : Unitization ℂ A) =
    ((P.centerHom k*(a-b) : A) : Unitization ℂ A) by rw [centerUnit,Unitization.inr_mul],
    Unitization.norm_inr] at hbound
  have hdiff : ‖P.pointQuot y (a-b)‖≤δ := by
    rw [← P.pointQuot_center_one y k hk1 (a-b)]
    exact ((P.pointIdeal y).fiberHom_norm_le _).trans hbound
  have hby := (P.pointIdeal y).fiberHom_norm_le b
  have ha := norm_add_le (P.pointQuot y (a-b)) (P.pointQuot y b)
  rw [← map_add,sub_add_cancel] at ha
  change ¬ ε ≤ ‖P.pointQuot y a‖
  dsimp only [δ] at hbn hdiff
  linarith only [ha,hdiff,hby,hbn,hx']

theorem pointQuot_superlevel_compact (a : A) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x | ε ≤ ‖P.pointQuot x a‖} := by
  obtain ⟨b,hb,hba⟩ := Metric.mem_closure_iff.mp (P.nondegenerate a) (ε/2) (half_pos hε)
  obtain ⟨f,c,rfl⟩ := hb
  let K := {x : X | ε/(2*(‖c‖+1)) ≤ ‖f x‖}
  refine (isCompact_c0_superlevel f (by positivity : 0 < ε/(2*(‖c‖+1)))).of_isClosed_subset
    (P.pointQuot_superlevel_closed a ε) ?_
  intro x hx
  change ε ≤ ‖P.pointQuot x a‖ at hx
  by_contra hn
  have hf : ‖f x‖ < ε/(2*(‖c‖+1)) := lt_of_not_ge hn
  have hdiff := (P.pointIdeal x).fiberHom_norm_le (a-P.centerHom f*c)
  have hb := (P.pointIdeal x).fiberHom_norm_le c
  have hs := norm_add_le (P.pointQuot x (a-P.centerHom f*c)) (P.pointQuot x (P.centerHom f*c))
  rw [← map_add,sub_add_cancel,P.pointQuot_center_mul,norm_smul] at hs
  rw [dist_eq_norm] at hba
  have hmul : ‖f x‖*‖P.pointQuot x c‖ < ε/2 := by
    calc
      _ ≤ ‖f x‖*‖c‖ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ ‖f x‖*(‖c‖+1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < ε/2 := by
        apply (lt_div_iff₀ (by positivity : 0 < ‖c‖+1)).mp
        rw [div_div]
        exact hf
  linarith only [hx,hdiff,hs,hba,hmul]

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
