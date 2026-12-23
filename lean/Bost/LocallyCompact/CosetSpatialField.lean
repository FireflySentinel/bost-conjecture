module

public import Bost.An.Conn.Differential
public import Bost.LocallyCompact.CosetConnection
public import Bost.LocallyCompact.CosetCentre

@[expose] public section

noncomputable section
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X Lab : Type*} [Group G] [MulAction G X] [MulAction G Lab]

structure CosetSpatialField (G X Lab : Type*) [Group G] [MulAction G X] [MulAction G Lab] where
  field : (X →₀ ℝ) → Lab → ℝ
  equivariant : ∀ (g : G) P j, field (P.mapDomain (g • ·)) (g • j) = field P j
  finite : ∀ S : Finset X, ∃ T : Finset Lab, ∀ P : X →₀ ℝ, P.support ⊆ S → ∀ j, j ∉ T → field P j = 0
  smooth : ∀ j, Sm (fun P => field P j)
  nonneg : ∀ P, IsProb P → ∀ j, 0 ≤ field P j

theorem isProb_mapDomain {Y : Type*} (f : X → Y) {P : X →₀ ℝ} (hP : IsProb P) :
    IsProb (P.mapDomain f) := by
  classical
  refine ⟨?_, ?_⟩
  · intro y
    unfold Finsupp.mapDomain
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact hP.1 x
    · exact le_rfl
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hP.2

private theorem emb_reconstruct {S : Finset X} {P : X →₀ ℝ} (hP : P.support ⊆ S) :
    emb S (fun x => P x) = P := by
  classical
  rw [emb, Finset.sum_coe_sort (f := fun x => Finsupp.single x (P x)),
    ← Finset.sum_subset hP (fun x _ hx => by
    rw [Finsupp.notMem_support_iff.mp hx,Finsupp.single_zero])]
  exact P.sum_single

theorem sm_mapDomain {Y : Type*} (f : X → Y) {F : (Y →₀ ℝ) → ℝ} (hF : Sm F) :
    Sm (fun P : X →₀ ℝ => F (P.mapDomain f)) := by
  classical
  intro S
  let T := S.image f
  let read : (S → ℝ) → T → ℝ := fun x z => ∑ h : S, Finsupp.single (f h.1) (x h) z.1
  have hread : ContDiff ℝ ∞ read := by
    refine contDiff_pi.mpr fun z => ContDiff.sum fun h _ => ?_
    simp only [Finsupp.single_apply]
    split_ifs
    · exact contDiff_apply (𝕜 := ℝ) (n := ∞) (fun _ : S => ℝ) h
    · exact contDiff_const
  have he (x : S → ℝ) : (emb S x).mapDomain f = emb T (read x) := by
    have heval : read x = fun z => ((emb S x).mapDomain f) z.1 := by
      ext z
      simp [read,emb,Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_single,Finsupp.finsetSum_apply]
    have hx : (emb S x).support ⊆ S := by
      intro i hi
      by_contra hn
      apply (Finsupp.mem_support_iff.mp hi)
      rw [emb,Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero (fun j _ => Finsupp.single_eq_of_ne (fun h => hn (h.symm ▸ j.property)))
    rw [heval,emb_reconstruct (Finsupp.mapDomain_support.trans (Finset.image_subset_image hx))]
  change ContDiff ℝ ∞ fun x : S → ℝ => F ((emb S x).mapDomain f)
  simp_rw [he]
  exact (hF T).comp hread

namespace CosetSpatialField

def pullback (F : CosetSpatialField G X Lab) (o : X) : SmoothField G where
  Lab := Lab
  act := inferInstance
  Y P j := F.field (P.mapDomain (· • o)) j
  equivar g P j := by
    change F.field (((P.mapDomain (g*·)).mapDomain (· • o))) (g • j) = _
    rw [← F.equivariant g (P.mapDomain (· • o)) j]
    simp only [← Finsupp.mapDomain_comp,Function.comp_def,mul_smul]
  finite_supp S := by
    classical
    obtain ⟨T,hT⟩ := F.finite (S.image (· • o))
    exact ⟨T, fun P hP j hj => hT _ (Finsupp.mapDomain_support.trans (Finset.image_subset_image hP)) j hj⟩
  smooth S j := sm_mapDomain (· • o) (F.smooth j) S
  nonneg P hP j := F.nonneg _ (isProb_mapDomain (· • o) hP) j

end CosetSpatialField

theorem mapDomain_jmp {Y : Type*} (f : X → Y) (b : ℤ → X) (i : ℤ) :
    (jmp b i).mapDomain f = jmp (f ∘ b) i := by
  change (Finsupp.single (b i) (1:ℝ) - Finsupp.single (b (i+1)) 1).mapDomain f = _
  simpa only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,jmp,jump,Function.comp_apply] using
    (Finsupp.lmapDomain ℝ ℝ f).map_sub (Finsupp.single (b i) 1) (Finsupp.single (b (i+1)) 1)

theorem mapDomain_avg {Y : Type*} (f : X → Y) {b : ℤ → X} (hb : Tame b)
    (E : ℝ → ℝ) (v : ℤ → ℝ) (u : ℝ) :
    (avg E v b u).mapDomain f = avg E v (f ∘ b) u := by
  obtain ⟨i₀,n,hi⟩ := hb.exists_range
  have hTempered : Tame (f ∘ b) := FiniteJumps.comp (show FiniteJumps b from hb) f
  have hfirst (i : ℤ) (hi' : (f ∘ b) i ≠ (f ∘ b) (i+1)) : i₀ ≤ i :=
    (hi i (fun h => hi' (congrArg f h))).1
  let L := Finsupp.lmapDomain ℝ ℝ f
  change L (avg E v b u) = _
  simp only [avg, map_sub, bL_spec hb (fun i hii => (hi i hii).1), bL_spec hTempered hfirst]
  rw [map_jsum hb]
  simp only [L,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,mapDomain_jmp,Function.comp_apply]

theorem CosetSpatialField.pullback_dY (F : CosetSpatialField G X Lab) (o : X)
    {b : ℤ → G} (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) (u : ℝ) (j : Lab) :
    dY (F.pullback o) E v b i u j =
      deriv E (u-v i) * Dd (jmp (fun k => b k • o) i) (fun P => F.field P j)
        (avg E v (fun k => b k • o) u) := by
  change deriv E (u-v i) * deriv (fun t : ℝ =>
    F.field ((avg E v b u + t • jmp b i).mapDomain (· • o)) j) 0 = _
  unfold Dd
  simp only [Finsupp.mapDomain_add,Finsupp.mapDomain_smul,
    mapDomain_avg (· • o) hb, mapDomain_jmp, Function.comp_def]

section Terminal

variable [PseudoMetricSpace X] [IsIsometricSMul G X]

def CosetSpatialField.terminalField {r : ℝ} (hr : 0 < r)
    (hfinite : ∀ x : X, (Metric.ball x (2*r)).Finite) : CosetSpatialField G X X where
  field := centreSelect r
  equivariant := centreSelect_smul r
  finite S := by
    classical
    let B := fun x : X => (hfinite x).toFinset
    refine ⟨S.biUnion B,fun P hP y hy => ?_⟩
    apply centreSelect_zero
    have hzero : centreScore r P y = 0 := by
      unfold centreScore Finsupp.sum
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxy : 2*r ≤ dist x y := le_of_not_gt fun h => hy (Finset.mem_biUnion.mpr
        ⟨x,hP hx,by simpa [B,Metric.mem_ball,dist_comm] using h⟩)
      change P x * centreWindow r x y = 0
      rw [centreWindow_zero hr hxy,mul_zero]
    rw [hzero]
    norm_num
  smooth y S := centreSelect_smooth hr S y hfinite
  nonneg P _ := centreSelect_nonneg r P

end Terminal

end Bost.LocallyCompact
