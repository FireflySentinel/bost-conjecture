module

public import Bost.LocallyCompact.HaarCenteredWord
public import Bost.An.Ops.Slope

@[expose] public section

noncomputable section
open Function Filter Topology

namespace Bost.LocallyCompact.haarPathSpace

open Bost.An Bost.An.Ops Gr Kernel Node

variable {H M : Type} {A : Type*} [Group H] [MeasurableSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}
  {x : Node H} {S : Finset ℤ} {k : ℤ}

local notation "U" => haarPathSpace C μ g W
local notation "V" => relative C μ g W

def nodeField (x : Node H) (u : U) :=
  (rep u).atCut x.b x.tame x.l x.c

theorem nodeField_smooth (x : Node H) (u : U) : GCD 1 (nodeField x u) :=
  ((test u).firstSmooth _ _).pull _

theorem nodeDiff (hx : x.Tail) (u : U) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    nodeRead x (D u) I = cov (C.liftForm A x.b x.l) (nodeField x u) x.v I := by
  have he := (start_shift C x.tame x.l).form 0
  rw [hx.past,Reidx.shift_apply,zero_add] at he
  rw [nodeRead_eq _ _ hi,D_apply,nodeField,State.atCut,cov,cov,d_pull
    ((test u).firstSmooth _ _),Conn.liftForm,Conn.liftForm,← he,pull,pull,pull,
    ← push_mapHom,← map_mul,← map_add,push_shift_apply]
  rfl

private theorem nodeField_slide (h : x.Neighborhood S k) (u : U) (I : Finset ℤ) (t : ℝ) :
    nodeField x u (slide S x.v t) I = nodeRead (x.move t) u I := by
  have hs : ∀ i ∈ x.chart.cuts, i+x.l ∈ S := by
    intro i hi
    rcases History.mem_cuts.mp hi with rfl|hi
    · simpa only [zero_add] using h.covers.here
    have hz : i < 0 := by
      by_contra! h
      exact hi (by rw [x.chart.tail i h,x.chart.tail (i+1) (by omega)])
    apply h.jumps (x.tame.mem_toFinset.mpr ?_)
    change x.b (min i 0 + x.l) ≠ x.b (min (i+1) 0 + x.l) at hi
    simpa only [min_eq_left hz.le,min_eq_left (show i+1 ≤ 0 by omega),
      show i+1+x.l=i+x.l+1 by omega] using hi
  have he : (rep u) x.chart x.c (slide S x.v t ∘ Reidx.shift x.l) =
      (rep u) x.chart x.c (Gr.translate x.v t ∘ Reidx.shift x.l) := by
    apply ((test u).supported x.chart x.c).eq
    intro i hi
    exact slide_mem _ _ (hs i hi)
  exact congrArg (fun a : Gr A => push (Reidx.shift x.l) a I) he

private theorem nodeSum_gpd (h : x.Neighborhood S k) (u : V) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) :
    (∑ i ∈ S, gpd i (nodeField x u.val) x.v : Gr A) I = deriv cut (x.v x.l) • nodeCenter x u I := by
  simp only [Gr.sum_apply,gpd_apply]
  have ht := sum_pd (nodeField_smooth x u.val I) S x.v
  have he : (fun t => nodeField x u.val (slide S x.v t) I) =ᶠ[𝓝 0]
      (fun t => cut (x.v x.l+t) • nodeCenter x u I) :=
    Eventually.of_forall fun t => (nodeField_slide h u.val I t).trans (nodeRead_move x u t I hi)
  have hd : HasDerivAt (fun t => cut (x.v x.l+t)) (deriv cut (x.v x.l)) 0 := by
    simpa [Function.comp_def] using! (((cut_smooth.differentiable (by simp)) (x.v x.l+0)).hasDerivAt.comp
      (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (x.v x.l)))
  exact (ht.congr_of_eventuallyEq he.symm).unique (hd.smul_const _)

private theorem nodeRead_horizontal (h : x.Covers S) (hj : x.tame.toFinset ⊆ S) (u : V)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    interior S (nodeRead x u.val) I = 0 := by
  rw [h.congr (g := cut (x.v x.l) • nodeCenter x u) (nodeRead_center x u) I hi,Node.interior_smul,
    Gr.smul_apply,nodeCenter_horizontal u h hj I hi,smul_zero]

private theorem nodeInterior_d (h : x.Neighborhood S k) (u : V) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) :
    interior S (d (nodeField x u.val) x.v) I = deriv cut (x.v x.l) • nodeCenter x u I := by
  have hc := congrArg (fun f : Gr A => f I) (cartan (nodeField_smooth x u.val) S x.v)
  have hz : d (fun v => interior S (nodeField x u.val v)) x.v I = 0 := by
    rw [d_apply]
    refine Finset.sum_eq_zero fun i ha => ?_
    have he : (fun t => interior S (nodeField x u.val (update x.v i t)) (I.erase i)) =ᶠ[𝓝 (x.v i)]
        (fun _ => (0:A)) := by
      filter_upwards [h.perturb i] with t ht
      obtain ⟨ht,hS⟩ := ht
      exact nodeRead_horizontal hS h.jumps u _ (fun j hj => hi j (Finset.mem_erase.mp hj).2)
    rw [pd,he.deriv_eq,deriv_const,smul_zero]
  dsimp only [Gr.add_apply] at hc
  rw [hz,add_zero] at hc
  exact hc.trans (nodeSum_gpd h u I hi)

private theorem nodeInterior_D (h : x.Neighborhood S k) (hx : x.Tail) (u : V)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    interior S (nodeRead x (D u.val)) I = deriv cut (x.v x.l) • nodeCenter x u I := by
  rw [h.covers.congr (nodeDiff hx u.val) I hi,cov,map_add,Gr.add_apply,nodeInterior_d h u I hi,
    interior_mul,Conn.liftForm,Node.interior_map,C.interior_form x.tame h.jumps h.covers.here,
    map_zero,zero_mul,zero_add,Gr.mul_apply]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun J _ => ?_)
  rw [show interior S (nodeField x u.val x.v) (I \ J) = 0 from
    nodeRead_horizontal h.covers h.jumps u _ (fun i he => hi _ (Finset.mem_sdiff.mp he).1),mul_zero,smul_zero]

private theorem nodePd_old (x : Node H) (u : V) {i : ℤ} (hi : i ≠ x.l)
    (I : Finset ℤ) (hI : ∀ j ∈ I, j ≤ x.l) :
    pd i (fun v => nodeField x u.val v I) x.v =
      cut (x.v x.l) • pd i (fun v => nodeField x u.val v I) (Gr.translate x.v (-x.v x.l)) := by
  let t := -x.v x.l
  have he : (fun r => nodeField x u.val (update x.v i r) I) =ᶠ[𝓝 (x.v i)]
      (fun r => cut (x.v x.l) • nodeField x u.val (update (Gr.translate x.v t) i (r+t)) I) := by
    filter_upwards [x.cuts.perturb i] with r hr
    have ha := nodeRead_center (x.adapt _ hr) u I hI
    have hb : Gr.translate (update x.v i r) (-update x.v i r x.l) =
        update (Gr.translate x.v t) i (r+t) := by
      funext j
      by_cases hj : j = i <;> simp [Gr.translate,hj,hi.symm,t]
    change nodeField x u.val (update x.v i r) I = cut (update x.v i r x.l) •
      nodeField x u.val (Gr.translate (update x.v i r) (-update x.v i r x.l)) I at ha
    rwa [hb,update_of_ne hi.symm] at ha
  let F := fun r => nodeField x u.val (update (Gr.translate x.v t) i r) I
  have hd := (nodeField_smooth x u.val I).hasDerivAt le_rfl i (Gr.translate x.v t)
  have hu : HasDerivAt (fun r => F (r+t)) (pd i (fun v => nodeField x u.val v I)
      (Gr.translate x.v t)) (x.v i) := by
    have h : HasDerivAt F _ (x.v i+t) := hd
    simpa [Function.comp_def] using! h.scomp (x.v i) ((hasDerivAt_id' (x.v i)).add_const t)
  exact ((hu.const_smul (cut (x.v x.l))).congr_of_eventuallyEq he).deriv

private theorem nodeD_old (hx : x.Tail) (u : V) (I : Finset ℤ)
    (hI : ∀ j ∈ I, j ≤ x.l) (hl : x.l ∉ I) :
    nodeRead x (D u.val) I = nodeRead x ((ops C μ g W).D u).val I := by
  let y := x.move (-x.v x.l)
  have hy : y.Tail := hx
  have hd : d (nodeField x u.val) x.v I =
      cut (x.v x.l) • d (nodeField x u.val) (Gr.translate x.v (-x.v x.l)) I := by
    rw [d_apply,d_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [nodePd_old x u (show i ≠ x.l by rintro rfl; contradiction) _ (fun j hj =>
      hI _ (Finset.mem_erase.mp hj).2),smul_comm]
  rw [nodeRead_center _ _ _ hI,show (ops C μ g W).D u = (ops C μ g W).cut D u from rfl,
    nodeCenter_cut _ _ I hI hl,nodeDiff hx _ _ hI,nodeDiff hy _ _ hI,cov,cov,Gr.add_apply,Gr.add_apply,
    smul_add,hd]
  congr 1
  change (mapHom (algebraMap ℝ A) (C.form x.b x.l x.v) * nodeRead x u.val) I =
    cut (x.v x.l) • (mapHom (algebraMap ℝ A)
      (C.form x.b x.l (Gr.translate x.v (-x.v x.l))) * nodeCenter x u) I
  rw [(C.basic_form x.tame x.l).time,← Gr.smul_apply,← mul_smul_comm]
  exact Gr.mul_congr (fun _ _ => rfl) fun J hj => nodeRead_center x u J (fun j h => hI j (hj h))

theorem nodeCenter_eq_field_at_zero (x : Node H) (u : V) (I : Finset ℤ)
    (hv : x.v x.l = 0) (hi : ∀ i ∈ I, i ≤ x.l) :
    nodeCenter x u I = nodeField x u.val x.v I := by
  have h := nodeRead_center x u I hi
  rw [hv,cut_one (by norm_num : (0:ℝ) ≤ 2),one_smul] at h
  exact h.symm

theorem nodeCenter_D_at_zero (hx : x.Tail) (u : V) (I : Finset ℤ)
    (hv : x.v x.l = 0) (hi : ∀ i ∈ I, i < x.l) :
    nodeCenter x ((ops C μ g W).D u) I = cov (C.liftForm A x.b x.l) (nodeField x u.val) x.v I := by
  have hle : ∀ i ∈ I, i ≤ x.l := fun i h => (hi i h).le
  have hn : x.l ∉ I := fun h => lt_irrefl _ (hi _ h)
  calc
    _ = nodeRead x ((ops C μ g W).D u).val I := by
      rw [nodeRead_center x _ I hle,hv,cut_one (by norm_num : (0:ℝ) ≤ 2),one_smul]
    _ = nodeRead x (D u.val) I := (nodeD_old hx u I hle hn).symm
    _ = _ := nodeDiff hx u.val I hle

theorem nodeCenter_D_coefficients (hx : x.Tail) (u : V) (I : Finset ℤ)
    (hv : x.v x.l = 0) (hi : ∀ i ∈ I, i < x.l) :
    nodeCenter x ((ops C μ g W).D u) I =
      ∑ i ∈ I, (-1:ℤ)^(I.filter (· < i)).card •
        (pd i (fun v => nodeField x u.val v (I.erase i)) x.v +
          C.endpoint x.b x.v x.l i • nodeField x u.val x.v (I.erase i)) := by
  rw [nodeCenter_D_at_zero hx u I hv hi,cov,Gr.add_apply,Gr.d_apply,Conn.liftForm,Conn.form,
    mapHom_oneForm,oneForm_mul_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_add,Algebra.smul_def]

theorem nodeCenter_D_coefficients_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : A →L[ℝ] E) (hx : x.Tail) (u : V) (I : Finset ℤ)
    (hv : x.v x.l = 0) (hi : ∀ i ∈ I, i < x.l) :
    L (nodeCenter x ((ops C μ g W).D u) I) =
      ∑ i ∈ I, (-1:ℤ)^(I.filter (· < i)).card •
        (pd i (fun v => L (nodeField x u.val v (I.erase i))) x.v +
          C.endpoint x.b x.v x.l i • L (nodeField x u.val x.v (I.erase i))) := by
  rw [nodeCenter_D_coefficients hx u I hv hi,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_add,ContinuousLinearMap.map_smul,pd_clm L (nodeField_smooth x u.val (I.erase i))]

theorem nodeCenter_adapt_old (x : Node H) (u : V) (I : Finset ℤ)
    (hv : x.v x.l = 0) (hi : ∀ i ∈ I, i ≤ x.l) {i : ℤ} (hix : i ≠ x.l) {r : ℝ}
    (hr : OpenCuts (update x.v i r)) :
    nodeCenter (x.adapt _ hr) u I = nodeField x u.val (update x.v i r) I := by
  have ha : (x.adapt _ hr).v (x.adapt _ hr).l = 0 := by
    change update x.v i r x.l = 0
    rwa [update_of_ne hix.symm]
  exact nodeCenter_eq_field_at_zero (x.adapt _ hr) u I ha hi

def nodeNormal (x : Node H) (u : V) := deriv cut (x.v x.l) • (dv x.l * nodeCenter x u)

theorem nodeSlope (hx : x.Tail) (u : V) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    nodeRead x ((clock C μ g W).slope u) I = nodeNormal x u I := by
  obtain ⟨S,k,hs⟩ := neighborhood hx
  have hnormal (J : Finset ℤ) (hJ : ∀ i ∈ J, i ≤ x.l) :
      interior S (nodeNormal x u) J = deriv cut (x.v x.l) • nodeCenter x u J := by
    rw [nodeNormal,Node.interior_smul,interior_mul,interior_dv,ite_eq_left hs.covers.here,one_mul,
      bar_dv,neg_mul,Gr.smul_apply,Gr.add_apply,Gr.neg_apply,dv_mul_apply]
    split
    · rw [nodeCenter_horizontal u hs.covers hs.jumps _ (fun j hj => hJ _ (Finset.mem_erase.mp hj).2),
        smul_zero,neg_zero,add_zero]
    rw [neg_zero,add_zero]
  have he : (nodeRead x (D u.val)-nodeNormal x u) I = nodeRead x ((ops C μ g W).D u).val I := by
    apply hs.covers.eq _ (nodeRead_horizontal hs.covers hs.jumps _) _ I hi
    · intro J hj
      rw [map_sub,Gr.sub_apply,nodeInterior_D hs hx u J hj,hnormal J hj,sub_self]
    intro J hj hl
    rw [Gr.sub_apply,nodeNormal,Gr.smul_apply,dv_mul_apply,ite_eq_right hl,smul_zero,sub_zero,nodeD_old hx u J hj hl]
  rw [Gr.sub_apply,nodeRead_eq _ _ hi,nodeRead_eq _ _ hi] at he
  rw [nodeRead_eq _ _ hi]
  change (D u.val).val (x.row I hi)-((ops C μ g W).D u).val.val (x.row I hi) = _
  rw [← he]
  abel

end Bost.LocallyCompact.haarPathSpace
