module

public import Bost.Criterion.Simplicial.Complex
public import Bost.KK.BottCube
public import Bost.KK.Orbit.InducedSpace
public import Bost.KK.Orbit.InductionData

@[expose] public noncomputable section

open Set Topology
open scoped Classical

namespace Bost.Simplicial

open KK KK.Orbit Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [MulAction G V] [TopologicalSpace V] [DiscreteTopology V] [ContinuousSMul G V]

variable (G) in
def faceStabilizer (s : Finset V) : OpenSubgroup G where
  carrier := {g | ∀ v ∈ s, g • v = v}
  mul_mem' ha hb v hv := by rw [mul_smul,hb v hv,ha v hv]
  one_mem' v _ := one_smul G v
  inv_mem' h v hv := inv_smul_eq_iff.mpr (h v hv).symm
  isOpen' := by
    have he : {g : G | ∀ v ∈ s, g • v = v} = ⋂ v ∈ s, (fun g : G => g • v) ⁻¹' {v} := by
      ext g
      simp only [mem_ofPred_eq,mem_iInter,mem_preimage,mem_singleton_iff]
    change IsOpen {g : G | ∀ v ∈ s, g • v = v}
    rw [he]
    exact isOpen_biInter_finset fun v _ =>
      (isOpen_discrete _).preimage (continuous_id.smul continuous_const)

namespace Ambient

variable (K : Ambient G V)

omit [IsTopologicalGroup G] in
theorem image_eq_iff {s : Finset V} (hs : s ∈ K.faces) (g h : G) :
    s.image (g • ·) = s.image (h • ·) ↔ g⁻¹ * h ∈ faceStabilizer G s := by
  constructor
  · intro he
    refine K.fixes s hs (g⁻¹ * h) ?_
    rw [← image_smul_smul,← he,image_inv_smul_smul]
  · intro hf
    have k : s.image ((g⁻¹ * h) • ·) = s :=
      (Finset.image_congr fun v hv => hf v hv).trans Finset.image_id'
    calc s.image (g • ·) = (s.image ((g⁻¹ * h) • ·)).image (g • ·) := by rw [k]
      _ = s.image (h • ·) := by rw [image_smul_smul,mul_inv_cancel_left]

def openSimplex (t : Finset V) : Set K.Space := {x | ∀ v, 0 < x.val v ↔ v ∈ t}

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul G V] in
theorem smul_mem_openSimplex (g : G) {t : Finset V} {x : K.Space} (hx : x ∈ K.openSimplex t) :
    g • x ∈ K.openSimplex (t.image (g • ·)) := by
  intro v
  change 0 < x.val (g⁻¹ • v) ↔ _
  rw [hx,Finset.mem_image]
  exact ⟨fun h => ⟨_,h,smul_inv_smul g v⟩,fun ⟨w,hw,he⟩ => by rwa [← he,inv_smul_smul]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul G V] in
theorem openSimplex_unique {t t' : Finset V} {x : K.Space} (h : x ∈ K.openSimplex t)
    (h' : x ∈ K.openSimplex t') : t = t' :=
  Finset.ext fun v => (h v).symm.trans (h' v)

omit [IsTopologicalGroup G] in
theorem smul_openSimplex_eq {s : Finset V} {g : G} (hg : g ∈ faceStabilizer G s) {x : K.Space}
    (hx : x ∈ K.openSimplex s) : g • x = x := by
  refine Subtype.ext (funext fun v => ?_)
  change x.val (g⁻¹ • v) = x.val v
  have hi : g⁻¹ ∈ faceStabilizer G s := inv_mem hg
  by_cases hv : v ∈ s
  · rw [hi v hv]
  · have hw : g⁻¹ • v ∉ s := fun h => hv (by
      have k := hg _ h
      rw [smul_inv_smul] at k
      rwa [← k] at h)
    have z (w : V) (h : w ∉ s) : x.val w = 0 :=
      le_antisymm (not_lt.mp fun p => h ((hx w).mp p)) (x.prop.1 w)
    rw [z v hv,z _ hw]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul G V] in
theorem sum_openSimplex {s : Finset V} {x : K.Space} (hx : x ∈ K.openSimplex s) :
    ∑ v ∈ s, x.val v = 1 := by
  obtain ⟨t,_,ho,hsum⟩ := x.prop.2
  refine (Finset.sum_subset (fun v hv => ?_) fun v _ hv => ?_).trans hsum
  · by_contra h
    exact (ne_of_gt ((hx v).mpr hv)) (ho v h)
  · exact le_antisymm (not_lt.mp fun p => hv ((hx v).mp p)) (x.prop.1 v)

section Coordinates

variable {s : Finset V} (hs : s ∈ K.faces) {n : ℕ} (hn : s.card = n + 1)
  {v₀ : V} (h₀ : v₀ ∈ s) (e : Fin n ≃ s.erase v₀)

def simplexWeight (y : Fin n → ℝ) (v : V) : ℝ :=
  if v = v₀ then 1 else if h : v ∈ s.erase v₀ then Real.exp (y (e.symm ⟨v,h⟩)) else 0

omit [MulAction G V] [TopologicalSpace V] [DiscreteTopology V] in
theorem simplexWeight_pos (y : Fin n → ℝ) {v : V} (hv : v ∈ s) : 0 < simplexWeight e y v := by
  unfold simplexWeight
  split
  · exact one_pos
  · next h => rw [dite_eq_left (Finset.mem_erase.mpr ⟨h,hv⟩)]
              exact Real.exp_pos _

omit [MulAction G V] [TopologicalSpace V] [DiscreteTopology V] in
include h₀ in
theorem simplexWeight_zero (y : Fin n → ℝ) {v : V} (hv : v ∉ s) : simplexWeight e y v = 0 := by
  unfold simplexWeight
  rw [ite_eq_right (fun h : v = v₀ => hv (by rw [h]; exact h₀)),
    dite_eq_right (fun h => hv (Finset.mem_of_mem_erase h))]

omit [MulAction G V] [TopologicalSpace V] [DiscreteTopology V] in
include h₀ in
theorem simplexWeight_sum_pos (y : Fin n → ℝ) : 0 < ∑ v ∈ s, simplexWeight e y v :=
  Finset.sum_pos (fun _ hv => simplexWeight_pos e y hv) ⟨v₀,h₀⟩

def simplexPoint (y : Fin n → ℝ) : K.Space :=
  ⟨fun v => simplexWeight e y v / ∑ w ∈ s, simplexWeight e y w,fun v => by
      refine div_nonneg ?_ (simplexWeight_sum_pos h₀ e y).le
      by_cases hv : v ∈ s
      · exact (simplexWeight_pos e y hv).le
      · exact (simplexWeight_zero h₀ e y hv).ge,
    s,hs,fun v hv => show simplexWeight e y v / _ = 0 by
      rw [simplexWeight_zero h₀ e y hv,zero_div],
    show ∑ v ∈ s, simplexWeight e y v / ∑ w ∈ s, simplexWeight e y w = 1 by
      rw [← Finset.sum_div,div_self (simplexWeight_sum_pos h₀ e y).ne']⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul G V] in
theorem simplexPoint_mem (y : Fin n → ℝ) : K.simplexPoint hs h₀ e y ∈ K.openSimplex s := by
  intro v
  change 0 < simplexWeight e y v / ∑ w ∈ s, simplexWeight e y w ↔ v ∈ s
  constructor
  · intro h
    by_contra hv
    rw [simplexWeight_zero h₀ e y hv,zero_div] at h
    exact lt_irrefl 0 h
  · exact fun hv => div_pos (simplexWeight_pos e y hv) (simplexWeight_sum_pos h₀ e y)

def simplexHomeo : K.openSimplex s ≃ₜ (Fin n → ℝ) where
  toFun x k := Real.log (x.val.val (e k) / x.val.val v₀)
  invFun y := ⟨K.simplexPoint hs h₀ e y,K.simplexPoint_mem hs h₀ e y⟩
  left_inv x := by
    have h0 : 0 < x.val.val v₀ := (x.prop v₀).mpr h₀
    have hw : ∀ v ∈ s, simplexWeight e (fun k => Real.log (x.val.val (e k) / x.val.val v₀)) v =
        x.val.val v / x.val.val v₀ := by
      intro v hv
      unfold simplexWeight
      split
      · next h => rw [h,div_self h0.ne']
      · next h =>
        have he := Finset.mem_erase.mpr ⟨h,hv⟩
        rw [dite_eq_left he]
        simp only [e.apply_symm_apply]
        exact Real.exp_log (div_pos ((x.prop v).mpr hv) h0)
    have hsum : ∑ v ∈ s, simplexWeight e (fun k => Real.log (x.val.val (e k) / x.val.val v₀)) v =
        1 / x.val.val v₀ := by
      rw [Finset.sum_congr rfl hw,← Finset.sum_div,K.sum_openSimplex x.prop]
    refine Subtype.ext (Subtype.ext (funext fun v => ?_))
    change simplexWeight e _ v / ∑ w ∈ s, simplexWeight e _ w = x.val.val v
    rw [hsum]
    by_cases hv : v ∈ s
    · rw [hw v hv]
      field_simp
    · rw [simplexWeight_zero h₀ e _ hv,zero_div]
      exact le_antisymm (x.val.prop.1 v) (not_lt.mp fun p => hv ((x.prop v).mp p))
  right_inv y := by
    funext k
    have hk : (e k : V) ∈ s := Finset.mem_of_mem_erase (e k).prop
    have hne : (e k : V) ≠ v₀ := Finset.ne_of_mem_erase (e k).prop
    have h1 : simplexWeight e y (e k) = Real.exp (y k) := by
      unfold simplexWeight
      rw [ite_eq_right hne,dite_eq_left (e k).prop,Subtype.coe_eta,e.symm_apply_apply]
    have h2 : simplexWeight e y v₀ = 1 := ite_eq_left rfl
    change Real.log ((simplexWeight e y (e k) / ∑ w ∈ s, simplexWeight e y w) /
      (simplexWeight e y v₀ / ∑ w ∈ s, simplexWeight e y w)) = y k
    rw [div_div_div_cancel_right₀ (simplexWeight_sum_pos h₀ e y).ne',h1,h2,div_one,Real.log_exp]
  continuous_toFun := by
    have c (v : V) : Continuous fun x : K.openSimplex s => x.val.val v :=
      (K.continuous_coordinate v).comp continuous_subtype_val
    have p (v : V) (hv : v ∈ s) (x : K.openSimplex s) : 0 < x.val.val v := (x.prop v).mpr hv
    refine continuous_pi fun k => ?_
    have hk : (e k : V) ∈ s := Finset.mem_of_mem_erase (e k).prop
    exact ((c _).div (c v₀) fun x => (p v₀ h₀ x).ne').log fun x =>
      (div_pos (p _ hk x) (p v₀ h₀ x)).ne'
  continuous_invFun := by
    have c (v : V) : Continuous fun y : Fin n → ℝ => simplexWeight e y v := by
      unfold simplexWeight
      split
      · exact continuous_const
      · split
        · exact Real.continuous_exp.comp (continuous_apply _)
        · exact continuous_const
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v => ?_) _) _
    exact (c v).div (continuous_finsetSum _ fun w _ => c w) fun y =>
      (simplexWeight_sum_pos h₀ e y).ne'

end Coordinates

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul G V] in
theorem exists_openSimplexCube {s : Finset V} (hs : s ∈ K.faces) :
    Nonempty (openCube (s.card - 1) ≃ₜ K.openSimplex s) := by
  obtain ⟨v₀,h₀⟩ := K.nonempty_face s hs
  have hn : s.card = s.card - 1 + 1 := by
    have := Finset.card_pos.mpr ⟨v₀,h₀⟩
    omega
  let e : Fin (s.card - 1) ≃ s.erase v₀ :=
    (Finset.equivFinOfCardEq (Finset.card_erase_of_mem h₀)).symm
  exact ⟨(BottCube.cubePi _).trans
    ((Homeomorph.piCongrRight fun _ => BottCube.intervalHomeo).trans
      (K.simplexHomeo hs h₀ e).symm)⟩

def openSimplexCube {s : Finset V} (hs : s ∈ K.faces) :
    openCube (s.card - 1) ≃ₜ K.openSimplex s :=
  Classical.choice (K.exists_openSimplexCube hs)

variable {S : Type u} [TopologicalSpace S] [MulAction G S]

def cellSet (s : Finset V) (L : CocompactSubspace (faceStabilizer G s) S) :
    SubMulAction G (S × K.Space) where
  carrier := {z | ∃ g : G, z.2 ∈ K.openSimplex (s.image (g • ·)) ∧ g⁻¹ • z.1 ∈ L}
  smul_mem' h z := by
    rintro ⟨g,h2,h1⟩
    refine ⟨h * g,?_,?_⟩
    · have k := K.smul_mem_openSimplex h h2
      rwa [image_smul_smul] at k
    · change (h * g)⁻¹ • h • z.1 ∈ L
      rwa [mul_inv_rev,mul_smul,inv_smul_smul]

variable [SecondCountableTopology G] [ContinuousSMul G S] {s : Finset V} (hs : s ∈ K.faces)
  (L : CocompactSubspace (faceStabilizer G s) S)

local notation "U" => faceStabilizer G s

local notation "r" => representatives (faceStabilizer G s)

omit [ContinuousSMul G S] in
theorem cellPoint_mem (i : Cosets U) (t : openCube (s.card - 1)) (l : L) :
    (r i • (l : S),r i • (K.openSimplexCube hs t).val) ∈ K.cellSet s L :=
  ⟨r i,K.smul_mem_openSimplex _ (K.openSimplexCube hs t).prop,by
    change (r i)⁻¹ • r i • (l : S) ∈ L
    rw [inv_smul_smul]
    exact l.prop⟩

theorem representative_mem (i : Cosets U) (g : G)
    (h : coordinates U i = QuotientGroup.mk g) : (r i)⁻¹ * g ∈ U := by
  refine QuotientGroup.eq.mp (Eq.trans ?_ h)
  have k := congrArg (coordinates U) (representatives_smul U i)
  rw [coordinates_smul,origin,Equiv.apply_symm_apply] at k
  change (QuotientGroup.mk (r i * 1) : G ⧸ (faceStabilizer G s).toSubgroup) = coordinates U i at k
  rwa [mul_one] at k

omit [ContinuousSMul G S] in
include hs in
theorem exists_cellIndex (z : K.cellSet s L) :
    ∃ i : Cosets U, z.val.2 ∈ K.openSimplex (s.image (r i • ·)) ∧ (r i)⁻¹ • z.val.1 ∈ L := by
  obtain ⟨g,h2,h1⟩ := z.prop
  let i : Cosets U := (coordinates U).symm (QuotientGroup.mk g)
  have hm : (r i)⁻¹ * g ∈ U := representative_mem i g ((coordinates U).apply_symm_apply _)
  have he : s.image (r i • ·) = s.image (g • ·) := (K.image_eq_iff hs _ _).mpr hm
  refine ⟨i,by rwa [he],?_⟩
  have k : (r i)⁻¹ • z.val.1 = (⟨_,hm⟩ : U) • g⁻¹ • z.val.1 := by
    change _ = ((r i)⁻¹ * g) • g⁻¹ • z.val.1
    rw [mul_smul,smul_inv_smul]
  rw [k]
  exact L.smul_mem _ h1

include hs in
theorem cellIndex_unique (i j : Cosets U) {x : K.Space}
    (hi : x ∈ K.openSimplex (s.image (r i • ·))) (hj : x ∈ K.openSimplex (s.image (r j • ·))) :
    i = j := by
  have hm := (K.image_eq_iff hs _ _).mp (K.openSimplex_unique hi hj)
  calc i = r i • origin U := (representatives_smul U i).symm
    _ = r i • ((r i)⁻¹ * r j) • origin U := by rw [fixes_origin U _ hm]
    _ = r j • origin U := by rw [← mul_smul,mul_inv_cancel_left]
    _ = j := representatives_smul U j

def cellIndex (z : K.cellSet s L) : Cosets U := (K.exists_cellIndex hs L z).choose

omit [ContinuousSMul G S] in
theorem cellIndex_spec (z : K.cellSet s L) :
    z.val.2 ∈ K.openSimplex (s.image (r (K.cellIndex hs L z) • ·)) ∧
      (r (K.cellIndex hs L z))⁻¹ • z.val.1 ∈ L :=
  (K.exists_cellIndex hs L z).choose_spec

omit [ContinuousSMul G S] in
theorem continuous_cellIndex : Continuous (K.cellIndex hs L) := by
  refine continuous_discrete_rng.mpr fun j => ?_
  have he : K.cellIndex hs L ⁻¹' {j} =
      ⋂ v ∈ s.image (r j • ·), {z : K.cellSet s L | 0 < z.val.2.val v} := by
    ext z
    have hz := (K.cellIndex_spec hs L z).1
    simp only [mem_preimage,mem_singleton_iff,mem_iInter,mem_ofPred_eq]
    constructor
    · intro h v hv
      rw [← h] at hv
      exact (hz v).mpr hv
    · intro h
      refine K.cellIndex_unique hs _ j hz ?_
      have hc : s.image (r j • ·) = s.image (r (K.cellIndex hs L z) • ·) :=
        Finset.eq_of_subset_of_card_le (fun v hv => (hz v).mp (h v hv))
          (le_of_eq ((card_image_smul _ s).trans (card_image_smul _ s).symm))
      rw [hc]
      exact hz
  rw [he]
  exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const
    ((K.continuous_coordinate v).comp (continuous_snd.comp continuous_subtype_val))

omit [ContinuousSMul G S] in
theorem cellBase_mem (z : K.cellSet s L) :
    (r (K.cellIndex hs L z))⁻¹ • z.val.2 ∈ K.openSimplex s := by
  have h := K.smul_mem_openSimplex (r (K.cellIndex hs L z))⁻¹ (K.cellIndex_spec hs L z).1
  rwa [image_inv_smul_smul] at h

omit [ContinuousSMul G S] in
theorem cellFiber_mem (z : K.cellSet s L) : (r (K.cellIndex hs L z))⁻¹ • z.val.1 ∈ L :=
  (K.cellIndex_spec hs L z).2

def cellHomeo :
    InducedSpace U r (representatives_smul U) (openCube (s.card - 1) × L) ≃ₜ K.cellSet s L where
  toFun p := ⟨_,K.cellPoint_mem hs L p.1 p.2.1 p.2.2⟩
  invFun z := (K.cellIndex hs L z,
    ((K.openSimplexCube hs).symm ⟨_,K.cellBase_mem hs L z⟩,⟨_,K.cellFiber_mem hs L z⟩))
  left_inv p := by
    obtain ⟨i,t,l⟩ := p
    let z : K.cellSet s L := ⟨_,K.cellPoint_mem hs L i t l⟩
    have hi : K.cellIndex hs L z = i :=
      K.cellIndex_unique hs _ i (K.cellIndex_spec hs L z).1
        (K.smul_mem_openSimplex _ (K.openSimplexCube hs t).prop)
    refine Prod.ext hi (Prod.ext ?_ (Subtype.ext ?_))
    · refine (K.openSimplexCube hs).symm_apply_eq.mpr (Subtype.ext ?_)
      change (r (K.cellIndex hs L z))⁻¹ • r i • (K.openSimplexCube hs t).val = _
      rw [hi,inv_smul_smul]
    · change (r (K.cellIndex hs L z))⁻¹ • r i • (l : S) = l
      rw [hi,inv_smul_smul]
  right_inv z := by
    refine Subtype.ext (Prod.ext (smul_inv_smul _ _) ?_)
    change r (K.cellIndex hs L z) • (K.openSimplexCube hs ((K.openSimplexCube hs).symm
      ⟨_,K.cellBase_mem hs L z⟩)).val = z.val.2
    rw [Homeomorph.apply_symm_apply,smul_inv_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    change Continuous fun p : Cosets U × (openCube (s.card - 1) × L) =>
      (r p.1 • (p.2.2 : S),r p.1 • (K.openSimplexCube hs p.2.1).val)
    refine continuous_prod_of_discrete_left.mpr fun i => ?_
    exact ((continuous_subtype_val.comp continuous_snd).const_smul (r i)).prodMk
      ((continuous_subtype_val.comp
        ((K.openSimplexCube hs).continuous.comp continuous_fst)).const_smul (r i))
  continuous_invFun := by
    have hr : Continuous fun z : K.cellSet s L => (r (K.cellIndex hs L z))⁻¹ :=
      ((continuous_of_discreteTopology : Continuous r).comp (K.continuous_cellIndex hs L)).inv
    exact (K.continuous_cellIndex hs L).prodMk
      (((K.openSimplexCube hs).symm.continuous.comp
        ((hr.smul (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).prodMk
        ((hr.smul (continuous_fst.comp continuous_subtype_val)).subtype_mk _))

theorem cellHomeo_smul (g : G)
    (p : InducedSpace U r (representatives_smul U) (openCube (s.card - 1) × L))
    (i : Cosets U) (t : openCube (s.card - 1)) (l : L) (hp : p = (i,(t,l))) :
    K.cellHomeo hs L (g • i,(t,spaceCocycle U r (representatives_smul U) g i • l)) =
      g • K.cellHomeo hs L p := by
  subst hp
  set c := spaceCocycle U r (representatives_smul U) g i with hc
  have hv : r (g • i) * (c : G) = g * r i := by
    rw [hc,spaceCocycle_val]
    group
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change r (g • i) • (c : G) • (l : S) = g • r i • (l : S)
    rw [← mul_smul,hv,mul_smul]
  · change r (g • i) • (K.openSimplexCube hs t).val = g • r i • (K.openSimplexCube hs t).val
    conv_lhs => rw [← K.smul_openSimplex_eq c.prop (K.openSimplexCube hs t).prop]
    rw [← mul_smul,hv,mul_smul]

end Ambient

end Bost.Simplicial
