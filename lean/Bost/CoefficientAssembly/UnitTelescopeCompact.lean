module

public import Bost.CoefficientAssembly.UnitTelescope

@[expose] public section

noncomputable section
open scoped Classical Topology unitInterval Topology.Homotopy
open Topology ContinuousMap

namespace Bost.CoefficientAssembly.UnitTelescope

variable {M : Type*} [TopologicalSpace M] (f : C(M,M))

def stage (n : ℕ) : C(M, Telescope f) :=
  ⟨point f n 0, continuous_quot_mk.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

def readRepresentative (N : ℕ) (r : ℕ × I × M) : Option M :=
  if (r.1 : ℝ) + (r.2.1 : ℝ) < (N : ℝ) + 1 then some ((f^[N-r.1]) r.2.2) else none

theorem readRepresentative_rel (N : ℕ) {x y : ℕ × I × M} (h : Rel f x y) :
    readRepresentative f N x = readRepresentative f N y := by
  cases h with
  | step n x =>
    change (if (n : ℝ) + 1 < (N : ℝ) + 1 then some ((f^[N-n]) x) else none) =
      (if ((n+1 : ℕ) : ℝ) + 0 < (N : ℝ) + 1 then some ((f^[N-(n+1)]) (f x)) else none)
    simp only [Nat.cast_add, Nat.cast_one, add_zero]
    by_cases hn : n < N
    · have ht : (n : ℝ) + 1 < (N : ℝ) + 1 := by linarith [show (n : ℝ) < N from Nat.cast_lt.mpr hn]
      rw [ite_eq_left ht, ite_eq_left ht]
      have he : N-n = (N-(n+1)).succ := by omega
      exact congrArg some (by rw [he, Function.iterate_succ_apply])
    · have ht : ¬(n : ℝ) + 1 < (N : ℝ) + 1 := by
        linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr (le_of_not_gt hn)]
      rw [ite_eq_right ht, ite_eq_right ht]

def stageRead (N : ℕ) (d : M) (x : Telescope f) : M :=
  (Quot.liftOn x (readRepresentative f N) (fun _ _ => readRepresentative_rel f N)).getD d

theorem stageRead_point (N : ℕ) (d : M) (n : ℕ) (s : I) (x : M)
    (h : (n : ℝ) + (s : ℝ) < (N : ℝ) + 1) :
    stageRead f N d (point f n s x) = (f^[N-n]) x := by
  change (readRepresentative f N (n,s,x)).getD d = _
  rw [readRepresentative, ite_eq_left h]
  rfl

theorem stageRead_stage (N : ℕ) (d x : M) : stageRead f N d (stage f N x) = x := by
  change stageRead f N d (point f N 0 x) = x
  rw [stageRead_point f N d N 0 x (by simp)]
  simp

theorem continuousOn_stageRead (N : ℕ) (d : M) :
    ContinuousOn (stageRead f N d) {x | height f x < (N : ℝ) + 1} := by
  have hU : IsOpen {x : Telescope f | height f x < (N : ℝ) + 1} :=
    isOpen_lt (height f).continuous continuous_const
  apply (isQuotientMap_quot_mk.continuousOn_isOpen_iff hU).mpr
  intro r hr
  apply ContinuousAt.continuousWithinAt
  have hc : ContinuousAt (fun v : ℕ × I × M => (f^[N-r.1]) v.2.2) r :=
    ((f.continuous.iterate (N-r.1)).comp continuous_snd.snd).continuousAt
  refine hc.congr ?_
  have hh : IsOpen {x : ℕ × I × M | x.1 = r.1} := by
    change IsOpen ((Prod.fst : ℕ × I × M → ℕ) ⁻¹' {r.1})
    exact (isOpen_discrete _).preimage continuous_fst
  filter_upwards [hh.mem_nhds (show r.1 = r.1 from rfl), (hU.preimage continuous_quot_mk).mem_nhds hr]
    with v hv hw
  change v.1 = r.1 at hv
  change (f^[N-r.1]) v.2.2 = stageRead f N d (point f v.1 v.2.1 v.2.2)
  rw [stageRead_point f N d v.1 v.2.1 v.2.2 hw, hv]

private abbrev Bounded (N : ℕ) := {x : Telescope f // height f x ≤ (N : ℝ)}

private def timeToStage (N : ℕ) (t : I) (x : Bounded f N) : I :=
  ⟨min (t : ℝ) ((N : ℝ) - height f x.val),
    le_min t.property.1 (sub_nonneg.mpr x.property), (min_le_left _ _).trans t.property.2⟩

private theorem continuous_timeToStage (N : ℕ) :
    Continuous fun w : I × Bounded f N => timeToStage f N w.1 w.2 :=
  (continuous_fst.subtype_val.min (continuous_const.sub
    ((height f).continuous.comp continuous_snd.subtype_val))).subtype_mk _

private def boundedSlide (N : ℕ) : C(I × Bounded f N, Bounded f N) := by
  let S : I × Bounded f N → Telescope f := fun w =>
    shiftHomotopy f (timeToStage f N w.1 w.2, w.2.val)
  have hs (w : I × Bounded f N) : height f (S w) ≤ (N : ℝ) := by
    change height f (shiftHomotopy f (timeToStage f N w.1 w.2, w.2.val)) ≤ _
    rw [height_shiftHomotopy]
    change height f w.2.val + min (w.1 : ℝ) ((N : ℝ) - height f w.2.val) ≤ _
    linarith [min_le_right (w.1 : ℝ) ((N : ℝ) - height f w.2.val)]
  have hc : Continuous S := (shiftHomotopy f).continuous.comp
    ((continuous_timeToStage f N).prodMk continuous_snd.subtype_val)
  exact ⟨fun w => ⟨S w, hs w⟩, hc.subtype_mk hs⟩

private def boundedStep (N : ℕ) : C(Bounded f N, Bounded f N) :=
  (boundedSlide f N).comp ⟨fun x => (1,x), continuous_const.prodMk continuous_id⟩

private def boundedStepHomotopy (N : ℕ) :
    (ContinuousMap.id (Bounded f N)).Homotopy (boundedStep f N) where
  toContinuousMap := boundedSlide f N
  map_zero_left x := by
    apply Subtype.ext
    have he : timeToStage f N 0 x = 0 := by
      apply Subtype.ext
      exact min_eq_left (sub_nonneg.mpr x.property)
    change shiftHomotopy f (timeToStage f N 0 x,x.val) = x.val
    rw [he]
    exact (shiftHomotopy f).map_zero_left x.val
  map_one_left _ := rfl

private theorem height_boundedStep (N : ℕ) (x : Bounded f N) :
    height f (boundedStep f N x).val = min (height f x.val + 1) (N : ℝ) := by
  change height f (shiftHomotopy f (timeToStage f N 1 x, x.val)) = _
  rw [height_shiftHomotopy]
  change height f x.val + min 1 ((N : ℝ) - height f x.val) = _
  rw [add_min, add_sub_cancel]

private theorem height_nonneg (x : Telescope f) : 0 ≤ height f x := by
  refine Quot.inductionOn x fun ⟨n,t,a⟩ => ?_
  exact add_nonneg (Nat.cast_nonneg n) t.property.1

private theorem at_stage_of_height (N : ℕ) (x : Telescope f) (h : height f x = N) :
    ∃ y : M, x = stage f N y := by
  refine Quot.inductionOn x (fun ⟨n,t,a⟩ hx => ?_) h
  change (n : ℝ) + (t : ℝ) = N at hx
  have hh : (n : ℝ) ≤ N := by linarith [t.property.1]
  have hn : n ≤ N := Nat.cast_le.mp hh
  by_cases hj : n = N
  · subst n
    have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith)
    exact ⟨a, congrArg (fun u => point f N u a) ht⟩
  · have hk : n+1 = N := by
      have h₂ : n + 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_ne hn hj)
      have hreal : (N : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by push_cast; linarith [t.property.2]
      have h₃ : N ≤ n + 1 := Nat.cast_le.mp hreal
      exact le_antisymm h₂ h₃
    have ht : t = 1 := Subtype.ext (by
      change (t : ℝ) = 1
      rw [← hk] at hx
      push_cast at hx
      linarith)
    exact ⟨f a, by change point f n t a = point f N 0 (f a); rw [ht, point_glue, hk]⟩

theorem homotopic_into_stage {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (g : C(Z,Telescope f)) (d : M) :
    ∃ N, ∃ p : C(Z,M), g.Homotopic ((stage f N).comp p) := by
  obtain ⟨N,hN⟩ := compact_cylinder_bound f g
  have hB (z : Z) : height f (g z) ≤ N := by
    obtain ⟨n,hn,t,x,hx⟩ := hN z
    rw [hx, height_point]
    calc
      (n : ℝ) + (t : ℝ) ≤ (n : ℝ) + 1 := by linarith [t.property.2]
      _ ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
  let gB : C(Z, Bounded f N) := ⟨fun z => ⟨g z, hB z⟩, g.continuous.subtype_mk hB⟩
  let V : C(Bounded f N, Telescope f) := ⟨Subtype.val, continuous_subtype_val⟩
  let advance : ℕ → C(Bounded f N, Bounded f N) :=
    Nat.rec (ContinuousMap.id _) (fun _ a => (boundedStep f N).comp a)
  have hA (k : ℕ) : (ContinuousMap.id (Bounded f N)).Homotopic (advance k) := by
    induction k with
    | zero => exact .refl _
    | succ k hk =>
      exact hk.trans (by simpa only [ContinuousMap.id_comp] using
        ((show (ContinuousMap.id _).Homotopic (boundedStep f N) from
          ⟨boundedStepHomotopy f N⟩).comp (.refl (advance k))))
  have hH (k : ℕ) (x : Bounded f N) :
      min (k : ℝ) (N : ℝ) ≤ height f (advance k x).val := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero]
      change min 0 (N : ℝ) ≤ height f x.val
      exact (min_le_left _ _).trans (height_nonneg f x.val)
    | succ k ih =>
      change min ((k+1 : ℕ) : ℝ) (N : ℝ) ≤ height f (boundedStep f N (advance k x)).val
      rw [height_boundedStep]
      push_cast
      by_cases h : (k : ℝ) ≤ N
      · have he : (k : ℝ) ≤ height f (advance k x).val := by simpa [min_eq_left h] using ih
        exact min_le_min_right _ (by linarith)
      · have he : height f (advance k x).val = N :=
          le_antisymm (advance k x).property (by simpa [min_eq_right (le_of_not_ge h)] using ih)
        rw [he, min_eq_right (show (N : ℝ) ≤ N + 1 by linarith)]
        exact min_le_right _ _
  let W := V.comp ((advance N).comp gB)
  have hW (z : Z) : height f (W z) = N := by
    change height f (advance N (gB z)).val = N
    exact le_antisymm (advance N (gB z)).property (by simpa using hH N (gB z))
  have hp : Continuous fun z => stageRead f N d (W z) := by
    have hc := continuousOn_stageRead f N d
    apply continuousOn_univ.mp (hc.comp W.continuous.continuousOn ?_)
    intro z _
    change height f (W z) < (N : ℝ) + 1
    rw [hW]
    linarith
  refine ⟨N, ⟨_,hp⟩, ?_⟩
  have he : W = (stage f N).comp ⟨_,hp⟩ := by
    ext z
    obtain ⟨a,ha⟩ := at_stage_of_height f N (W z) (hW z)
    change W z = stage f N (stageRead f N d (W z))
    exact ha.trans (congrArg (stage f N) (by rw [ha, stageRead_stage])).symm
  rw [← he]
  exact (Homotopic.refl V).comp ((hA N).comp (Homotopic.refl gB))

def advanceStage (n : ℕ) : C(M,M) := ⟨f^[n], f.continuous.iterate n⟩

theorem homotopic_at_common_stage {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (n m : ℕ) (p q : C(Z,M)) (d : M)
    (h : ((stage f n).comp p).Homotopic ((stage f m).comp q)) :
    ∃ N : ℕ, n ≤ N ∧ m ≤ N ∧
      ((advanceStage f (N-n)).comp p).Homotopic ((advanceStage f (N-m)).comp q) := by
  obtain ⟨H⟩ := h
  obtain ⟨K,hK⟩ := compact_cylinder_bound f H.toContinuousMap
  let N := max K (max n m)
  have hn : n ≤ N := le_trans (le_max_left n m) (le_max_right K _)
  have hm : m ≤ N := le_trans (le_max_right n m) (le_max_right K _)
  have hb (w : I × Z) : height f (H w) < (N : ℝ) + 1 := by
    obtain ⟨k,hk,t,x,hx⟩ := hK w
    change H w = _ at hx
    rw [hx, height_point]
    have hN : ((k+1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (le_trans (Nat.succ_le_of_lt hk) (le_max_left K _))
    push_cast at hN
    linarith [t.property.2]
  have hc : Continuous fun w => stageRead f N d (H w) :=
    continuousOn_univ.mp ((continuousOn_stageRead f N d).comp H.continuous.continuousOn (fun w _ => hb w))
  refine ⟨N, hn, hm, ⟨⟨⟨fun w => stageRead f N d (H w), hc⟩, ?_, ?_⟩⟩⟩
  · intro z
    change stageRead f N d (H (0,z)) = _
    exact (congrArg (stageRead f N d) (H.map_zero_left z)).trans
      (stageRead_point f N d n 0 (p z) (by
        change (n : ℝ) + 0 < (N : ℝ) + 1
        linarith [show (n : ℝ) ≤ N from Nat.cast_le.mpr hn]))
  · intro z
    change stageRead f N d (H (1,z)) = _
    exact (congrArg (stageRead f N d) (H.map_one_left z)).trans
      (stageRead_point f N d m 0 (q z) (by
        change (m : ℝ) + 0 < (N : ℝ) + 1
        linarith [show (m : ℝ) ≤ N from Nat.cast_le.mpr hm]))

end Bost.CoefficientAssembly.UnitTelescope
