module

public import Bost.Analytic.UnitHomotopyLifting

@[expose] public section

noncomputable section
open scoped unitInterval Topology

namespace Bost.Analytic

variable {R D Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
variable [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
variable [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
variable (p : D →* R) {E : Set Z}

structure RelativeUnitLoop (R Z : Type*) [One R] [TopologicalSpace R] [TopologicalSpace Z] (E : Set Z) where
  map : C(I × Z, R)
  at_zero : ∀ z, map (0, z) = 1
  at_one : ∀ z, map (1, z) = 1
  on_subset : ∀ (t : I) z, z ∈ E → map (t, z) = 1

structure RelativeUnitLift (f : RelativeUnitLoop R Z E) where
  map : C(I × Z, D)
  projects : ∀ w, p (map w) = f.map w
  at_zero : ∀ z, map (0, z) = 1
  on_subset : ∀ (t : I) z, z ∈ E → map (t, z) = 1

namespace RelativeUnitLift

variable {p} {f : RelativeUnitLoop R Z E}

def endpoint (L : RelativeUnitLift p f) : C(Z, p.ker) :=
  ⟨fun z => ⟨L.map (1, z), (L.projects (1, z)).trans (f.at_one z)⟩,
    (L.map.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem exists_of_localSection (f : RelativeUnitLoop R Z E) {V : Set R}
    (hV : IsOpen V) (h₁ : (1 : R) ∈ V) (s : C(V, D))
    (hs : ∀ v, p (s v) = v.val) (hs₁ : s ⟨1, h₁⟩ = 1) : Nonempty (RelativeUnitLift p f) := by
  obtain ⟨F, h₀, hmap, hrel⟩ := lift_compact_homotopy p hV h₁ s hs hs₁ f.map
    (ContinuousMap.const Z 1) (fun z => (map_one p).trans (f.at_zero z).symm)
  exact ⟨⟨F, hmap, h₀, fun t z hz => hrel z (fun v => (f.on_subset v z hz).trans (f.at_zero z).symm) t⟩⟩

def endpointHomotopy (L M : RelativeUnitLift p f) : L.endpoint.HomotopyRel M.endpoint E where
  toFun w := ⟨L.map (1, w.2) * ((L.map w)⁻¹ * M.map w), by
    change p (L.map (1, w.2) * ((L.map w)⁻¹ * M.map w)) = 1
    rw [map_mul, map_mul, map_inv, L.projects, L.projects, M.projects, f.at_one, inv_mul_cancel, mul_one]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (L.map.continuous.comp (continuous_const.prodMk continuous_snd)).mul
      (L.map.continuous.inv.mul M.map.continuous)
  map_zero_left z := Subtype.ext (by simp [endpoint, L.at_zero, M.at_zero])
  map_one_left z := Subtype.ext (by simp [endpoint])
  prop' t z hz := Subtype.ext (by simp [endpoint, L.on_subset _ _ hz, M.on_subset _ _ hz])

theorem endpoint_homotopic_of_loops_homotopic {g : RelativeUnitLoop R Z E}
    (L : RelativeUnitLift p f) (M : RelativeUnitLift p g)
    (H : f.map.HomotopyRel g.map {w | w.1 = 0 ∨ w.1 = 1 ∨ w.2 ∈ E})
    {V : Set R} (hV : IsOpen V) (h₁ : (1 : R) ∈ V) (s : C(V, D))
    (hs : ∀ v, p (s v) = v.val) (hs₁ : s ⟨1, h₁⟩ = 1) :
    L.endpoint.HomotopicRel M.endpoint E := by
  let F : C(I × (I × Z), R) := ⟨fun w => H (w.2.1, (w.1, w.2.2)),
    H.continuous.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))⟩
  have hF₀ (w : I × Z) : p ((ContinuousMap.const (I × Z) (1 : D)) w) = F (0, w) := by
    change p 1 = H (w.1, (0, w.2))
    rw [map_one, H.eq_fst w.1 (Or.inl rfl), f.at_zero]
  obtain ⟨J, hzero, hJ, hfixed⟩ := lift_compact_homotopy p hV h₁ s hs hs₁ F (ContinuousMap.const _ 1) hF₀
  have Jsubset (t r : I) (z : Z) (hz : z ∈ E) : J (t, (r, z)) = 1 := by
    apply hfixed (r, z) _ t
    intro a
    have hunit (a : I) : F (a, (r, z)) = 1 :=
      (H.eq_fst r (Or.inr (Or.inr hz))).trans (f.on_subset a z hz)
    exact (hunit a).trans (hunit 0).symm
  have Tend (r : I) (z : Z) : p (J (1, (r, z))) = 1 :=
    (hJ (1, (r, z))).trans ((H.eq_fst r (Or.inr (Or.inl rfl))).trans (f.at_one z))
  let LF : RelativeUnitLift p f := ⟨⟨fun w => J (w.1, (0, w.2)),
    J.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩,
    fun w => (hJ (w.1, (0, w.2))).trans (H.apply_zero w), fun z => hzero (0, z),
    fun t z hz => Jsubset t 0 z hz⟩
  let LG : RelativeUnitLift p g := ⟨⟨fun w => J (w.1, (1, w.2)),
    J.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩,
    fun w => (hJ (w.1, (1, w.2))).trans (H.apply_one w), fun z => hzero (1, z),
    fun t z hz => Jsubset t 1 z hz⟩
  have hFG : LF.endpoint.HomotopyRel LG.endpoint E := {
    toFun := fun (r, z) => ⟨J (1, (r, z)), Tend r z⟩
    continuous_toFun := (J.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := fun t z hz => Subtype.ext ((Jsubset 1 t z hz).trans (Jsubset 1 0 z hz).symm) }
  exact ⟨(L.endpointHomotopy LF).trans (hFG.trans (LG.endpointHomotopy M))⟩

def endpointNullHomotopy (L : RelativeUnitLift p f) :
    (ContinuousMap.const Z 1).HomotopyRel (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ L.endpoint) E where
  toFun := L.map
  continuous_toFun := L.map.continuous
  map_zero_left := L.at_zero
  map_one_left := fun _ => rfl
  prop' := L.on_subset

omit [CompactSpace Z] [IsTopologicalGroup R] [IsTopologicalGroup D] in
theorem exists_endpoint_iff (hp : Continuous p) (a : C(Z, p.ker)) :
    (∃ f : RelativeUnitLoop R Z E, ∃ L : RelativeUnitLift p f, L.endpoint = a) ↔
      (ContinuousMap.const Z 1).HomotopicRel (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ a) E := by
  constructor
  · rintro ⟨f, L, rfl⟩
    exact ⟨L.endpointNullHomotopy⟩
  · rintro ⟨H⟩
    let q : RelativeUnitLoop R Z E :=
      ⟨⟨fun w => p (H w), hp.comp H.continuous⟩,
        fun z => (congrArg p (H.apply_zero z)).trans (map_one p),
        fun z => (congrArg p (H.apply_one z)).trans (a z).property,
        fun t z hz => (congrArg p (H.eq_fst t hz)).trans (map_one p)⟩
    let L : RelativeUnitLift p q := ⟨⟨H, H.continuous⟩, fun _ => rfl,
      H.apply_zero, fun t _ hz => H.eq_fst t hz⟩
    exact ⟨q, L, ContinuousMap.ext fun z => Subtype.ext (H.apply_one z)⟩

end RelativeUnitLift

end Bost.Analytic
