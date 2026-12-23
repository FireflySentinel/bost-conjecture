module

public import Bost.LocallyCompact.CosetConnectionLabels

@[expose] public section

noncomputable section
open Set Filter Function
open scoped Topology ContDiff

namespace Bost.LocallyCompact

open Bost.An

theorem exists_finite_labels_of_fixedJumps {T X : Type*} (b : T → ℤ → X) (s : Finset ℤ)
    (hb : ∀ t i, b t i ≠ b t (i+1) → i ∈ s) :
    ∃ S : Finset ℤ, ∀ i : ℤ, ∃ j ∈ S, ∀ t, b t i = b t j := by
  let U := insert (0:ℤ) s
  have hU : U.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let a := U.min' hU
  let z := U.max' hU+1
  have haz : a ≤ z := (Finset.min'_le _ _ (Finset.max'_mem _ _)).trans (by dsimp [z]; omega)
  have hleft (i : ℤ) (hi : i ≤ a) : ∀ t, b t i = b t a := by
    induction i, hi using Int.leInductionDown with
    | base => exact fun _ => rfl
    | pred k hk ih =>
      intro t
      have hn : k-1 ∉ s := by
        intro hm
        have hle : a ≤ k-1 := Finset.min'_le _ _ (Finset.mem_insert_of_mem hm)
        omega
      have he := not_ne_iff.mp (mt (hb t (k-1)) hn)
      rw [sub_add_cancel] at he
      exact he.trans (ih t)
  have hright (i : ℤ) (hi : z ≤ i) : ∀ t, b t i = b t z := by
    induction i, hi using Int.leInduction with
    | base => exact fun _ => rfl
    | succ k hk ih =>
      intro t
      have hn : k ∉ s := by
        intro hm
        have hle : k ≤ U.max' hU := Finset.le_max' _ _ (Finset.mem_insert_of_mem hm)
        dsimp [z] at hk
        omega
      exact (not_ne_iff.mp (mt (hb t k) hn)).symm.trans (ih t)
  refine ⟨Finset.Icc a z,fun i => ?_⟩
  by_cases ha : i ≤ a
  · exact ⟨a,Finset.mem_Icc.mpr ⟨le_rfl,haz⟩,hleft i ha⟩
  by_cases hz : z ≤ i
  · exact ⟨z,Finset.mem_Icc.mpr ⟨haz,le_rfl⟩,hright i hz⟩
  exact ⟨i,Finset.mem_Icc.mpr ⟨le_of_not_ge ha,le_of_not_ge hz⟩,fun _ => rfl⟩

theorem eventuallyEq_labels_of_fixedJumps {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [DiscreteTopology X] (b : T → ℤ → X) (s : Finset ℤ)
    (hb : ∀ t i, b t i ≠ b t (i+1) → i ∈ s)
    (hc : ∀ i, Continuous fun t => b t i) (t₀ : T) :
    ∀ᶠ t in 𝓝 t₀, ∀ i, b t i = b t₀ i := by
  obtain ⟨S,hS⟩ := exists_finite_labels_of_fixedJumps b s hb
  have he (i : S) : ∀ᶠ t in 𝓝 t₀, b t i.val = b t₀ i.val :=
    (hc i.val).continuousAt.eventually ((isOpen_discrete ({b t₀ i.val} : Set X)).mem_nhds (mem_singleton _))
  filter_upwards [eventually_all.mpr he] with t ht i
  obtain ⟨j,hj,hij⟩ := hS i
  exact (hij t).trans ((ht ⟨j,hj⟩).trans (hij t₀).symm)

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [DiscreteTopology X]
  [MulAction G X] [ContinuousSMul G X] {T : Type*} [TopologicalSpace T]

theorem continuous_cosetTransport_on_fixedJumps {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o)
    (b : T → ℤ → G) (v : T → ℤ → ℝ) (s : Finset ℤ)
    (hb : ∀ t i, b t i ≠ b t (i+1) → i ∈ s)
    (hc : ∀ i, Continuous fun t => b t i) (hv : ∀ i, Continuous fun t => v t i)
    (i j : ℤ) :
    Continuous fun t => C.z (b t) i j (v t) := by
  have ht (t : T) : Tame (b t) := s.finite_toSet.subset fun i hi => hb t i hi
  rw [continuous_iff_continuousAt]
  intro t₀
  have he := eventuallyEq_labels_of_fixedJumps (fun t l => b t l • o) s
    (fun t l h => hb t l (fun h' => h (congrArg (· • o) h'))) (fun l => (hc l).smul continuous_const) t₀
  have eqZ : (fun t => C.z (b t) i j (v t)) =ᶠ[𝓝 t₀] fun t => C.z (b t₀) i j (v t) := by
    filter_upwards [he] with t he
    unfold Conn.z
    rw [hC.logZ (ht t) (ht t₀) he]
  let S := insert i (insert j (ht t₀).toFinset)
  let v' (u : T) (k : S) := v u k.val
  have hc₀ : Continuous v' := continuous_pi fun k => hv k.val
  have hc' := (((C.cd_z (ht t₀) i j) S (v t₀)).continuous).comp hc₀
  have he' (t : T) : C.z (b t₀) i j (updateFinset (v t₀) S (v' t)) = C.z (b t₀) i j (v t) := by
    have hsame (l : ℤ) (hl : l ∈ S) : updateFinset (v t₀) S (v' t) l = v t l := by
      simp only [updateFinset,hl,dite_true,v']
    have ha (r : ℝ) (l : ℤ) := C.irrel (updateFinset (v t₀) S (v' t)) (v t) (b t₀) r l
      (fun k hk => hsame k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((ht t₀).mem_toFinset.mpr hk))))
    simp only [Conn.z,Conn.logZ,Conn.theta,hsame i (by simp [S]),hsame j (by simp [S]),ha]
  have hc' : Continuous fun t => C.z (b t₀) i j (v t) :=
    hc'.congr he'
  exact hc'.continuousAt.congr eqZ.symm

theorem continuous_cosetEndpoint_on_fixedJumps {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o)
    (b : T → ℤ → G) (v : T → ℤ → ℝ) (s : Finset ℤ)
    (hb : ∀ t i, b t i ≠ b t (i+1) → i ∈ s)
    (hc : ∀ i, Continuous fun t => b t i) (hv : ∀ i, Continuous fun t => v t i)
    (i j : ℤ) :
    Continuous fun t => C.endpoint (b t) (v t) i j := by
  have ht (t : T) : Tame (b t) := s.finite_toSet.subset fun i hi => hb t i hi
  rw [continuous_iff_continuousAt]
  intro t₀
  have he := eventuallyEq_labels_of_fixedJumps (fun t l => b t l • o) s
    (fun t l h => hb t l (fun h' => h (congrArg (· • o) h'))) (fun l => (hc l).smul continuous_const) t₀
  have eqE : (fun t => C.endpoint (b t) (v t) i j) =ᶠ[𝓝 t₀] fun t => C.endpoint (b t₀) (v t) i j := by
    filter_upwards [he] with t h
    simp only [Conn.endpoint,hC (b t) (b t₀) (ht t) (ht t₀) h,hC.theta (ht t) (ht t₀) h]
  let S := insert i (ht t₀).toFinset
  let v' (u : T) (k : S) := v u k.val
  have hc₀ : Continuous v' := continuous_pi fun k => hv k.val
  have hc' := (((C.cd_endpoint (ht t₀) i j) S (v t₀)).continuous).comp hc₀
  have he' (t : T) :
      C.endpoint (b t₀) (updateFinset (v t₀) S (v' t)) i j = C.endpoint (b t₀) (v t) i j := by
    have hsame (l : ℤ) (hl : l ∈ S) : updateFinset (v t₀) S (v' t) l = v t l := by
      simp only [updateFinset,hl,dite_true,v']
    have ha (r : ℝ) (l : ℤ) := C.irrel (updateFinset (v t₀) S (v' t)) (v t) (b t₀) r l
      (fun k hk => hsame k (Finset.mem_insert_of_mem ((ht t₀).mem_toFinset.mpr hk)))
    simp only [Conn.endpoint,Conn.theta,hsame i (by simp [S]),ha]
  have hc' : Continuous fun t => C.endpoint (b t₀) (v t) i j := hc'.congr he'
  exact hc'.continuousAt.congr eqE.symm

end Bost.LocallyCompact
