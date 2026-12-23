module

public import Bost.KTheory.Suspension

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic Bost.KTheory GenLoop
open Bost.Period (changeAxes)

namespace Bost.Graph

section Proj

variable {𝕜 : Type} [RCLike 𝕜] {A D R : Type*} [NormedRing A] [NormedRing D] [NormedRing R]
  [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D] [NormedAlgebra 𝕜 R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem onProj_comp (g : D →A[𝕜] R) (f : A →A[𝕜] D) (p : Proj A ι) :
    onProj (g.comp f) p = onProj g (onProj f p) := rfl

end Proj

variable {𝕜 : Type} [RCLike 𝕜] {E QE F QF : Type*} [NormedRing E] [NormedRing QE] [NormedRing F]
  [NormedRing QF] [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 QE] [NormedAlgebra 𝕜 F] [NormedAlgebra 𝕜 QF]

structure Evaluation (qE : E →A[𝕜] QE) (qF : F →A[𝕜] QF) (Y : Type) [Fintype Y] where
  ev : (Y → I) → E →A[𝕜] F
  cont : Continuous fun z : (Y → I) × E => ev z.1 z.2
  quot : ∀ y, ∃ φ : QE →A[𝕜] QF, qF.comp (ev y) = φ.comp qE
  bdry : ∀ y ∈ Cube.boundary Y, ∃ ψ : QE →A[𝕜] F, ev y = ψ.comp qE

namespace Evaluation

variable {qE : E →A[𝕜] QE} {qF : F →A[𝕜] QF} {Y : Type} [Fintype Y] (V : Evaluation qE qF Y)
  {ι : Type} [Fintype ι] [DecidableEq ι] {N : Type}

theorem continuous_evProj :
    Continuous fun z : (Y → I) × Proj E ι => onProj (V.ev z.1) z.2 := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro a b
  exact V.cont.comp (continuous_fst.prodMk ((continuous_subtype_val.matrix_elem a b).comp
    continuous_snd))

def evMap : C((Y → I) × Proj E ι, Proj F ι) := ⟨_, V.continuous_evProj⟩

def cube (p : Cubes E ι N) (hp : IsNormalized qE p) : Cubes F ι (Y ⊕ N) where
  val := V.evMap.comp ⟨fun z => (fun i => z (.inl i), p (fun i => z (.inr i))),
    (continuous_pi fun i => continuous_apply _).prodMk
      (p.val.continuous.comp (continuous_pi fun i => continuous_apply _))⟩
  property := by
    rintro z ⟨i, hi⟩
    change onProj (V.ev fun k => z (.inl k)) (p fun k => z (.inr k)) = _
    cases i with
    | inl i =>
      obtain ⟨ψ, hψ⟩ := V.bdry (fun k => z (.inl k)) ⟨i, hi⟩
      rw [hψ, onProj_comp, hp, onProj_ref]
    | inr i =>
      have hpx : p (fun k => z (.inr k)) = reference E ι := p.property _ ⟨i, hi⟩
      rw [hpx, onProj_ref]

theorem cube_apply (p : Cubes E ι N) (hp : IsNormalized qE p) (z : Y ⊕ N → I) :
    (V.cube p hp) z = onProj (V.ev fun i => z (.inl i)) (p fun i => z (.inr i)) := rfl

theorem cube_normalized (p : Cubes E ι N) (hp : IsNormalized qE p) :
    IsNormalized qF (V.cube p hp) := by
  intro z
  obtain ⟨φ, hφ⟩ := V.quot (fun i => z (.inl i))
  rw [cube_apply, ← onProj_comp, hφ, onProj_comp, hp, onProj_ref]

theorem cube_const : V.cube (GenLoop.const : Cubes E ι N) (fun _ => onProj_ref _) =
    GenLoop.const :=
  GenLoop.ext _ _ fun _ => onProj_ref _

theorem cube_hom {p p' : Cubes E ι N} (hp : IsNormalized qE p) (hp' : IsNormalized qE p')
    (H : I × (N → I) → Proj E ι) (hc : Continuous H)
    (hn : ∀ z, onProj qE (H z) = reference QE ι)
    (h0 : ∀ x, H (0, x) = p x) (h1 : ∀ x, H (1, x) = p' x)
    (hb : ∀ t x, x ∈ Cube.boundary N → H (t, x) = reference E ι) :
    GenLoop.Homotopic (V.cube p hp) (V.cube p' hp') := by
  have h₁ : Continuous (fun z : I × (Y ⊕ N → I) => fun i : Y => z.2 (.inl i)) :=
    continuous_pi fun i => (continuous_apply _).comp continuous_snd
  have h₂ : Continuous (fun z : I × (Y ⊕ N → I) => fun i : N => z.2 (.inr i)) :=
    continuous_pi fun i => (continuous_apply _).comp continuous_snd
  refine post_hom (fun z => onProj (V.ev fun i => z.2 (.inl i)) (H (z.1, fun i => z.2 (.inr i))))
    (V.continuous_evProj.comp (h₁.prodMk (hc.comp (continuous_fst.prodMk h₂)))) ?_ ?_ ?_
  · intro x
    exact congrArg (fun r => onProj (V.ev fun i => x (.inl i)) r) (h0 _)
  · intro x
    exact congrArg (fun r => onProj (V.ev fun i => x (.inl i)) r) (h1 _)
  · rintro t z ⟨i, hi⟩
    cases i with
    | inl i =>
      obtain ⟨ψ, hψ⟩ := V.bdry (fun k => z (.inl k)) ⟨i, hi⟩
      rw [hψ, onProj_comp, hn, onProj_ref]
    | inr i =>
      have hz : (fun k : N => z (.inr k)) ∈ Cube.boundary N := ⟨i, hi⟩
      change onProj (V.ev _) _ = _
      rw [hb t _ hz, onProj_ref]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
omit [NeZero (BottData.c 𝕜)] in
theorem cube_place {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (e : ι ⊕ α ≃ κ) (p : Cubes E ι N) (hp : IsNormalized qE p) :
    V.cube (Cubes.place e p) (normalized_place _ e hp) = Cubes.place e (V.cube p hp) := by
  apply GenLoop.ext
  intro z
  rw [cube_apply]
  change onProj (V.ev _) (relabel e (blockSum (p (fun i => z (.inr i))) (reference E α))) =
    relabel e (blockSum ((V.cube p hp) z) (reference F α))
  rw [onRelabel, onBlockSum, onProj_ref, cube_apply]

omit [NeZero (BottData.d 𝕜)] in
omit [NeZero (BottData.c 𝕜)] in
theorem cube_susp (p : Cubes E ι N) (hp : IsNormalized qE p) :
    V.cube (Cubes.susp (𝕜 := 𝕜) p) (normalized_susp _ hp) =
      changeAxes (Equiv.sumAssoc Y N (B 𝕜)) (Cubes.susp (𝕜 := 𝕜) (V.cube p hp)) := by
  apply GenLoop.ext
  intro z
  rw [cube_apply]
  change onProj (V.ev _) (bott (expand 1 (fun i : B 𝕜 => z (.inr (.inr i))))
      (p (fun i => z (.inr (.inl i))))) =
    bott (expand 1 (fun i : B 𝕜 => z (.inr (.inr i))))
      (V.cube p hp (fun i => z (Equiv.sumAssoc Y N (B 𝕜) (.inl i))))
  rw [onBott, cube_apply]
  rfl

end Evaluation

section Axes

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {Y : Type} {n : ℕ} (eY : Y ≃ Fin n) {j : ℤ}

def shiftY {m m' : ℕ} (h : n + axisSize 𝕜 j m = axisSize 𝕜 j m') : Y ⊕ axis 𝕜 j m ≃ axis 𝕜 j m' :=
  (Equiv.sumCongr eY (Equiv.refl _)).trans (shiftAxes n h)

theorem shiftY_next {m m' : ℕ} (h : n + axisSize 𝕜 j m = axisSize 𝕜 j m')
    (h' : n + axisSize 𝕜 j (m + 1) = axisSize 𝕜 j (m' + 1)) :
    (Equiv.sumAssoc Y (axis 𝕜 j m) (B 𝕜)).trans (shiftY eY h') =
      Equiv.sumCongr (shiftY eY h) (Equiv.refl (B 𝕜)) := by
  apply Equiv.ext
  rintro ((y | x) | v)
  · exact DFunLike.congr_fun (shiftAxes_next n h h') (Sum.inl (Sum.inl (eY y)))
  · exact DFunLike.congr_fun (shiftAxes_next n h h') (Sum.inl (Sum.inr x))
  · exact DFunLike.congr_fun (shiftAxes_next n h h') (Sum.inr v)

theorem stage_size {t : ℕ} (hn : n = bdim 𝕜 * t) (m : ℕ) :
    n + axisSize 𝕜 j (m + 1) = axisSize 𝕜 j (m + t + 1) := by
  rw [show m + t + 1 = m + 1 + t by omega, axisSize_add (m + 1) t, hn]
  omega

end Axes

section Transfer

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {qE : E →A[𝕜] QE} {qF : F →A[𝕜] QF} {Y : Type} [Fintype Y] (V : Evaluation qE qF Y)
  (s : QE →A[𝕜] E) (hs : qE.comp s = ContinuousAlgHom.id 𝕜 QE) {n t : ℕ} (eY : Y ≃ Fin n)
  (hn : n = bdim 𝕜 * t) (j : ℤ)

theorem stage_succ {m b t : ℕ} (h : b = m + t) : b + 1 = m + 1 + t := by omega

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
include hn in
theorem stage_eq {m b : ℕ} (h : b = m + t) :
    n + axisSize 𝕜 j (m + 1) = axisSize 𝕜 j (b + 1) := by
  subst h
  exact stage_size hn m

def transfer : CubeTransfer qE qF j j where
  sec := s
  sec_spec := hs
  S m b := b = m + t
  start := 0
  succ h := stage_succ h
  unique h h' := h.trans h'.symm
  exists_stage := fun {m} _ => ⟨m + t, rfl⟩
  T h := fun p hp => changeAxes (shiftY eY (stage_eq hn j h)) (V.cube p hp)
  normalized h := fun p hp => normalized_changeAxes _ _ (V.cube_normalized p hp)
  place h := fun e p hp => homotopic_of_eq (by
    change changeAxes _ (V.cube (Cubes.place e p) _) = _
    rw [V.cube_place e p hp]
    rfl)
  susp h := fun p hp => homotopic_of_eq (by
    change changeAxes (shiftY eY (stage_eq hn j (stage_succ h)))
      (V.cube (Cubes.susp (𝕜 := 𝕜) p) (normalized_susp _ hp)) =
      Cubes.susp (changeAxes (shiftY eY (stage_eq hn j h)) (V.cube p hp))
    exact ((congrArg (changeAxes (shiftY eY (stage_eq hn j (stage_succ h)))) (V.cube_susp p hp)).trans
      (changeAxes_trans _ _ _)).trans
      ((congrArg (fun e => changeAxes e (Cubes.susp (𝕜 := 𝕜) (V.cube p hp)))
        (shiftY_next eY (stage_eq hn j h) (stage_eq hn j (stage_succ h)))).trans
          (changeAxes_susp _ _)))
  hom h := fun hp hp' H hc hn' h0 h1 hb =>
    Bost.Period.preservesHomotopy _ (V.cube_hom hp hp' H hc hn' h0 h1 hb)

include s hs in
theorem transfer_zero (hsub : Subsingleton (RelativeK qE j)) {m : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p) :
    classAt (m + t) (changeAxes (shiftY eY (stage_eq hn j rfl)) (V.cube p hp)) = 0 := by
  have hmem : classAt m p ∈ RelativeK qE j := by
    rw [AddMonoidHom.mem_ker, map_classAt, onCubes_eq_const_of_normalized qE hp, classAt_const]
  have hx : (⟨classAt m p, hmem⟩ : RelativeK qE j) = 0 := Subsingleton.elim _ _
  have hS : (transfer V s hs eY hn j).S m (m + t) := rfl
  have e₁ := (transfer V s hs eY hn j).map_eq ⟨classAt m p, hmem⟩ (Nat.zero_le m) hS p hp rfl
  have e₀ := (transfer V s hs eY hn j).map_eq ⟨classAt m p, hmem⟩ (Nat.zero_le m) hS
    (GenLoop.const : Cubes E ι (axis 𝕜 j (m + 1))) (fun _ => onProj_ref _)
    ((classAt_const m).trans (congrArg Subtype.val hx).symm)
  have hc : changeAxes (shiftY eY (stage_eq hn j rfl))
      (V.cube (GenLoop.const : Cubes E ι (axis 𝕜 j (m + 1))) (fun _ => onProj_ref _)) =
      GenLoop.const := by
    rw [V.cube_const]
    exact GenLoop.ext _ _ fun _ => rfl
  have e₂ : classAt (m + t) ((transfer V s hs eY hn j).T hS
      (GenLoop.const : Cubes E ι (axis 𝕜 j (m + 1))) (fun _ => onProj_ref _)) = 0 := by
    change classAt (m + t) (changeAxes (shiftY eY (stage_eq hn j rfl))
      (V.cube (GenLoop.const : Cubes E ι (axis 𝕜 j (m + 1))) (fun _ => onProj_ref _))) = 0
    rw [hc, classAt_const]
  exact e₁.symm.trans (e₀.trans e₂)

end Transfer

end Bost.Graph
