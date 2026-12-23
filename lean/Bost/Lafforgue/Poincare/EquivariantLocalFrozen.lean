module

public import Bost.Lafforgue.Poincare.EquivariantParamNeighborhood
public import Bost.Lafforgue.Poincare.EquivariantGraphRank

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

structure LocalFrozenRank (z₀ : ℝ × ℝ × ℝ≥0∞) (g : Q) (ε : ℝ) where
  T : C.CompatibleGraphRank
  R : ℝ
  hR : 0 < R
  hRa : ∀ i x, R < ‖x‖ → (T.a i).2 x = 0
  hRb : ∀ i x, R < ‖x‖ → (T.b i).2 x = 0
  η : ℝ
  L : ℝ
  hη : 0 ≤ η
  hε : L*(η*L) ≤ ε
  U : Set (ℝ × ℝ × ℝ≥0∞)
  W : Set Q
  hU : U ∈ 𝓝 z₀
  hW : W ∈ 𝓝 g
  bound : ∀ z ∈ U, ∀ g' ∈ W, ∀ (_ : Fact (1 ≤ z.2.2)) (hz : C.regionA z.1 z.2.1 z.2.2),
    ‖C.weightedResidualOp hz.2.2 z.2.1 g'-(C.frozenRankOp hR (z₀.2.1-z.2.1) T.F).op (z.1+z.2.1) z.2.2 hz.2.2‖ ≤ η ∧
    ‖C.weightedResidualDefect hz.2.2 z.2.1 g'-(C.frozenRankDefect hR (z₀.2.1-z.2.1) T.F T.G).op (z.1+z.2.1) z.2.2 hz.2.2‖ ≤ η ∧
    Real.exp |z.2.1| ≤ L

theorem exists_localFrozenRank {z₀ : ℝ × ℝ × ℝ≥0∞} (hz₀ : C.regionA z₀.1 z₀.2.1 z₀.2.2)
    (g : Q) (ε : ℝ) (hε : 0 < ε) : Nonempty (C.LocalFrozenRank z₀ g ε) := by
  let s₀ := z₀.1+z₀.2.1
  let p₀ := z₀.2.2
  let α₀ := z₀.2.1
  let : Fact (1 ≤ p₀) := ⟨hz₀.2.2.1.le⟩
  have hz : C.region s₀ p₀ := hz₀.2.2
  let o := (s₀,p₀.toReal⁻¹)
  have ho : C.interpRegion o := C.region_interpRegion hz
  obtain ⟨δ,H,hδ,hH,hbox⟩ := C.exists_interpParameter_box o ho
  let K := 8*Real.exp (4*H)
  let L := Real.exp (|α₀|+1)
  let η := ε/(L*L)
  let A := η/(2*K)
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := Real.exp_pos _
  have hη : 0 < η := by dsimp [η]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hKη : K*A < η := by
    have h : K*A = η/2 := by
      dsimp [A]
      field_simp
    rw [h]
    exact half_lt_self hη
  let S := C.weightedResidualOp hz α₀ g
  let B := C.weightedResidualDefect hz α₀ g
  obtain ⟨T,hS,hB⟩ := C.compatibleGraphRank_approx (s := s₀) (p := p₀) hz S B (C.weightedResidual_graph (s := s₀) (p := p₀) hz α₀ g)
    (C.weightedResidual_compact (s := s₀) (p := p₀) hz α₀ g) (C.weightedResidualDefect_compact (s := s₀) (p := p₀) hz α₀ g) (A/2) (half_pos hA)
  let N := T.N
  let F := T.F
  let G := T.G
  let a' := T.a
  let b' := T.b
  have ha' (i : Fin N) : C.IsTestF (a' i).2 := T.ha i
  have hb' (i : Fin N) : C.IsTestF (b' i).2 := T.hb i
  obtain ⟨R',hR',hRtest⟩ := C.testFunctions_common_support (N := N) a' b' ha' hb'
  let O := fun w : ℝ × Q => (C.compatibleWeightedResidual w.1 w.2).sub (C.frozenRankOp hR' (α₀-w.1) F)
  let J := fun w : ℝ × Q => (C.compatibleWeightedDefect w.1 w.2).sub (C.frozenRankDefect hR' (α₀-w.1) F G)
  have hOc (x : ℝ × ℝ) (hx : C.interpRegion x) : ContinuousAt (fun w => (O w).normAt C x) (α₀,g) := C.frozenResidual_normAt_continuousAt hR' F hx (α₀,g)
  have hJc (x : ℝ × ℝ) (hx : C.interpRegion x) : ContinuousAt (fun w => (J w).normAt C x) (α₀,g) := C.frozenDefect_normAt_continuousAt hR' F G hx (α₀,g)
  have hOeq : (O (α₀,g)).op s₀ p₀ hz = S-F.op s₀ p₀ hz := by
    change S-(C.frozenRankOp hR' (α₀-α₀) F).op s₀ p₀ hz = _
    rw [sub_self,C.frozenRankOp_zero]
  have hJeq : (J (α₀,g)).op s₀ p₀ hz = B-G.op s₀ p₀ hz := by
    change B-(C.frozenRankDefect hR' (α₀-α₀) F G).op s₀ p₀ hz = _
    rw [sub_self,C.frozenRankDefect_zero]
  have hO₀ : (O (α₀,g)).normAt C o ≤ A/2 := by
    calc
      _ = ‖(O (α₀,g)).op s₀ p₀ hz‖ := CompatibleOperator.normAt_region C (O (α₀,g)) hz
      _ = ‖S-F.op s₀ p₀ hz‖ := congrArg norm hOeq
      _ ≤ _ := hS
  have hJ₀ : (J (α₀,g)).normAt C o ≤ A/2 := by
    calc
      _ = ‖(J (α₀,g)).op s₀ p₀ hz‖ := CompatibleOperator.normAt_region C (J (α₀,g)) hz
      _ = ‖B-G.op s₀ p₀ hz‖ := congrArg norm hJeq
      _ ≤ _ := hB
  obtain ⟨U₁,hU₁,W₁,hW₁,hN₁⟩ := CompatibleOperator.norm_nearby C O (z₀ := z₀) hz₀ g (δ := δ) (H := H) (A := A) (η := η) hδ hH hA hKη hbox hOc hO₀
  obtain ⟨U₂,hU₂,W₂,hW₂,hN₂⟩ := CompatibleOperator.norm_nearby C J (z₀ := z₀) hz₀ g (δ := δ) (H := H) (A := A) (η := η) hδ hH hA hKη hbox hJc hJ₀
  let U := U₁ ∩ U₂ ∩ {z : ℝ × ℝ × ℝ≥0∞ | |z.2.1| < |α₀|+1}
  let W := W₁ ∩ W₂
  have hU : U ∈ 𝓝 z₀ := inter_mem (inter_mem hU₁ hU₂) (continuous_snd.fst.abs.continuousAt (Iio_mem_nhds (lt_add_one _)))
  have hε' : L*(η*L) ≤ ε := le_of_eq (by dsimp [η]; field_simp )
  refine ⟨⟨T,R',hR',fun i x hx => (hRtest i x hx).1,fun i x hx => (hRtest i x hx).2,
    η,L,hη.le,hε',U,W,hU,inter_mem hW₁ hW₂,?_⟩⟩
  intro z hzU g' hg' inst hz'
  exact ⟨hN₁ z hzU.1.1 g' hg'.1 inst hz',hN₂ z hzU.1.2 g' hg'.2 inst hz',Real.exp_le_exp.2 hzU.2.le⟩


end Chart

end Bost.Lafforgue
