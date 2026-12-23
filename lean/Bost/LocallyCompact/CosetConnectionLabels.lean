module

public import Bost.LocallyCompact.CosetParallelTransport

@[expose] public section

noncomputable section
open Set MeasureTheory Function
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X L : Type*} [Group G] [MulAction G X] [MulAction G L]

def _root_.Bost.An.Conn.RespectsCosetLabels (C : Conn G) (o : X) : Prop :=
  ∀ (b b' : ℤ → G), Tame b → Tame b' → (∀ i, b i • o = b' i • o) →
    ∀ v s i, C.a v b s i = C.a v b' s i

private theorem cosetLayerCoefficient_congr_labels (F : CosetSpatialField G X L) (o : X)
    (K : L → L → ℝ) (kernel : ℝ × ℝ → ℝ) (E : ℝ → ℝ) (v : ℤ → ℝ)
    {b b' : ℤ → G} (hb : Tame b) (hb' : Tame b') (h : ∀ i, b i • o = b' i • o) (s : ℝ) (i : ℤ) :
    cosetLayerCoefficient (F.pullback o) K kernel E v b s i =
      cosetLayerCoefficient (F.pullback o) K kernel E v b' s i := by
  have he : (fun i : ℤ => b i • o) = fun i => b' i • o := funext h
  have hY (t : ℝ) : (F.pullback o).Y (avg E v b t) = (F.pullback o).Y (avg E v b' t) := by
    change F.field ((avg E v b t).mapDomain (· • o)) = F.field ((avg E v b' t).mapDomain (· • o))
    rw [mapDomain_avg (· • o) hb,mapDomain_avg (· • o) hb']
    exact congrArg (fun a => F.field (avg E v a t)) he
  have hdY (t : ℝ) : dY (F.pullback o) E v b i t = dY (F.pullback o) E v b' i t := by
    funext j
    rw [CosetSpatialField.pullback_dY F o hb E v i t j, CosetSpatialField.pullback_dY F o hb' E v i t j,he]
  simp_rw [cosetLayerCoefficient,layF,hY,hdY]

theorem sampledLayerConnection_respectsCosetLabels (F : CosetSpatialField G X L) (o : X)
    (K : L → L → ℝ) (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) {a : ℝ} (hE : Dist E a) (ha : a < 1/8) :
    Conn.RespectsCosetLabels (sampledLayerConnection (F.pullback o) K hKg hd ds hds hsize E hs hE ha) o := by
  intro b b' hb hb' h v s i
  simpa only [sampledLayerConnection,cosetLayerConnection,ite_eq_left hb,ite_eq_left hb']
    using cosetLayerCoefficient_congr_labels F o K (sampledTimeWeight d (timeCentreChain (-1/2) ds))
      E v hb hb' h s i

theorem _root_.Bost.An.Conn.RespectsCosetLabels.weighted {J : Type*} [Fintype J] {C : J → Conn G} (w : J → ℝ)
    {o : X} (hC : ∀ j, Conn.RespectsCosetLabels (C j) o) :
    Conn.RespectsCosetLabels (Conn.weighted C w) o := by
  intro b b' hb hb' h v s i
  exact Finset.sum_congr rfl (fun j _ => congrArg (w j*·) (hC j b b' hb hb' h v s i))

theorem _root_.Bost.An.Conn.RespectsCosetLabels.theta {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o)
    {b b' : ℤ → G} (hb : Tame b) (hb' : Tame b') (h : ∀ i, b i • o = b' i • o)
    (v : ℤ → ℝ) (s : ℝ) : C.theta v b s = C.theta v b' s := by
  unfold Conn.theta
  exact congrArg Neg.neg (finsum_congr (fun i => hC b b' hb hb' h v s i))

theorem _root_.Bost.An.Conn.RespectsCosetLabels.curvature {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o)
    {b b' : ℤ → G} (hb : Tame b) (hb' : Tame b') (h : ∀ i, b i • o = b' i • o)
    (v : ℤ → ℝ) (s : ℝ) (i j : ℤ) : C.M v b s i j = C.M v b' s i j := by
  unfold Conn.M
  have he (k : ℤ) : (fun v => C.a v b s k) = fun v => C.a v b' s k :=
    funext fun v => hC b b' hb hb' h v s k
  rw [he i,he j]

theorem _root_.Bost.An.Conn.RespectsCosetLabels.beta {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o)
    {b b' : ℤ → G} (hb : Tame b) (hb' : Tame b') (h : ∀ i, b i • o = b' i • o)
    (v : ℤ → ℝ) (s : ℝ) (j : ℤ) : C.beta v b s j = C.beta v b' s j := by
  unfold Conn.beta
  exact congrArg Neg.neg (finsum_congr (fun i => hC.curvature hb hb' h v s i j))

theorem _root_.Bost.An.Conn.RespectsCosetLabels.logZ {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o)
    {b b' : ℤ → G} (hb : Tame b) (hb' : Tame b') (h : ∀ i, b i • o = b' i • o)
    (v : ℤ → ℝ) (i j : ℤ) : C.logZ b i j v = C.logZ b' i j v := by
  exact congrArg (fun f : ℝ → ℝ => ∫ s in v i..v j, f s) (funext (hC.theta hb hb' h v))

end Bost.LocallyCompact
