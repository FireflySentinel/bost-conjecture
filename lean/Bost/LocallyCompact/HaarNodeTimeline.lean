module

public import Bost.LocallyCompact.HaarNodeWord
public import Bost.LocallyCompact.HaarFrameProjection
public import Bost.LocallyCompact.HaarPathKernel
public import Bost.An.Ops.CausalKernel

@[expose] public section

noncomputable section
open MeasureTheory Bost.An.Ops
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

variable {G : Type} [Group G]

def nodeWord : (m : ℕ) → Node G → (Fin m → HaarLabel G) → (Fin m → ℝ) → Node G
  | 0,x,_,_ => x
  | m+1,x,u,t => nodeWord m (x.advance (nextFrame x.c (u 0)) (t 0)) (Fin.tail u) (Fin.tail t)

theorem advance_lastTime (x : Node G) (h : G) {r : ℝ} (hr : x.v x.l < r) :
    (x.advance h r).v (x.advance h r).l = r := by
  rw [Node.advance,dite_eq_left hr]
  change x.times r (x.l+1) = r
  rw [Node.times,ite_eq_right (by omega : ¬ x.l+1 ≤ x.l),
    show x.l+1-x.l-1 = (0:ℤ) by omega,Int.cast_zero,add_zero]

private theorem listGroups_tail {m : ℕ} (u : Fin (m+1) → HaarLabel G) :
    (List.ofFn u).map HaarLabel.groupValue =
      HaarLabel.groupValue (u 0) :: (List.ofFn (Fin.tail u)).map HaarLabel.groupValue := by
  rw [List.ofFn_succ,List.map_cons]
  rfl

theorem nodeWord_geometry {m : ℕ} (x : Node G) (u : Fin m → HaarLabel G) (t : Fin m → ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, x.v x.l < t i) :
    let y := nodeWord m x u t
    x.Prefix y ∧ y.l = x.l+m ∧
      (∀ i : Fin m, y.v (x.l+i.val+1) = t i) ∧
      (∀ i : Fin m, y.b (x.l+i.val+1) = x.c*((((List.ofFn u).map HaarLabel.groupValue).take (i.val+1)).prod)) ∧
      y.c = x.c*((List.ofFn u).map HaarLabel.groupValue).prod := by
  induction m generalizing x with
  | zero =>
    exact ⟨⟨le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩,by simp [nodeWord],Fin.elim0,Fin.elim0,
      by simp [nodeWord,List.ofFn_zero]⟩
  | succ m ih =>
    let z := x.advance (nextFrame x.c (u 0)) (t 0)
    let y := nodeWord m z (Fin.tail u) (Fin.tail t)
    obtain ⟨hl,hc,hb,_⟩ := x.advanced (nextFrame x.c (u 0)) (h₀ 0)
    have hv : z.v z.l = t 0 := advance_lastTime _ _ (h₀ 0)
    have hz : z.l = x.l+1 := hl
    have htail : StrictMono (Fin.tail t) := fun i j hij => ht (show i.succ < j.succ from hij)
    have htail₀ (i : Fin m) : z.v z.l < Fin.tail t i := by
      rw [hv]
      exact ht (Fin.succ_pos i)
    obtain ⟨hp,hy,hty,hby,hcy⟩ := ih z (Fin.tail u) (Fin.tail t) htail htail₀
    change x.Prefix y ∧ y.l = x.l+(m+1:ℕ) ∧ _ ∧ _ ∧ _
    refine ⟨(Node.prefix_advance _ (h₀ 0)).trans hp,by omega,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change y.v (x.l+0+1) = t 0
        rw [add_zero,← hz,hp.cuts _ le_rfl,hv]
      · have hi : x.l+((j.succ.val:ℕ):ℤ)+1 = z.l+j.val+1 := by simp only [Fin.val_succ,Nat.cast_succ]; omega
        rw [hi]
        exact hty j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change y.b (x.l+0+1) = x.c*((((List.ofFn u).map HaarLabel.groupValue).take 1).prod)
        rw [add_zero,← hz,hp.labels _ le_rfl,hz,hb,listGroups_tail]
        simp [nextFrame]
      · have hi : x.l+((j.succ.val:ℕ):ℤ)+1 = z.l+j.val+1 := by simp only [Fin.val_succ,Nat.cast_succ]; omega
        rw [hi,hby j,hc,listGroups_tail]
        simp only [Fin.val_succ,List.take_succ_cons,List.prod_cons,nextFrame,mul_assoc]
    · rw [hcy,hc,listGroups_tail,List.prod_cons,nextFrame,mul_assoc]

theorem listGroups_init {m : ℕ} (u : Fin (m+1) → HaarLabel G) :
    (List.ofFn u).map HaarLabel.groupValue = (List.ofFn (Fin.init u)).map HaarLabel.groupValue ++
      [HaarLabel.groupValue (u (Fin.last m))] := by
  have he : u = Fin.append (Fin.init u) (fun _ : Fin 1 => u (Fin.last m)) := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i =>
      rw [Fin.append_right,Subsingleton.elim i (0:Fin 1)]
      rfl
  nth_rw 1 [he]
  simp only [List.ofFn_fin_append,List.map_append,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil]

theorem nodeWord_kernelCoordinates {m : ℕ} (x : Node G) (hx : x.l = 0) (hc : x.c = 1)
    (hv : x.v 0 = 0) (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ) (T : ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m T) :
    let y := nodeWord m x (Fin.init u) t
    ∀ i ≤ (m:ℤ), y.b i = kernelLabels x.chart u i ∧ y.v i = kernelTimes x.v (durationMap t) i := by
  let y := nodeWord m x (Fin.init u) t
  obtain ⟨hp,_,hty,hby,_⟩ := nodeWord_geometry x (Fin.init u) t ht (by simpa only [hx,hv] using h₀)
  intro i hi
  by_cases hi₀ : i ≤ 0
  · have hil : i ≤ x.l := hx ▸ hi₀
    rw [hp.labels i hil,hp.cuts i hil]
    simp only [kernelLabels,Bost.An.Rows.extendB,ite_eq_left hi₀,Node.chart,History.atCut,
      min_eq_left hi₀,hx,add_zero,kernelTimes,Bost.An.Rows.extendT,hv,sub_zero,and_self]
  · let k : Fin m := ⟨(i-1).toNat,by omega⟩
    have hik : i = (k.val:ℤ)+1 := by dsimp [k]; omega
    have hlabel : Fin.cons (HaarLabel.groupValue (u 0)) (fun j : Fin m => HaarLabel.groupValue (u j.succ)) =
        fun j => HaarLabel.groupValue (u j) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    constructor
    · rw [show i = x.l+k.val+1 by omega,hby k,hc,one_mul]
      rw [kernelLabels,Bost.An.Rows.extendB,ite_eq_right (by omega : ¬ x.l+k.val+1 ≤ 0),hlabel,Bost.An.Rows.walk,
        ← List.map_ofFn,listGroups_init,List.take_append_of_le_length]
      · congr 2
        simp [hx]
      · simp [hx]; omega
    · rw [show i = x.l+k.val+1 by omega,hty k]
      have he : x.l+(k.val:ℤ)+1 = Bost.An.Rows.pos k := by simp [hx,Bost.An.Rows.pos]
      rw [he,kernelTimes,Bost.An.Rows.extendT,ite_eq_right (by unfold Bost.An.Rows.pos; omega),
        ite_eq_left (by unfold Bost.An.Rows.pos; omega),Bost.An.Rows.time_pos]
      exact (durationCumulative_durationMap hT k).symm

theorem nodeWord_terminalTimes {m : ℕ} (x : Node G) (hx : x.l = 0) (hc : x.c = 1)
    (hv : x.v 0 = 0) (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ) (T : ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m T) :
    let y := nodeWord m x (Fin.init u) t
    y.l = (m:ℤ) ∧ y.v 0 = 0 ∧ y.v m = ∑ j, (durationMap t j:ℝ) := by
  intro y
  have hgeom := nodeWord_geometry x (Fin.init u) t ht (by simpa only [hx,hv] using h₀)
  have hcoord := nodeWord_kernelCoordinates x hx hc hv u t T ht h₀ hT
  refine ⟨by simpa only [hx,zero_add] using hgeom.2.1,(hgeom.1.cuts 0 hx.ge).trans hv,?_⟩
  rw [(hcoord m le_rfl).2]
  have h := kernelTimes_length x.v (durationMap t)
  have hz : kernelTimes x.v (durationMap t) 0 = 0 := by simp [kernelTimes,Bost.An.Rows.extendT]
  simpa only [Bost.An.Kernel.len,zero_add,hz,sub_zero] using h

theorem nodeWord_sameCuts {m : ℕ} (C : Bost.An.Conn G) (x : Node G)
    (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0) (u : Fin (m+1) → HaarLabel G)
    (t : Fin m → ℝ) (T : ℝ) (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m T) :
    let y := nodeWord m x (Fin.init u) t
    SameCuts C m y.b (kernelLabels x.chart u) y.v (kernelTimes x.v (durationMap t)) := by
  let y := nodeWord m x (Fin.init u) t
  have h := nodeWord_kernelCoordinates x hx hc hv u t T ht h₀ hT
  have htail (i : ℤ) (hi : (m:ℤ) < i) : kernelLabels x.chart u i = kernelLabels x.chart u (i+1) :=
    Bost.An.Rows.extendB_tail hi
  exact sameCuts C y.cuts y.tame (tame_kernelLabels x.chart u)
    (fun i hi => (h i hi).1) (fun i hi => (h i hi).2) htail

theorem nodeWord_residualAgreement {m : ℕ} (C : Bost.An.Conn G) (x : Node G)
    (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0) (u : Fin (m+1) → HaarLabel G)
    (t : Fin m → ℝ) (T : ℝ) (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m T) :
    let y := nodeWord m x (Fin.init u) t
    C.z y.b 0 m y.v = C.z (kernelLabels x.chart u) 0 m (kernelTimes x.v (durationMap t)) ∧
    Bost.An.Kernel.R C y.b y.v m 0 = residualWordForm .even C x.chart x.v u (durationMap t) ∧
    Bost.An.Kernel.S C y.b y.v m 0 = residualWordForm .odd C x.chart x.v u (durationMap t) := by
  let y := nodeWord m x (Fin.init u) t
  have hcuts := nodeWord_sameCuts C x hx hc hv u t T ht h₀ hT
  have hlog := hcuts.toAgreementD.toAgreement.logZ 0 m le_rfl (by positivity) le_rfl
  exact ⟨congrArg Real.exp hlog,
    hcuts.toAgreementD.R_eq y.tame (tame_kernelLabels x.chart u) m le_rfl (by simp),
    hcuts.S_eq y.tame (tame_kernelLabels x.chart u) m le_rfl (by simp)⟩

theorem nodeWord_kernelEndpoint {m : ℕ} (C : Bost.An.Conn G) (x : Node G)
    (hTail : x.Tail) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ) (T : ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m T) (i : ℤ) :
    C.endpoint (kernelLabels x.chart u) (kernelTimes x.v (durationMap t)) 0 i =
      C.endpoint x.b x.v 0 i := by
  let y := nodeWord m x (Fin.init u) t
  have h := nodeWord_sameCuts C x hx hc hv u t T ht h₀ hT
  have hp : x.Prefix y := (nodeWord_geometry x (Fin.init u) t ht (by simpa only [hx,hv] using h₀)).1
  have hTail' (j : ℤ) (hj : (0:ℤ) < j) : x.b j = x.b (j+1) := by
    rw [hTail j (by omega),hTail (j+1) (by omega)]
  have he := agreement C (m := 0) y.cuts y.tame x.tame
    (fun j hj => hp.labels j (by omega)) (fun j hj => hp.cuts j (by omega)) hTail'
  have hh := congrArg (fun a : Bost.An.Gr ℝ => a {i})
    ((h.toAgreementD.toAgreement.form 0 le_rfl (by positivity)).symm.trans (he.form 0 le_rfl le_rfl))
  simpa only [Bost.An.Conn.form,Bost.An.Gr.oneForm_singleton] using hh

variable {A : Type*} [MeasurableSpace G] [NormedRing A] [NormedAlgebra ℝ A]

theorem nodeWord_reach (μ : Measure (HaarLabel G)) (W : G → HaarLabel G → A →L[ℝ] A)
    {m : ℕ} (x : Node G) (u : Fin m → HaarLabel G) (t : Fin m → ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, x.v x.l < t i) :
    (haarPathSpace.nodeTree μ nextFrame W).Reach m x (nodeWord m x u t) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    let z := x.advance (nextFrame x.c (u 0)) (t 0)
    refine ⟨u 0,t 0,h₀ 0,ih z (Fin.tail u) (Fin.tail t) (fun i j hij => ht (show i.succ < j.succ from hij)) ?_⟩
    intro i
    rw [show z.v z.l = t 0 from advance_lastTime _ _ (h₀ 0)]
    exact ht (Fin.succ_pos i)

end Bost.LocallyCompact.HaarWords
