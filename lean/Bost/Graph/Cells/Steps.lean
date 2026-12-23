module

public import Bost.Graph.Cells.Split

@[expose] public section

noncomputable section
open scoped Classical unitInterval
open Bost.Analytic Function Set

namespace Bost.Graph.Cells

variable {Q : Type} [Fintype Q] [DecidableEq Q]

namespace Shape

def setθ (sh : Shape Q) (q : Q) (t : ℝ) : Shape Q := { sh with θ := update sh.θ q t }

def dropZ (sh : Shape Q) : Shape Q := { sh with zr := none }

def eraseZ (sh : Shape Q) (q : Q) : Shape Q := { sh with zr := sh.zr.map (·.erase q) }

omit [Fintype Q] in
theorem pinAt_proj (sh : Shape Q) {q : Q} (hp : q ∉ sh.pin) (x : Q → I) :
    (sh.pinAt q).proj x = sh.proj (update x q 1) := by
  funext q'
  by_cases e : q' = q
  · rw [e]
    simp [proj, pinAt, hp]
  · simp [proj, pinAt, e]

omit [Fintype Q] in
theorem pinAt_proj_ne (sh : Shape Q) {q q' : Q} (e : q' ≠ q) (x : Q → I) :
    (sh.pinAt q).proj x q' = sh.proj x q' := by
  simp [proj, pinAt, e]

omit [Fintype Q] in
theorem pinAt_proj_self (sh : Shape Q) (q : Q) (x : Q → I) : (sh.pinAt q).proj x q = 1 := by
  simp [proj, pinAt]

omit [Fintype Q] in
theorem pinAt_proj_update (sh : Shape Q) (q : Q) (x : Q → I) (t : I) :
    (sh.pinAt q).proj (update x q t) = (sh.pinAt q).proj x := by
  funext q'
  by_cases e : q' = q
  · rw [e, pinAt_proj_self, pinAt_proj_self]
  · rw [pinAt_proj_ne sh e, pinAt_proj_ne sh e]
    simp [proj, update_of_ne e]

omit [Fintype Q] in
theorem pinAt_proj_proj (sh : Shape Q) (q : Q) (x : Q → I) :
    (sh.pinAt q).proj (sh.proj x) = (sh.pinAt q).proj x := by
  funext q'
  unfold proj
  split_ifs with h1 h2
  · rfl
  · exact absurd (Finset.mem_insert_of_mem h2) h1
  · rfl

end Shape

variable {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E] [CompleteSpace E] {𝒜 : Finset Q → NonUnitalSubalgebra ℂ E}

omit [CompleteSpace E] in
private def pinSplit (hanti : ∀ {S T : Finset Q}, S ⊆ T → 𝒜 T ≤ 𝒜 S) (sh : Shape Q) (q : Q)
    (hp : q ∉ sh.pin) (ho : q ∈ sh.open1) (hθ : 1 ≤ sh.θ q) (hz : ¬ sh.InZ q) :
    LinearSplitData (sections 𝒜 (sh.closeEnd q)) (sections 𝒜 sh) (sections 𝒜 (sh.pinAt q)) := by
  let up : C(Q → I, Q → I) := ⟨fun x => update x q 1, continuous_id.update q continuous_const⟩
  let χ : C(Q → I, I) := ⟨fun x => x q, continuous_apply q⟩
  have upx (x : Q → I) : up x = update x q 1 := rfl
  have pC : (sh.closeEnd q).proj = sh.proj := rfl
  have θC {q'} (e : q' ≠ q) : (sh.closeEnd q).θ q' = sh.θ q' := update_of_ne e _ _
  have θCq : (sh.closeEnd q).θ q = 2 := update_self _ _ _
  have projq (x : Q → I) : sh.proj x q = x q := sh.proj_apply_of_notMem x hp
  have notZ {Z : Finset Q} (hZ : sh.zr = some Z) {q''} (h : q'' ∈ Z) : q'' ≠ q :=
    fun e => hz ⟨Z, hZ, e ▸ h⟩
  have xle (x : Q → I) : (x q : ℝ) ≤ 1 := (x q).2.2
  have hi : ∀ f ∈ sections 𝒜 (sh.closeEnd q), f.comp (ContinuousMap.id _) ∈ sections 𝒜 sh := by
    intro f hf
    rw [ContinuousMap.comp_id]
    obtain ⟨fp, fv, fa⟩ := mem_sections.mp hf
    have fv' : ∀ x, sh.Vanish x → f x = 0 := by
      intro x hx
      apply fv
      unfold Shape.Vanish at hx
      rcases hx with ⟨q', hq', hx'⟩ | ⟨Z, hZ, hx'⟩
      · exact Or.inl ⟨q', hq', hx'.imp id fun h => ⟨h.1, fun m => h.2 (Finset.mem_of_mem_erase m)⟩⟩
      · refine Or.inr ⟨Z, hZ, fun q'' h => ?_⟩
        rw [pC, θC (notZ hZ h)]
        exact hx' q'' h
    refine mem_sections.mpr ⟨fp, fv', fun x => ?_⟩
    by_cases hx1 : x q = 1
    · rw [fv x (Or.inl ⟨q, hp, Or.inr ⟨hx1, Finset.notMem_erase q _⟩⟩)]
      exact zero_mem _
    · refine hanti (sh.act_subset fun q' hq' => ?_) (fa x)
      by_cases e : q' = q
      · rw [e, projq] at hq'
        exact absurd (unit_eq_one (le_antisymm (xle x) (hθ.trans hq'))) hx1
      · rw [θC e, pC]
        exact hq'
  have hr : ∀ f ∈ sections 𝒜 sh, f.comp up ∈ sections 𝒜 (sh.pinAt q) := by
    intro f hf
    obtain ⟨fp, fv, fa⟩ := mem_sections.mp hf
    refine mem_sections.mpr ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
    · change f (up ((sh.pinAt q).proj x)) = f (up x)
      rw [Shape.pinAt_proj sh hp, upx, upx, ← sh.proj_update hp, update_idem]
      exact fp _
    · change f (up x) = 0
      apply fv
      unfold Shape.Vanish at hx
      rcases hx with ⟨q', hq', hx'⟩ | ⟨Z, hZ, hx'⟩
      · have e : q' ≠ q := fun e => hq' (by rw [e]; exact Finset.mem_insert_self q sh.pin)
        refine Or.inl ⟨q', fun m => hq' (Finset.mem_insert_of_mem m), ?_⟩
        rw [upx, update_of_ne e]
        exact hx'
      · refine Or.inr ⟨Z, hZ, fun q'' h => ?_⟩
        rw [upx, ← Shape.pinAt_proj sh hp]
        exact hx' q'' h
    · change f (up x) ∈ 𝒜 ((sh.pinAt q).act x)
      have : (sh.pinAt q).act x = sh.act (up x) := by
        ext q'
        rw [Shape.mem_act, Shape.mem_act, Shape.pinAt_proj sh hp]
        rfl
      rw [this]
      exact fa _
  have hs : ∀ g ∈ sections 𝒜 (sh.pinAt q), scaleComp χ (ContinuousMap.id _) g ∈ sections 𝒜 sh := by
    intro g hg
    obtain ⟨gp, gv, ga⟩ := mem_sections.mp hg
    have gproj (y : Q → I) : g (sh.proj y) = g y := by
      rw [← gp (sh.proj y), Shape.pinAt_proj_proj, gp]
    refine mem_sections.mpr ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [scaleComp_apply, scaleComp_apply]
      change ((sh.proj x q : ℝ) : ℂ) • g (sh.proj x) = ((x q : ℝ) : ℂ) • g x
      rw [projq, gproj]
    · rw [scaleComp_apply]
      change ((x q : ℝ) : ℂ) • g x = 0
      unfold Shape.Vanish at hx
      rcases hx with ⟨q', hq', hx'⟩ | ⟨Z, hZ, hx'⟩
      · by_cases e : q' = q
        · rw [e] at hx'
          rcases hx' with h | ⟨_, h'⟩
          · rw [h]
            simp
          · exact absurd ho h'
        · rw [gv x (Or.inl ⟨q', fun m => (Finset.mem_insert.mp m).elim e hq', hx'⟩), smul_zero]
      · rw [gv x (Or.inr ⟨Z, hZ, fun q'' h => ?_⟩), smul_zero]
        rw [Shape.pinAt_proj_ne sh (notZ hZ h)]
        exact hx' q'' h
    · rw [scaleComp_apply]
      refine SMulMemClass.smul_mem _ (hanti (sh.act_subset fun q' hq' => ?_) (ga _))
      by_cases e : q' = q
      · rw [e] at hq' ⊢
        rw [projq] at hq'
        rw [Shape.pinAt_proj_self]
        exact hq'.trans (xle x)
      · rw [Shape.pinAt_proj_ne sh e]
        exact hq'
  let i : sections 𝒜 (sh.closeEnd q) →ₙₐ[ℂ] sections 𝒜 sh :=
    precomp (ContinuousMap.id _) hi
  let r : sections 𝒜 sh →ₙₐ[ℂ] sections 𝒜 (sh.pinAt q) := precomp up hr
  let s : sections 𝒜 (sh.pinAt q) → sections 𝒜 sh :=
    fun g => ⟨scaleComp χ (ContinuousMap.id _) g.1, hs g.1 g.2⟩
  have hiEmb : Topology.IsEmbedding i :=
    isEmbedding_precomp (ContinuousMap.id _) (ContinuousMap.id _) (fun _ => rfl) hi
  have hrCont : Continuous r := continuous_precomp' up hr
  have hsCont : Continuous s :=
    ((continuous_scaleComp χ _).comp continuous_subtype_val).subtype_mk _
  have hs₀ : s 0 = 0 := Subtype.ext (scaleComp_zero χ _)
  have hz : ∀ y, r (i y) = 0 := by
    intro y
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change y.1 (up x) = 0
    exact (mem_sections.mp y.2).2.1 _
      (Or.inl ⟨q, hp, Or.inr ⟨update_self _ _ _, Finset.notMem_erase q _⟩⟩)
  have hl : ∀ f, r f = 0 → ∃ g, i g = f := by
    intro f hf
    have hf' : ∀ x, f.1 (up x) = 0 := fun x =>
      congrArg (fun g : sections 𝒜 (sh.pinAt q) => g.1 x) hf
    obtain ⟨fp, fv, fa⟩ := mem_sections.mp f.2
    have hmem : f.1 ∈ sections 𝒜 (sh.closeEnd q) := by
      refine mem_sections.mpr ⟨fp, fun x hx => ?_, fun x => ?_⟩
      · unfold Shape.Vanish at hx
        rcases hx with ⟨q', hq', hx'⟩ | ⟨Z, hZ, hx'⟩
        · by_cases e : q' = q
          · rw [e] at hx'
            rcases hx' with h | ⟨h, _⟩
            · exact fv x (Or.inl ⟨q, hp, Or.inl h⟩)
            · rw [← hf' x, upx, update_eq_self_iff.mpr h.symm]
          · refine fv x (Or.inl ⟨q', hq', hx'.imp id fun h => ⟨h.1, fun m => h.2 ?_⟩⟩)
            exact Finset.mem_erase.mpr ⟨e, m⟩
        · refine fv x (Or.inr ⟨Z, hZ, fun q'' h => ?_⟩)
          have := hx' q'' h
          rw [pC, θC (notZ hZ h)] at this
          exact this
      · refine hanti (Shape.act_subset _ fun q' hq' => ?_) (fa x)
        by_cases e : q' = q
        · rw [e, θCq, pC, projq] at hq'
          linarith [xle x]
        · rw [θC e, pC] at hq'
          exact hq'
    exact ⟨⟨f.1, hmem⟩, Subtype.ext (ContinuousMap.comp_id _)⟩
  have hsr : ∀ g, r (s g) = g := by
    intro g
    obtain ⟨gp, -, -⟩ := mem_sections.mp g.2
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change scaleComp χ (ContinuousMap.id _) g.1 (up x) = g.1 x
    rw [scaleComp_apply]
    change (((update x q 1) q : ℝ) : ℂ) • g.1 (update x q 1) = g.1 x
    rw [update_self, ← gp (update x q 1), Shape.pinAt_proj_update, gp]
    simp
  exact ⟨i, r, hiEmb, hrCont, hz, hl, s, hsCont, hs₀, hsr⟩

theorem stepPin (h𝒜c : ∀ S, IsClosed (𝒜 S : Set E))
    (hanti : ∀ {S T : Finset Q}, S ⊆ T → 𝒜 T ≤ 𝒜 S) (sh : Shape Q) (q : Q)
    (hp : q ∉ sh.pin) (ho : q ∈ sh.open1) (hθ : 1 ≤ sh.θ q) (hz : ¬ sh.InZ q) (j : ℤ)
    (hI : TrivialK (sections 𝒜 (sh.closeEnd q)) j)
    (hQ : TrivialK (sections 𝒜 (sh.pinAt q)) j) :
    TrivialK (sections 𝒜 sh) j := by
  let _ : CompleteSpace (sections 𝒜 sh) := completeSpace_sections h𝒜c sh
  exact (pinSplit (𝒜 := 𝒜) hanti sh q hp ho hθ hz).vanish j hI hQ

omit [CompleteSpace E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem sections_setθ_le (hanti : ∀ {S T : Finset Q}, S ⊆ T → 𝒜 T ≤ 𝒜 S) (sh : Shape Q)
    (q : Q) (hp : q ∉ sh.pin) (ho : q ∉ sh.open1) (hθ : 1 ≤ sh.θ q) {t : ℝ} (ht : 1 ≤ t) :
    sections 𝒜 sh ≤ sections 𝒜 (sh.setθ q t) := by
  intro f hf
  obtain ⟨fp, fv, fa⟩ := mem_sections.mp hf
  have pS : (sh.setθ q t).proj = sh.proj := rfl
  have θS {q'} (e : q' ≠ q) : (sh.setθ q t).θ q' = sh.θ q' := update_of_ne e _ _
  have θSq : (sh.setθ q t).θ q = t := update_self _ _ _
  have projq (x : Q → I) : sh.proj x q = x q := sh.proj_apply_of_notMem x hp
  have xle (x : Q → I) : (x q : ℝ) ≤ 1 := (x q).2.2
  refine mem_sections.mpr ⟨fp, fun x hx => fv x ?_, fun x => ?_⟩
  · unfold Shape.Vanish at hx
    rcases hx with ⟨q', hq', hx'⟩ | ⟨Z, hZ, hx'⟩
    · exact Or.inl ⟨q', hq', hx'⟩
    · refine Or.inr ⟨Z, hZ, fun q'' h => ?_⟩
      by_cases e : q'' = q
      · rw [e, projq]
        exact (xle x).trans hθ
      · have := hx' q'' h
        rw [pS, θS e] at this
        exact this
  · by_cases hx1 : x q = 1
    · rw [fv x (Or.inl ⟨q, hp, Or.inr ⟨hx1, ho⟩⟩)]
      exact zero_mem _
    · refine hanti (Shape.act_subset _ fun q' hq' => ?_) (fa x)
      by_cases e : q' = q
      · rw [e, θSq, pS, projq] at hq'
        exact absurd (unit_eq_one (le_antisymm (xle x) (ht.trans hq'))) hx1
      · rw [θS e, pS] at hq'
        exact hq'

omit [CompleteSpace E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem sections_setθ (hanti : ∀ {S T : Finset Q}, S ⊆ T → 𝒜 T ≤ 𝒜 S) (sh : Shape Q)
    (q : Q) (hp : q ∉ sh.pin) (ho : q ∉ sh.open1) (hθ : sh.θ q = 1) :
    sections 𝒜 sh = sections 𝒜 (sh.setθ q 2) := by
  refine le_antisymm (sections_setθ_le hanti sh q hp ho hθ.ge (by norm_num)) ?_
  have h := sections_setθ_le (𝒜 := 𝒜) hanti (sh.setθ q 2) q hp ho
    (by change (1 : ℝ) ≤ update sh.θ q 2 q; rw [update_self]; norm_num) hθ.ge
  have e : (sh.setθ q 2).setθ q (sh.θ q) = sh := by
    change { sh with θ := update (update sh.θ q 2) q (sh.θ q) } = sh
    rw [update_idem, update_eq_self]
  rwa [e] at h

omit [CompleteSpace E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem sections_congr_vanish (sh sh' : Shape Q) (hpin : sh.pin = sh'.pin) (hθ : sh.θ = sh'.θ)
    (hV : ∀ x, sh.Vanish x ↔ sh'.Vanish x) : sections 𝒜 sh = sections 𝒜 sh' := by
  have hp : sh.proj = sh'.proj := by
    funext x q
    simp only [Shape.proj, hpin]
  have ha : sh.act = sh'.act := by
    funext x
    ext q
    rw [Shape.mem_act, Shape.mem_act, hp, hθ]
  ext f
  rw [mem_sections, mem_sections, hp, ha]
  exact and_congr Iff.rfl (and_congr (forall_congr' fun x => imp_congr (hV x) Iff.rfl) Iff.rfl)

omit [CompleteSpace E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem sections_dropZ (sh : Shape Q) (q : Q) (hp : q ∉ sh.pin) {Z : Finset Q}
    (hZ : sh.zr = some Z) (hq : q ∈ Z) (hθ : sh.θ q ≤ 0) :
    sections 𝒜 sh = sections 𝒜 sh.dropZ := by
  refine sections_congr_vanish sh _ rfl rfl fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · unfold Shape.Vanish at hx
    rcases hx with ⟨q', hq', hx'⟩ | ⟨Z', hZ', hx'⟩
    · exact Or.inl ⟨q', hq', hx'⟩
    · obtain rfl : Z = Z' := Option.some.inj (hZ.symm.trans hZ')
      have := hx' q hq
      rw [sh.proj_apply_of_notMem x hp] at this
      exact Or.inl ⟨q, hp, Or.inl (unit_eq_zero (le_antisymm (this.trans hθ) (x q).2.1))⟩
  · unfold Shape.Vanish at hx
    rcases hx with ⟨q', hq', hx'⟩ | ⟨Z', hZ', _⟩
    · exact Or.inl ⟨q', hq', hx'⟩
    · exact absurd hZ' (by simp [Shape.dropZ])

omit [CompleteSpace E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem sections_eraseZ (sh : Shape Q) (q : Q) (hp : q ∉ sh.pin) {Z : Finset Q}
    (hZ : sh.zr = some Z) (hθ : 1 ≤ sh.θ q) :
    sections 𝒜 sh = sections 𝒜 (sh.eraseZ q) := by
  have hZ' : (sh.eraseZ q).zr = some (Z.erase q) := by
    change sh.zr.map (·.erase q) = _
    rw [hZ]
    rfl
  refine sections_congr_vanish sh _ rfl rfl fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · unfold Shape.Vanish at hx
    rcases hx with ⟨q', hq', hx'⟩ | ⟨Z', hZ'', hx'⟩
    · exact Or.inl ⟨q', hq', hx'⟩
    · obtain rfl : Z = Z' := Option.some.inj (hZ.symm.trans hZ'')
      exact Or.inr ⟨Z.erase q, hZ', fun q'' h => hx' q'' (Finset.mem_of_mem_erase h)⟩
  · unfold Shape.Vanish at hx
    rcases hx with ⟨q', hq', hx'⟩ | ⟨Z', hZ'', hx'⟩
    · exact Or.inl ⟨q', hq', hx'⟩
    · obtain rfl : Z.erase q = Z' := Option.some.inj (hZ'.symm.trans hZ'')
      refine Or.inr ⟨Z, hZ, fun q'' h => ?_⟩
      by_cases e : q'' = q
      · rw [e, sh.proj_apply_of_notMem x hp]
        exact (x q).2.2.trans hθ
      · exact hx' q'' (Finset.mem_erase.mpr ⟨e, h⟩)

omit [CompleteSpace E] in
theorem stepBase (sh : Shape Q) (hall : ∀ q, q ∈ sh.pin)
    (j : ℤ) (hK : ¬ sh.Vanish 1 → TrivialK (𝒜 (sh.act 1)) j) :
    TrivialK (sections 𝒜 sh) j := by
  have hproj (x : Q → I) : sh.proj x = 1 := funext fun q => ite_eq_left (hall q)
  have hconst (f : sections 𝒜 sh) (x : Q → I) : f.1 x = f.1 1 := by
    rw [← (mem_sections.mp f.2).1 x, hproj]
  have hV (x : Q → I) (hx : sh.Vanish x) : sh.Vanish 1 := by
    unfold Shape.Vanish at hx ⊢
    rcases hx with ⟨q', hq', _⟩ | ⟨Z, hZ, hx'⟩
    · exact absurd (hall q') hq'
    · exact Or.inr ⟨Z, hZ, fun q'' h => by rw [hproj]; rw [hproj] at hx'; exact hx' q'' h⟩
  by_cases hv : sh.Vanish 1
  · have : Subsingleton (sections 𝒜 sh) := ⟨fun f g => Subtype.ext (ContinuousMap.ext fun x => by
      rw [hconst f, hconst g, (mem_sections.mp f.2).2.1 1 hv, (mem_sections.mp g.2).2.1 1 hv])⟩
    exact trivialK_of_subsingleton (A := sections 𝒜 sh) j
  · have hact (x : Q → I) : sh.act x = sh.act 1 := by
      ext q
      rw [Shape.mem_act, Shape.mem_act, hproj, hproj]
    let F : sections 𝒜 sh →ₙₐ[ℂ] 𝒜 (sh.act 1) :=
      { toFun := fun f => ⟨f.1 1, (mem_sections.mp f.2).2.2 1⟩
        map_smul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    have hmem (c : 𝒜 (sh.act 1)) : ContinuousMap.const (Q → I) c.1 ∈ sections 𝒜 sh :=
      mem_sections.mpr ⟨fun _ => rfl, fun x hx => absurd (hV x hx) hv,
        fun x => by rw [ContinuousMap.const_apply, hact]; exact c.2⟩
    let G : 𝒜 (sh.act 1) →ₙₐ[ℂ] sections 𝒜 sh :=
      { toFun := fun c => ⟨ContinuousMap.const _ c.1, hmem c⟩
        map_smul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    have hF : Continuous F := ((continuous_eval_const 1).comp continuous_subtype_val).subtype_mk _
    have hG : Continuous G := (ContinuousMap.continuous_const'.comp continuous_subtype_val).subtype_mk _
    have hFG : ∀ f, G (F f) = f := fun f => Subtype.ext (ContinuousMap.ext fun x => (hconst f x).symm)
    exact trivialK_of_retract F G hF hG hFG j (hK hv)

end Bost.Graph.Cells
