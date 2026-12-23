module

public import Bost.Graph.Cells.Family

@[expose] public section

noncomputable section
open scoped Classical unitInterval
open Bost.Analytic Function Set

namespace Bost.Graph.Cells

section Clamp

theorem clamp_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : max 0 (min 1 r) = r := by
  rw [min_eq_right h1, max_eq_right h0]

theorem clamp_of_nonpos {r : ℝ} (h : r ≤ 0) : max 0 (min 1 r) = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clamp_of_one_le {r : ℝ} (h : 1 ≤ r) : max 0 (min 1 r) = 1 := by
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem unit_eq_zero {t : I} (h : (t : ℝ) = 0) : t = 0 := Subtype.ext h

theorem unit_eq_one {t : I} (h : (t : ℝ) = 1) : t = 1 := Subtype.ext h

theorem unit_coe_zero {t : I} (h : t = 0) : (t : ℝ) = 0 := by rw [h]; rfl

theorem unit_coe_one {t : I} (h : t = 1) : (t : ℝ) = 1 := by rw [h]; rfl

end Clamp

variable {Q : Type} [Fintype Q] [DecidableEq Q]

section Maps

def updI (q : Q) (r : ℝ → ℝ) (hr : Continuous r) : C(Q → I, Q → I) :=
  ⟨fun x => update x q (projIcc 0 1 zero_le_one (r (x q))),
    continuous_id.update q (continuous_projIcc.comp (hr.comp
      (continuous_subtype_val.comp (continuous_apply q))))⟩

omit [Fintype Q] in
theorem updI_self (q : Q) (r : ℝ → ℝ) (hr : Continuous r) (x : Q → I) :
    ((updI q r hr x) q : ℝ) = max 0 (min 1 (r (x q))) := by
  change ((update x q (projIcc 0 1 zero_le_one (r (x q)))) q : ℝ) = _
  rw [update_self, coe_projIcc]

omit [Fintype Q] in
theorem updI_ne (q : Q) (r : ℝ → ℝ) (hr : Continuous r) (x : Q → I) {q' : Q} (h : q' ≠ q) :
    updI q r hr x q' = x q' :=
  update_of_ne h _ _

omit [Fintype Q] in
theorem point_ext {x y : Q → I} (q : Q) (hq : (x q : ℝ) = (y q : ℝ))
    (h : ∀ q', q' ≠ q → x q' = y q') : x = y := by
  funext q'
  by_cases e : q' = q
  · subst e
    exact Subtype.ext hq
  · exact h q' e

variable {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E]

def precomp (φ : C(Q → I, Q → I)) {S T : NonUnitalSubalgebra ℂ C(Q → I, E)}
    (h : ∀ f ∈ S, f.comp φ ∈ T) : S →ₙₐ[ℂ] T where
  toFun f := ⟨f.1.comp φ, h f.1 f.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [Fintype Q] [DecidableEq Q] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem continuous_precomp' (φ : C(Q → I, Q → I)) {S T : NonUnitalSubalgebra ℂ C(Q → I, E)}
    (h : ∀ f ∈ S, f.comp φ ∈ T) : Continuous (precomp φ h) :=
  ((ContinuousMap.continuous_precomp φ).comp continuous_subtype_val).subtype_mk _

omit [Fintype Q] [DecidableEq Q] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem isEmbedding_precomp (φ ψ : C(Q → I, Q → I)) (hφψ : ∀ x, φ (ψ x) = x)
    {S T : NonUnitalSubalgebra ℂ C(Q → I, E)} (h : ∀ f ∈ S, f.comp φ ∈ T) :
    Topology.IsEmbedding (precomp φ h) := by
  have h1 : Topology.IsEmbedding (fun f : C(Q → I, E) => f.comp φ) :=
    Function.LeftInverse.isEmbedding (f := fun g : C(Q → I, E) => g.comp ψ)
      (fun f => ContinuousMap.ext fun x => by simp [hφψ])
      (ContinuousMap.continuous_precomp ψ) (ContinuousMap.continuous_precomp φ)
  have h2 : Topology.IsEmbedding ((Subtype.val : T → C(Q → I, E)) ∘ precomp φ h) :=
    h1.comp Topology.IsEmbedding.subtypeVal
  exact (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp h2

def scaleComp (χ : C(Q → I, I)) (φ : C(Q → I, Q → I)) (g : C(Q → I, E)) : C(Q → I, E) :=
  ⟨fun x => ((χ x : ℝ) : ℂ) • g (φ x),
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp χ.continuous)).smul
      (g.continuous.comp φ.continuous)⟩

omit [Fintype Q] [DecidableEq Q] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem scaleComp_apply (χ : C(Q → I, I)) (φ : C(Q → I, Q → I)) (g : C(Q → I, E)) (x : Q → I) :
    scaleComp χ φ g x = ((χ x : ℝ) : ℂ) • g (φ x) := rfl

omit [Fintype Q] [DecidableEq Q] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem continuous_scaleComp (χ : C(Q → I, I)) (φ : C(Q → I, Q → I)) :
    Continuous (scaleComp (E := E) χ φ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro g g'
  rw [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun x => ?_
  rw [scaleComp_apply, scaleComp_apply, dist_smul₀]
  have hc : ‖((χ x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (χ x).2.1]
    exact (χ x).2.2
  calc ‖((χ x : ℝ) : ℂ)‖ * dist (g (φ x)) (g' (φ x)) ≤ 1 * dist g g' :=
        mul_le_mul hc (ContinuousMap.dist_apply_le_dist _) dist_nonneg zero_le_one
    _ = dist g g' := one_mul _

omit [Fintype Q] [DecidableEq Q] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem scaleComp_zero (χ : C(Q → I, I)) (φ : C(Q → I, Q → I)) :
    scaleComp (E := E) χ φ 0 = 0 :=
  ContinuousMap.ext fun x => by simp [scaleComp_apply]

end Maps

namespace Shape

variable (sh : Shape Q)

omit [Fintype Q] in
theorem proj_update {q : Q} (hq : q ∉ sh.pin) (x : Q → I) (t : I) :
    sh.proj (update x q t) = update (sh.proj x) q t := by
  funext q'
  by_cases e : q' = q
  · subst e
    simp [proj, hq]
  · simp [proj, update_of_ne e]

omit [Fintype Q] in
theorem proj_updI {q : Q} (hq : q ∉ sh.pin) (r : ℝ → ℝ) (hr : Continuous r) (x : Q → I) :
    sh.proj (updI q r hr x) = updI q r hr (sh.proj x) := by
  change sh.proj (update x q _) = update (sh.proj x) q _
  rw [proj_update sh hq, proj_apply_of_notMem sh x hq]

omit [Fintype Q] in
theorem proj_ne_of_eq {x y : Q → I} {q' : Q} (h : x q' = y q') : sh.proj x q' = sh.proj y q' := by
  simp only [proj, h]

theorem act_subset {sh' : Shape Q} {x y : Q → I}
    (h : ∀ q', sh.θ q' ≤ (sh.proj x q' : ℝ) → sh'.θ q' ≤ (sh'.proj y q' : ℝ)) :
    sh.act x ⊆ sh'.act y := fun q' hq' => (mem_act sh').mpr (h q' ((mem_act sh).mp hq'))

end Shape

namespace Shape

def splitHigh (sh : Shape Q) (q : Q) : Shape Q :=
  { θ := update sh.θ q 0, pin := sh.pin, open1 := sh.open1,
    zr := if sh.InZ q then none else sh.zr }

def splitLow (sh : Shape Q) (q : Q) : Shape Q :=
  { θ := update sh.θ q 1, pin := sh.pin, open1 := insert q sh.open1,
    zr := sh.zr.map (·.erase q) }

def closeEnd (sh : Shape Q) (q : Q) : Shape Q :=
  { θ := update sh.θ q 2, pin := sh.pin, open1 := sh.open1.erase q, zr := sh.zr }

end Shape

section SplitMaps

variable (q : Q) (θ : ℝ)

def rhoMap : C(Q → I, Q → I) := updI q (fun r => (r - θ) / (1 - θ)) (by fun_prop)

def psiMap : C(Q → I, Q → I) := updI q (fun r => θ * r) (by fun_prop)

def psiInv : C(Q → I, Q → I) := updI q (fun r => r / θ) (by fun_prop)

def phiMap : C(Q → I, Q → I) := updI q (fun r => θ + (1 - θ) * r) (by fun_prop)

def chiMap : C(Q → I, I) := ⟨fun x => projIcc 0 1 zero_le_one ((1 - (x q : ℝ)) / (1 - θ)),
  continuous_projIcc.comp (by fun_prop)⟩

variable {q θ}

omit [Fintype Q] in
theorem rhoMap_ne (x : Q → I) {q' : Q} (h : q' ≠ q) : rhoMap q θ x q' = x q' := updI_ne q _ _ x h

omit [Fintype Q] in
theorem psiMap_ne (x : Q → I) {q' : Q} (h : q' ≠ q) : psiMap q θ x q' = x q' := updI_ne q _ _ x h

omit [Fintype Q] in
theorem psiInv_ne (x : Q → I) {q' : Q} (h : q' ≠ q) : psiInv q θ x q' = x q' := updI_ne q _ _ x h

omit [Fintype Q] in
theorem phiMap_ne (x : Q → I) {q' : Q} (h : q' ≠ q) : phiMap q θ x q' = x q' := updI_ne q _ _ x h

omit [Fintype Q] in
theorem rhoMap_self (x : Q → I) :
    ((rhoMap q θ x) q : ℝ) = max 0 (min 1 (((x q : ℝ) - θ) / (1 - θ))) := updI_self q _ _ x

omit [Fintype Q] in
theorem psiInv_self (x : Q → I) : ((psiInv q θ x) q : ℝ) = max 0 (min 1 ((x q : ℝ) / θ)) :=
  updI_self q _ _ x

omit [Fintype Q] in
theorem psiMap_self (h0 : 0 < θ) (h1 : θ < 1) (x : Q → I) : ((psiMap q θ x) q : ℝ) = θ * x q := by
  have e := updI_self q (fun r => θ * r) (by fun_prop) x
  rw [clamp_of_mem (mul_nonneg h0.le (x q).2.1) (by nlinarith [(x q).2.1, (x q).2.2])] at e
  exact e

omit [Fintype Q] in
theorem phiMap_self (h0 : 0 < θ) (h1 : θ < 1) (x : Q → I) :
    ((phiMap q θ x) q : ℝ) = θ + (1 - θ) * x q := by
  have e := updI_self q (fun r => θ + (1 - θ) * r) (by fun_prop) x
  rw [clamp_of_mem (by nlinarith [(x q).2.1]) (by nlinarith [(x q).2.2])] at e
  exact e

omit [Fintype Q] in
theorem rhoMap_self_eq_zero (h1 : θ < 1) {x : Q → I} (hx : (x q : ℝ) ≤ θ) :
    ((rhoMap q θ x) q : ℝ) = 0 := by
  rw [rhoMap_self]
  exact clamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

omit [Fintype Q] in
theorem rhoMap_phiMap (h0 : 0 < θ) (h1 : θ < 1) (x : Q → I) : rhoMap q θ (phiMap q θ x) = x := by
  refine point_ext q ?_ fun q' h => by rw [rhoMap_ne _ h, phiMap_ne _ h]
  have hθ1 : 0 < 1 - θ := by linarith
  rw [rhoMap_self, phiMap_self h0 h1, show θ + (1 - θ) * (x q : ℝ) - θ = (1 - θ) * (x q : ℝ) by ring,
    mul_div_cancel_left₀ _ hθ1.ne']
  exact clamp_of_mem (x q).2.1 (x q).2.2

omit [Fintype Q] in
theorem phiMap_rhoMap (h0 : 0 < θ) (h1 : θ < 1) {x : Q → I} (hx : θ ≤ (x q : ℝ)) :
    phiMap q θ (rhoMap q θ x) = x := by
  refine point_ext q ?_ fun q' h => by rw [phiMap_ne _ h, rhoMap_ne _ h]
  have hθ1 : 0 < 1 - θ := by linarith
  rw [phiMap_self h0 h1, rhoMap_self, clamp_of_mem (div_nonneg (by linarith) hθ1.le)
    ((div_le_one hθ1).mpr (by linarith [(x q).2.2])), mul_div_assoc',
    mul_div_cancel_left₀ _ hθ1.ne']
  ring

omit [Fintype Q] in
theorem psiMap_psiInv (h0 : 0 < θ) (h1 : θ < 1) {x : Q → I} (hx : (x q : ℝ) ≤ θ) :
    psiMap q θ (psiInv q θ x) = x := by
  refine point_ext q ?_ fun q' h => by rw [psiMap_ne _ h, psiInv_ne _ h]
  rw [psiMap_self h0 h1, psiInv_self, clamp_of_mem (div_nonneg (x q).2.1 h0.le)
    ((div_le_one h0).mpr hx), mul_div_assoc', mul_div_cancel_left₀ _ h0.ne']

omit [Fintype Q] in
theorem psiInv_psiMap (h0 : 0 < θ) (h1 : θ < 1) (x : Q → I) : psiInv q θ (psiMap q θ x) = x := by
  refine point_ext q ?_ fun q' h => by rw [psiInv_ne _ h, psiMap_ne _ h]
  rw [psiInv_self, psiMap_self h0 h1, mul_div_cancel_left₀ _ h0.ne']
  exact clamp_of_mem (x q).2.1 (x q).2.2

omit [Fintype Q] [DecidableEq Q] in
theorem chiMap_apply (x : Q → I) :
    ((chiMap q θ x : I) : ℝ) = max 0 (min 1 ((1 - (x q : ℝ)) / (1 - θ))) := rfl

omit [Fintype Q] in
theorem chiMap_psiMap (h0 : 0 < θ) (h1 : θ < 1) (x : Q → I) : chiMap q θ (psiMap q θ x) = 1 := by
  apply unit_eq_one
  rw [chiMap_apply, psiMap_self h0 h1]
  apply clamp_of_one_le
  rw [le_div_iff₀ (by linarith)]
  nlinarith [(x q).2.2]

omit [Fintype Q] [DecidableEq Q] in
theorem chiMap_of_one {x : Q → I} (hx : (x q : ℝ) = 1) : ((chiMap q θ x : I) : ℝ) = 0 := by
  rw [chiMap_apply, hx, sub_self, zero_div]
  exact clamp_of_nonpos le_rfl

end SplitMaps

namespace Shape

variable (sh : Shape Q) (q : Q)

omit [Fintype Q] in
theorem splitHigh_proj : (sh.splitHigh q).proj = sh.proj := rfl

omit [Fintype Q] in
theorem splitLow_proj : (sh.splitLow q).proj = sh.proj := rfl

omit [Fintype Q] in
theorem splitHigh_θ_self : (sh.splitHigh q).θ q = 0 := update_self _ _ _

omit [Fintype Q] in
theorem splitLow_θ_self : (sh.splitLow q).θ q = 1 := update_self _ _ _

variable {q} {q' : Q}

omit [Fintype Q] in
theorem splitHigh_θ_ne (e : q' ≠ q) : (sh.splitHigh q).θ q' = sh.θ q' := update_of_ne e _ _

omit [Fintype Q] in
theorem splitLow_θ_ne (e : q' ≠ q) : (sh.splitLow q).θ q' = sh.θ q' := update_of_ne e _ _

omit [Fintype Q] in
theorem splitHigh_zr : (sh.splitHigh q).zr = if sh.InZ q then none else sh.zr := rfl

omit [Fintype Q] in
theorem splitLow_zr : (sh.splitLow q).zr = sh.zr.map (·.erase q) := rfl

omit [Fintype Q] in
theorem splitLow_zr_some {Z : Finset Q} (h : (sh.splitLow q).zr = some Z) :
    ∃ Z₀, sh.zr = some Z₀ ∧ Z = Z₀.erase q := by
  rw [splitLow_zr] at h
  cases e : sh.zr with
  | none => rw [e] at h; exact absurd h (by simp)
  | some Z₀ =>
    rw [e] at h
    exact ⟨Z₀, rfl, (Option.some.inj h).symm⟩

omit [Fintype Q] in
theorem splitLow_zr_of_some {Z : Finset Q} (h : sh.zr = some Z) :
    (sh.splitLow q).zr = some (Z.erase q) := by
  rw [splitLow_zr, h]
  rfl

omit [Fintype Q] in
theorem splitHigh_zr_some {Z : Finset Q} (h : (sh.splitHigh q).zr = some Z) :
    sh.zr = some Z ∧ ¬ sh.InZ q := by
  rw [splitHigh_zr] at h
  by_cases hz : sh.InZ q
  · rw [ite_eq_left hz] at h
    exact absurd h (by simp)
  · rw [ite_eq_right hz] at h
    exact ⟨h, hz⟩

end Shape

variable {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E] {𝒜 : Finset Q → NonUnitalSubalgebra ℂ E}

section SplitMembers

variable (hanti : ∀ {S T : Finset Q}, S ⊆ T → 𝒜 T ≤ 𝒜 S) {sh : Shape Q} {q : Q} {θ : ℝ}
  (hp : q ∉ sh.pin) (hθ : sh.θ q = θ) (h0 : 0 < θ) (h1 : θ < 1)
include hanti hp hθ h0 h1

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem rho_mem {f : C(Q → I, E)} (hf : f ∈ sections 𝒜 (sh.splitHigh q)) :
    f.comp (rhoMap q θ) ∈ sections 𝒜 sh := by
  obtain ⟨fp, fv, fa⟩ := mem_sections.mp hf
  have projq (x : Q → I) : sh.proj x q = x q := sh.proj_apply_of_notMem x hp
  refine mem_sections.mpr ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · change f (rhoMap q θ (sh.proj x)) = f (rhoMap q θ x)
    rw [show rhoMap q θ (sh.proj x) = sh.proj (rhoMap q θ x) from (sh.proj_updI hp _ _ x).symm,
      ← sh.splitHigh_proj q]
    exact fp _
  · change f (rhoMap q θ x) = 0
    apply fv
    unfold Shape.Vanish at hx
    rcases hx with ⟨q', hq', hx'⟩ | ⟨Z, hZ, hx'⟩
    · by_cases e : q' = q
      · rw [e] at hx'
        refine Or.inl ⟨q, hp, ?_⟩
        rcases hx' with h | ⟨h, h'⟩
        · left
          apply unit_eq_zero
          apply rhoMap_self_eq_zero h1
          rw [unit_coe_zero h]
          exact h0.le
        · right
          refine ⟨unit_eq_one ?_, h'⟩
          rw [rhoMap_self, unit_coe_one h, div_self (by linarith : (1 : ℝ) - θ ≠ 0)]
          exact clamp_of_mem zero_le_one le_rfl
      · exact Or.inl ⟨q', hq', by rw [rhoMap_ne x e]; exact hx'⟩
    · by_cases hz : sh.InZ q
      · obtain ⟨Z', hZ', hqZ⟩ := hz
        obtain rfl : Z = Z' := Option.some.inj (hZ.symm.trans hZ')
        have := hx' q hqZ
        rw [projq, hθ] at this
        exact Or.inl ⟨q, hp, Or.inl (unit_eq_zero (rhoMap_self_eq_zero h1 this))⟩
      · refine Or.inr ⟨Z, by rw [Shape.splitHigh_zr, ite_eq_right hz]; exact hZ, fun q'' hq'' => ?_⟩
        have e : q'' ≠ q := fun e => hz ⟨Z, hZ, e ▸ hq''⟩
        rw [Shape.splitHigh_proj, sh.proj_ne_of_eq (rhoMap_ne x e), Shape.splitHigh_θ_ne sh e]
        exact hx' q'' hq''
  · change f (rhoMap q θ x) ∈ 𝒜 (sh.act x)
    refine hanti (sh.act_subset fun q' hq' => ?_) (fa (rhoMap q θ x))
    by_cases e : q' = q
    · rw [e, Shape.splitHigh_θ_self]
      exact unitInterval.nonneg _
    · rw [Shape.splitHigh_θ_ne sh e, Shape.splitHigh_proj, sh.proj_ne_of_eq (rhoMap_ne x e)]
      exact hq'

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem psi_mem {f : C(Q → I, E)} (hf : f ∈ sections 𝒜 sh) :
    f.comp (psiMap q θ) ∈ sections 𝒜 (sh.splitLow q) := by
  obtain ⟨fp, fv, fa⟩ := mem_sections.mp hf
  have projq (x : Q → I) : sh.proj x q = x q := sh.proj_apply_of_notMem x hp
  refine mem_sections.mpr ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · change f (psiMap q θ ((sh.splitLow q).proj x)) = f (psiMap q θ x)
    rw [Shape.splitLow_proj,
      show psiMap q θ (sh.proj x) = sh.proj (psiMap q θ x) from (sh.proj_updI hp _ _ x).symm]
    exact fp _
  · change f (psiMap q θ x) = 0
    apply fv
    unfold Shape.Vanish at hx
    rcases hx with ⟨q', hq', hx'⟩ | ⟨Z, hZ, hx'⟩
    · by_cases e : q' = q
      · rw [e] at hx'
        rcases hx' with h | ⟨_, h'⟩
        · refine Or.inl ⟨q, hp, Or.inl (unit_eq_zero ?_)⟩
          rw [psiMap_self h0 h1, unit_coe_zero h, mul_zero]
        · exact absurd (Finset.mem_insert_self _ _) h'
      · refine Or.inl ⟨q', hq', ?_⟩
        rw [psiMap_ne x e]
        rcases hx' with h | ⟨h, h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, fun m => h' (Finset.mem_insert_of_mem m)⟩
    · obtain ⟨Z₀, hZ₀, rfl⟩ := sh.splitLow_zr_some hZ
      refine Or.inr ⟨Z₀, hZ₀, fun q'' hq'' => ?_⟩
      by_cases e : q'' = q
      · rw [e, projq, psiMap_self h0 h1, hθ]
        nlinarith [(x q).2.2]
      · have := hx' q'' (Finset.mem_erase.mpr ⟨e, hq''⟩)
        rw [Shape.splitLow_proj, Shape.splitLow_θ_ne sh e] at this
        rw [sh.proj_ne_of_eq (psiMap_ne x e)]
        exact this
  · change f (psiMap q θ x) ∈ 𝒜 ((sh.splitLow q).act x)
    refine hanti (Shape.act_subset _ fun q' hq' => ?_) (fa (psiMap q θ x))
    by_cases e : q' = q
    · rw [e] at hq' ⊢
      rw [Shape.splitLow_θ_self, Shape.splitLow_proj, projq] at hq'
      rw [projq, psiMap_self h0 h1, hθ, le_antisymm (x q).2.2 hq', mul_one]
    · rw [Shape.splitLow_θ_ne sh e, Shape.splitLow_proj] at hq'
      rw [sh.proj_ne_of_eq (psiMap_ne x e)]
      exact hq'

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
omit h1 in
theorem section_mem {g : C(Q → I, E)} (hg : g ∈ sections 𝒜 (sh.splitLow q)) :
    scaleComp (chiMap q θ) (psiInv q θ) g ∈ sections 𝒜 sh := by
  obtain ⟨gp, gv, ga⟩ := mem_sections.mp hg
  have projq (x : Q → I) : sh.proj x q = x q := sh.proj_apply_of_notMem x hp
  have χp (x : Q → I) : chiMap q θ (sh.proj x) = chiMap q θ x := by
    apply Subtype.ext
    rw [chiMap_apply, chiMap_apply, projq]
  refine mem_sections.mpr ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [scaleComp_apply, scaleComp_apply, χp,
      show psiInv q θ (sh.proj x) = sh.proj (psiInv q θ x) from (sh.proj_updI hp _ _ x).symm,
      ← Shape.splitLow_proj sh q, gp]
  · rw [scaleComp_apply]
    unfold Shape.Vanish at hx
    rcases hx with ⟨q', hq', hx'⟩ | ⟨Z, hZ, hx'⟩
    · by_cases e : q' = q
      · rw [e] at hx'
        rcases hx' with h | ⟨h, _⟩
        · rw [gv (psiInv q θ x) (Or.inl ⟨q, hp, Or.inl (unit_eq_zero ?_)⟩), smul_zero]
          rw [psiInv_self, unit_coe_zero h, zero_div]
          exact clamp_of_nonpos le_rfl
        · rw [chiMap_of_one (unit_coe_one h)]
          simp
      · rw [gv (psiInv q θ x) (Or.inl ⟨q', hq', ?_⟩), smul_zero]
        rw [psiInv_ne x e]
        rcases hx' with h | ⟨h, h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, fun m => h' ((Finset.mem_insert.mp m).resolve_left e)⟩
    · rw [gv (psiInv q θ x) (Or.inr ⟨Z.erase q, sh.splitLow_zr_of_some hZ, fun q'' hq'' => ?_⟩),
        smul_zero]
      have e := (Finset.mem_erase.mp hq'').1
      rw [Shape.splitLow_proj, sh.proj_ne_of_eq (psiInv_ne x e), Shape.splitLow_θ_ne sh e]
      exact hx' q'' (Finset.mem_erase.mp hq'').2
  · rw [scaleComp_apply]
    refine SMulMemClass.smul_mem _ (hanti (sh.act_subset fun q' hq' => ?_) (ga (psiInv q θ x)))
    by_cases e : q' = q
    · rw [e] at hq' ⊢
      rw [projq, hθ] at hq'
      rw [Shape.splitLow_θ_self, Shape.splitLow_proj, projq, psiInv_self,
        clamp_of_one_le ((one_le_div h0).mpr hq')]
    · rw [Shape.splitLow_θ_ne sh e, Shape.splitLow_proj, sh.proj_ne_of_eq (psiInv_ne x e)]
      exact hq'

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem lift_mem {f : C(Q → I, E)} (hf : f ∈ sections 𝒜 sh) (hf' : f.comp (psiMap q θ) = 0) :
    f.comp (phiMap q θ) ∈ sections 𝒜 (sh.splitHigh q) := by
  obtain ⟨fp, fv, fa⟩ := mem_sections.mp hf
  have projq (x : Q → I) : sh.proj x q = x q := sh.proj_apply_of_notMem x hp
  have low (y : Q → I) (hy : (y q : ℝ) ≤ θ) : f y = 0 := by
    rw [← psiMap_psiInv h0 h1 hy]
    exact congrArg (fun g : C(Q → I, E) => g (psiInv q θ y)) hf'
  refine mem_sections.mpr ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · change f (phiMap q θ ((sh.splitHigh q).proj x)) = f (phiMap q θ x)
    rw [Shape.splitHigh_proj,
      show phiMap q θ (sh.proj x) = sh.proj (phiMap q θ x) from (sh.proj_updI hp _ _ x).symm]
    exact fp _
  · change f (phiMap q θ x) = 0
    unfold Shape.Vanish at hx
    rcases hx with ⟨q', hq', hx'⟩ | ⟨Z, hZ, hx'⟩
    · by_cases e : q' = q
      · rw [e] at hx'
        rcases hx' with h | ⟨h, h'⟩
        · apply low
          rw [phiMap_self h0 h1, unit_coe_zero h, mul_zero, add_zero]
        · apply fv
          refine Or.inl ⟨q, hp, Or.inr ⟨unit_eq_one ?_, h'⟩⟩
          rw [phiMap_self h0 h1, unit_coe_one h]
          ring
      · apply fv
        exact Or.inl ⟨q', hq', by rw [phiMap_ne x e]; exact hx'⟩
    · obtain ⟨hZ', hz⟩ := sh.splitHigh_zr_some hZ
      apply fv
      refine Or.inr ⟨Z, hZ', fun q'' hq'' => ?_⟩
      have e : q'' ≠ q := fun e => hz ⟨Z, hZ', e ▸ hq''⟩
      have := hx' q'' hq''
      rw [Shape.splitHigh_proj, Shape.splitHigh_θ_ne sh e] at this
      rw [sh.proj_ne_of_eq (phiMap_ne x e)]
      exact this
  · change f (phiMap q θ x) ∈ 𝒜 ((sh.splitHigh q).act x)
    refine hanti (Shape.act_subset _ fun q' hq' => ?_) (fa (phiMap q θ x))
    by_cases e : q' = q
    · rw [e, projq, phiMap_self h0 h1, hθ]
      nlinarith [(x q).2.1]
    · rw [Shape.splitHigh_θ_ne sh e, Shape.splitHigh_proj] at hq'
      rw [sh.proj_ne_of_eq (phiMap_ne x e)]
      exact hq'

omit [Fintype Q] in
omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] hanti hp hθ [NormedSpace ℂ E] in
theorem lift_eq {f : C(Q → I, E)} (hf' : f.comp (psiMap q θ) = 0) :
    (f.comp (phiMap q θ)).comp (rhoMap q θ) = f := by
  have low (y : Q → I) (hy : (y q : ℝ) ≤ θ) : f y = 0 := by
    rw [← psiMap_psiInv h0 h1 hy]
    exact congrArg (fun g : C(Q → I, E) => g (psiInv q θ y)) hf'
  ext x
  change f (phiMap q θ (rhoMap q θ x)) = f x
  by_cases hx : θ ≤ (x q : ℝ)
  · rw [phiMap_rhoMap h0 h1 hx]
  · push Not at hx
    rw [low x hx.le]
    apply low
    rw [phiMap_self h0 h1, rhoMap_self_eq_zero h1 hx.le, mul_zero, add_zero]

end SplitMembers

structure LinearSplitData (J E D : Type*) [NonUnitalNormedRing J]
    [NonUnitalNormedRing E] [NonUnitalNormedRing D] [NormedSpace ℂ J] [NormedSpace ℂ E]
    [NormedSpace ℂ D] [IsScalarTower ℂ J J] [SMulCommClass ℂ J J]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] where
  incl : J →ₙₐ[ℂ] E
  quot : E →ₙₐ[ℂ] D
  embedding : Topology.IsEmbedding incl
  continuous_quot : Continuous quot
  zero : ∀ f, quot (incl f) = 0
  lift : ∀ f, quot f = 0 → ∃ g, incl g = f
  sectionMap : D → E
  continuous_sectionMap : Continuous sectionMap
  section_zero : sectionMap 0 = 0
  section_right_inv : ∀ g, quot (sectionMap g) = g

theorem LinearSplitData.vanish {J E D : Type*} [NonUnitalNormedRing J]
    [NonUnitalNormedRing E] [NonUnitalNormedRing D] [NormedSpace ℂ J] [NormedSpace ℂ E]
    [NormedSpace ℂ D] [IsScalarTower ℂ J J] [SMulCommClass ℂ J J]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
    [CompleteSpace E] (d : LinearSplitData J E D) (j : ℤ)
    (hJ : TrivialK J j) (hD : TrivialK D j) : TrivialK E j :=
  subsingleton_nonUnitalK_of_linearSplit d.incl d.quot d.embedding d.continuous_quot
    d.zero d.lift d.sectionMap d.continuous_sectionMap d.section_zero d.section_right_inv j
      hJ.subsingletonK hD.subsingletonK

private def buildSplit (hanti : ∀ {S T : Finset Q}, S ⊆ T → 𝒜 T ≤ 𝒜 S)
    (sh : Shape Q) (q : Q) (hp : q ∉ sh.pin) (h0 : 0 < sh.θ q) (h1 : sh.θ q < 1) :
    LinearSplitData (sections 𝒜 (sh.splitHigh q)) (sections 𝒜 sh) (sections 𝒜 (sh.splitLow q)) := by
  have hi : ∀ f ∈ sections 𝒜 (sh.splitHigh q), f.comp (rhoMap q (sh.θ q)) ∈ sections 𝒜 sh :=
    fun _ hf => rho_mem hanti hp rfl h0 h1 hf
  have hq : ∀ f ∈ sections 𝒜 sh, f.comp (psiMap q (sh.θ q)) ∈ sections 𝒜 (sh.splitLow q) :=
    fun _ hf => psi_mem hanti hp rfl h0 h1 hf
  let i : sections 𝒜 (sh.splitHigh q) →ₙₐ[ℂ] sections 𝒜 sh := precomp _ hi
  let r : sections 𝒜 sh →ₙₐ[ℂ] sections 𝒜 (sh.splitLow q) := precomp _ hq
  let s : sections 𝒜 (sh.splitLow q) → sections 𝒜 sh :=
    fun g => ⟨scaleComp (chiMap q (sh.θ q)) (psiInv q (sh.θ q)) g.1,
      section_mem hanti hp rfl h0 g.2⟩
  have hiEmb : Topology.IsEmbedding i :=
    isEmbedding_precomp (rhoMap q (sh.θ q)) (phiMap q (sh.θ q)) (rhoMap_phiMap h0 h1) hi
  have hrCont : Continuous r := continuous_precomp' _ hq
  have hz : ∀ f, r (i f) = 0 := by
    intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change f.1 (rhoMap q (sh.θ q) (psiMap q (sh.θ q) x)) = 0
    apply (mem_sections.mp f.2).2.1
    refine Or.inl ⟨q, hp, Or.inl (unit_eq_zero (rhoMap_self_eq_zero h1 ?_))⟩
    rw [psiMap_self h0 h1]
    nlinarith [(x q).2.2]
  have hl : ∀ f, r f = 0 → ∃ g, i g = f := by
    intro f hf
    have hf' : f.1.comp (psiMap q (sh.θ q)) = 0 :=
      congrArg Subtype.val hf
    refine ⟨⟨f.1.comp (phiMap q (sh.θ q)), lift_mem hanti hp rfl h0 h1 f.2 hf'⟩, ?_⟩
    exact Subtype.ext (lift_eq h0 h1 hf')
  have hsCont : Continuous s :=
    ((continuous_scaleComp (chiMap q (sh.θ q)) (psiInv q (sh.θ q))).comp
      continuous_subtype_val).subtype_mk _
  have hs₀ : s 0 = 0 := Subtype.ext (scaleComp_zero _ _)
  have hsr : ∀ g, r (s g) = g := by
    intro g
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change scaleComp (chiMap q (sh.θ q)) (psiInv q (sh.θ q)) g.1
      (psiMap q (sh.θ q) x) = g.1 x
    rw [scaleComp_apply, chiMap_psiMap h0 h1, psiInv_psiMap h0 h1]
    simp
  exact ⟨i,r,hiEmb,hrCont,hz,hl,s,hsCont,hs₀,hsr⟩

theorem stepSplit [CompleteSpace E] (h𝒜c : ∀ S, IsClosed (𝒜 S : Set E))
    (hanti : ∀ {S T : Finset Q}, S ⊆ T → 𝒜 T ≤ 𝒜 S) (sh : Shape Q) (q : Q)
    (hp : q ∉ sh.pin) (h0 : 0 < sh.θ q) (h1 : sh.θ q < 1) (j : ℤ)
    (hI : TrivialK (sections 𝒜 (sh.splitHigh q)) j)
    (hQ : TrivialK (sections 𝒜 (sh.splitLow q)) j) :
    TrivialK (sections 𝒜 sh) j := by
  let _ : CompleteSpace (sections 𝒜 sh) := completeSpace_sections h𝒜c sh
  exact (buildSplit (𝒜 := 𝒜) hanti sh q hp h0 h1).vanish j hI hQ

end Bost.Graph.Cells
