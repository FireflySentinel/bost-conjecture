module

public import Bost.Graph.Cells.Defs
public import Bost.Graph.Reduction
public import Bost.Analytic.LinearSplitNonUnitalK
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public section

noncomputable section
open scoped Classical unitInterval
open Bost.Analytic

namespace Bost.Graph.Cells

universe v

section Retract

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B]

theorem subsingleton_of_retract (f : A →ₙₐ[ℂ] B) (g : B →ₙₐ[ℂ] A) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a, g (f a) = a) (j : ℤ)
    (hB : Subsingleton (NonUnitalK ℂ («I» := B) j)) : Subsingleton (NonUnitalK ℂ («I» := A) j) := by
  have hgf : g.comp f = NonUnitalAlgHom.id ℂ A := NonUnitalAlgHom.ext h
  have hc : Continuous (NonUnitalAlgHom.id ℂ A) := continuous_id
  have hx (x : NonUnitalK ℂ («I» := A) j) : x = 0 := by
    have e := nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)
    rw [nonUnitalKComparisonMap_congr j hgf (hg.comp hf) hc, nonUnitalKComparisonMap_id] at e
    have ex := congrArg (fun φ => φ x) e
    simp only [AddMonoidHom.id_apply, AddMonoidHom.comp_apply] at ex
    rw [ex, Subsingleton.elim (nonUnitalKComparisonMap f hf j x) 0, map_zero]
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

theorem trivialK_of_retract (f : A →ₙₐ[ℂ] B) (g : B →ₙₐ[ℂ] A) (hf : Continuous f)
    (hg : Continuous g) (hfg : ∀ a, g (f a) = a) (j : ℤ) (h : TrivialK B j) : TrivialK A j :=
  subsingleton_of_retract f g hf hg hfg j h.subsingletonK

end Retract

theorem trivialK_of_subsingleton {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Subsingleton A] (j : ℤ) : TrivialK A j :=
  subsingleton_nonUnitalK_of_subsingleton j

def ind (P : Prop) (c : ℕ) : ℕ := if P then c else 0

structure Shape (Q : Type) where
  θ : Q → ℝ
  pin : Finset Q
  open1 : Finset Q
  zr : Option (Finset Q)

namespace Shape

variable {Q : Type} [Fintype Q] [DecidableEq Q] (sh : Shape Q)

def proj (x : Q → I) : Q → I := fun q => if q ∈ sh.pin then 1 else x q

omit [Fintype Q] in
theorem continuous_proj : Continuous sh.proj :=
  continuous_pi fun q => by
    unfold proj
    split_ifs
    · exact continuous_const
    · exact continuous_apply q

omit [Fintype Q] in
theorem proj_proj (x : Q → I) : sh.proj (sh.proj x) = sh.proj x := by
  funext q
  unfold proj
  split_ifs <;> rfl

omit [Fintype Q] in
theorem proj_apply_of_notMem (x : Q → I) {q : Q} (hq : q ∉ sh.pin) : sh.proj x q = x q := by
  simp [proj, hq]

def act (x : Q → I) : Finset Q := Finset.univ.filter fun q => sh.θ q ≤ (sh.proj x q : ℝ)

theorem mem_act {x : Q → I} {q : Q} : q ∈ sh.act x ↔ sh.θ q ≤ (sh.proj x q : ℝ) := by
  simp [act]

def Vanish (x : Q → I) : Prop :=
  (∃ q, q ∉ sh.pin ∧ (x q = 0 ∨ (x q = 1 ∧ q ∉ sh.open1))) ∨
    (∃ Z, sh.zr = some Z ∧ ∀ q ∈ Z, (sh.proj x q : ℝ) ≤ sh.θ q)

def WF : Prop := ∀ q ∈ sh.open1, q ∉ sh.pin → 1 ≤ sh.θ q ∧ ∀ Z, sh.zr = some Z → q ∉ Z

def InZ (q : Q) : Prop := ∃ Z, sh.zr = some Z ∧ q ∈ Z

def weight (q : Q) : ℕ :=
  ind (q ∉ sh.pin) (1 + ind (sh.θ q = 1 ∧ q ∉ sh.open1) 2 + ind (sh.InZ q) 4 +
    ind (q ∈ sh.open1) 8 + ind (q ∉ sh.open1 ∧ 0 < sh.θ q ∧ sh.θ q < 1) 16)

def measure : ℕ := ∑ q, sh.weight q

def pinAt (q : Q) : Shape Q := { sh with pin := insert q sh.pin }

end Shape

section Sections

variable {Q : Type} [Fintype Q] [DecidableEq Q]
  {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E] {𝒜 : Finset Q → NonUnitalSubalgebra ℂ E}

def sections (𝒜 : Finset Q → NonUnitalSubalgebra ℂ E) (sh : Shape Q) : NonUnitalSubalgebra ℂ C(Q → I, E) where
  carrier := {f | (∀ x, f (sh.proj x) = f x) ∧ (∀ x, sh.Vanish x → f x = 0) ∧
    ∀ x, f x ∈ 𝒜 (sh.act x)}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl, fun _ => (𝒜 _).zero_mem⟩
  add_mem' {f g} hf hg := ⟨fun x => by simp [hf.1 x, hg.1 x],
    fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx],
    fun x => (𝒜 _).add_mem (hf.2.2 x) (hg.2.2 x)⟩
  mul_mem' {f g} hf hg := ⟨fun x => by simp [hf.1 x, hg.1 x],
    fun x hx => by simp [hf.2.1 x hx],
    fun x => (𝒜 _).mul_mem (hf.2.2 x) (hg.2.2 x)⟩
  smul_mem' c f hf := ⟨fun x => by simp [hf.1 x],
    fun x hx => by simp [hf.2.1 x hx],
    fun x => SMulMemClass.smul_mem c (hf.2.2 x)⟩

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem mem_sections {sh : Shape Q} {f : C(Q → I, E)} :
    f ∈ sections 𝒜 sh ↔ (∀ x, f (sh.proj x) = f x) ∧ (∀ x, sh.Vanish x → f x = 0) ∧
      ∀ x, f x ∈ 𝒜 (sh.act x) := Iff.rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem isClosed_sections (h𝒜 : ∀ S, IsClosed (𝒜 S : Set E)) (sh : Shape Q) :
    IsClosed (sections 𝒜 sh : Set C(Q → I, E)) := by
  have h : (sections 𝒜 sh : Set C(Q → I, E)) =
      (⋂ x, {f : C(Q → I, E) | f (sh.proj x) = f x}) ∩
        ((⋂ x, ⋂ (_ : sh.Vanish x), {f : C(Q → I, E) | f x = 0}) ∩
          ⋂ x, (fun f : C(Q → I, E) => f x) ⁻¹' (𝒜 (sh.act x) : Set E)) := by
    ext f
    simp only [SetLike.mem_coe, mem_sections, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_preimage]
  rw [h]
  refine (isClosed_iInter fun x => isClosed_eq (continuous_eval_const _)
    (continuous_eval_const _)).inter
    ((isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_iInter fun x => (h𝒜 _).preimage (continuous_eval_const _)))

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem completeSpace_sections [CompleteSpace E] (h𝒜 : ∀ S, IsClosed (𝒜 S : Set E))
    (sh : Shape Q) : CompleteSpace (sections 𝒜 sh) :=
  (isClosed_sections h𝒜 sh).completeSpace_coe

end Sections

def SuspendStep : Prop :=
  ∀ {Q : Type} [Fintype Q] [DecidableEq Q] {E : Type v} [NonUnitalNormedRing E] [NormedSpace ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [CompleteSpace E]
    (𝒜 : Finset Q → NonUnitalSubalgebra ℂ E), (∀ S, IsClosed (𝒜 S : Set E)) →
    ∀ (sh : Shape Q) (q : Q), q ∉ sh.pin → q ∉ sh.open1 → (sh.θ q ≤ 0 ∨ 1 < sh.θ q) →
      ¬ sh.InZ q →
      (∀ j : ℤ, TrivialK (sections 𝒜 (sh.pinAt q)) j) →
      ∀ j : ℤ, TrivialK (sections 𝒜 sh) j

end Bost.Graph.Cells
