module

public import Bost.Criterion.Simplicial.Complex
public import Bost.Criterion.Haar.ModelChange
public import Bost.Criterion.Haar.TopStage

@[expose] public noncomputable section

open CategoryTheory Set Topology
open scoped Classical

namespace Bost.Simplicial

open KK Statement Analytic LocallyCompact Criterion.Haar Criterion.Haar.Top

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A : Obj.{u} 𝕜 G}
  {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
  {X' : Type u} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MulAction G X'] [ContinuousSMul G X'] [ProperSMul G X']
  {X'' : Type u} [TopologicalSpace X''] [T2Space X''] [LocallyCompactSpace X'']
  [SecondCountableTopology X''] [MulAction G X''] [ContinuousSMul G X''] [ProperSMul G X'']

local notation "I" => unitInterval

attribute [local instance] Top.group

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [ContinuousSMul G X] [T2Space X']
  [LocallyCompactSpace X'] [SecondCountableTopology X'] [ContinuousSMul G X']
  [IsTopologicalGroup G] [ProperSMul G X] in
theorem exists_stageMap (Y : CocompactSubspace G X) (φ : C(Y,X'))
    (hφ : ∀ (g : G) (y : Y), φ (g • y) = g • φ y) (W : CocompactSubspace G X') :
    ∃ (Z : CocompactSubspace G X') (f : StageMap Y Z), W ≤ Z ∧ ∀ y, (f.map y : X') = φ y := by
  obtain ⟨V,hV⟩ := StageMap.exists_target (φ.comp (⟨Prod.snd,continuous_snd⟩ : C(I × Y,Y)))
    (fun _ => hφ)
  have hm (y : Y) : φ y ∈ V ⊔ W := (show V ≤ V ⊔ W from le_sup_left) (hV (0,y))
  exact ⟨V ⊔ W,⟨⟨fun y => ⟨φ y,hm y⟩,φ.continuous.subtype_mk _⟩,
    fun g y => Subtype.ext (hφ g y)⟩,le_sup_right,fun _ => rfl⟩

variable (φ : C(X,X')) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)

def onStage (Y : CocompactSubspace G X) : C(Y,X') :=
  φ.comp ⟨Subtype.val,continuous_subtype_val⟩

include hφ in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [ContinuousSMul G X] [T2Space X']
  [LocallyCompactSpace X'] [SecondCountableTopology X'] [ContinuousSMul G X']
  [IsTopologicalGroup G] [ProperSMul G X] in
theorem exists_pushStage (Y : CocompactSubspace G X) :
    ∃ (Z : CocompactSubspace G X') (f : StageMap Y Z), ∀ y, (f.map y : X') = φ y.val := by
  have h : CocompactSubspace G X' :=
    ⟨∅,fun _ _ h => h,isClosed_empty,⟨∅,isCompact_empty,empty_subset _⟩⟩
  obtain ⟨Z,f,_,hf⟩ := exists_stageMap Y (onStage φ Y) (fun g y => hφ g y.val) h
  exact ⟨Z,f,hf⟩

def pushStage (A : Obj.{u} 𝕜 G) (Y : CocompactSubspace G X) :
    (spaceObj 𝕜 Y ⟶ A) →+ space X' A :=
  let h := exists_pushStage φ hφ Y
  let Z := h.choose
  let f := h.choose_spec.choose
  AddMonoidHom.mk' (fun x => stage Z A (ofHom f.pull ≫ x))
    fun x y => by rw [Preadditive.comp_add,map_add]

omit [ProperSMul G X] in
theorem pushStage_eq {Y : CocompactSubspace G X} {Z : CocompactSubspace G X'}
    (f : StageMap Y Z) (hf : ∀ y, (f.map y : X') = φ y.val) (x : spaceObj 𝕜 Y ⟶ A) :
    pushStage φ hφ A Y x = stage Z A (ofHom f.pull ≫ x) := by
  have key : ∀ (Z₁ Z₂ : CocompactSubspace G X') (f₁ : StageMap Y Z₁) (f₂ : StageMap Y Z₂),
      (∀ y, (f₁.map y : X') = φ y.val) → (∀ y, (f₂.map y : X') = φ y.val) →
      stage Z₁ A (ofHom f₁.pull ≫ x) = stage Z₂ A (ofHom f₂.pull ≫ x) := by
    intro Z₁ Z₂ f₁ f₂ h₁ h₂
    have hl : Z₁ ≤ Z₁ ⊔ Z₂ := le_sup_left
    have hr : Z₂ ≤ Z₁ ⊔ Z₂ := le_sup_right
    have he : f₁.thenMap (StageMap.inclusion hl) = f₂.thenMap (StageMap.inclusion hr) := by
      have k : (f₁.thenMap (StageMap.inclusion hl)).map =
          (f₂.thenMap (StageMap.inclusion hr)).map :=
        ContinuousMap.ext fun y => Subtype.ext ((h₁ y).trans (h₂ y).symm)
      exact congrArg (fun m : {m : C(Y,(Z₁ ⊔ Z₂ : CocompactSubspace G X')) //
          ∀ (g : G) (y : Y), m (g • y) = g • m y} =>
        (⟨m.val,m.prop⟩ : StageMap Y (Z₁ ⊔ Z₂)))
        (Subtype.ext (a1 := ⟨_,(f₁.thenMap (StageMap.inclusion hl)).equivariant⟩)
          (a2 := ⟨_,(f₂.thenMap (StageMap.inclusion hr)).equivariant⟩) k)
    have k := congrArg (fun m : StageMap Y (Z₁ ⊔ Z₂) => ofHom (m.pull (𝕜 := 𝕜))) he
    simp only [StageMap.pull_thenMap,StageMap.pull_inclusion] at k
    rw [step hl,step hr,← Category.assoc,← Category.assoc,k]
  exact key _ _ _ _ (exists_pushStage φ hφ Y).choose_spec.choose_spec hf

def push (A : Obj.{u} 𝕜 G) : space X A →+ space X' A :=
  fromStages (pushStage φ hφ A) (fun {Y W} h x => by
    obtain ⟨Z,f,hf⟩ := exists_pushStage φ hφ W
    rw [pushStage_eq φ hφ f hf,pushStage_eq φ hφ ((StageMap.inclusion h).thenMap f)
      (fun y => hf _),StageMap.pull_thenMap,StageMap.pull_inclusion,Category.assoc])

theorem push_stage {Y : CocompactSubspace G X} {Z : CocompactSubspace G X'}
    (f : StageMap Y Z) (hf : ∀ y, (f.map y : X') = φ y.val) (x : spaceObj 𝕜 Y ⟶ A) :
    push φ hφ A (stage Y A x) = stage Z A (ofHom f.pull ≫ x) :=
  pushStage_eq φ hφ f hf x

theorem push_comp (ψ : C(X',X'')) (hψ : ∀ (g : G) (x : X'), ψ (g • x) = g • ψ x)
    (x : space X A) :
    push ψ hψ A (push φ hφ A x) =
      push (ψ.comp φ) (fun g x => (congrArg ψ (hφ g x)).trans (hψ g _)) A x := by
  refine Top.induction (P := fun z => push ψ hψ A (push φ hφ A z) =
    push (ψ.comp φ) (fun g x => (congrArg ψ (hφ g x)).trans (hψ g _)) A z) ?_ x
  intro Y a
  obtain ⟨Z,f,hf⟩ := exists_pushStage φ hφ Y
  obtain ⟨W,g,hg⟩ := exists_pushStage ψ hψ Z
  rw [push_stage φ hφ f hf,push_stage ψ hψ g hg,
    push_stage (ψ.comp φ) _ (f.thenMap g) (fun y => (hg _).trans (congrArg ψ (hf y))),
    StageMap.pull_thenMap,Category.assoc]

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {V : Type} [MulAction G V] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]

instance properSMul_model (Z : Ambient G V) : ProperSMul G (S × Z.Space) := properSMul_prod

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] in
theorem isEGModel_prod {E : Ambient G V} (hS : IsEGModel G S)
    (hE : IsEGModel.{u} G (ULift.{u} E.Space)) : IsEGModel G (S × E.Space) := by
  intro Z _ _ _ _ _ _ _
  obtain ⟨⟨f,hf⟩,huf⟩ := hS Z
  obtain ⟨⟨e,he⟩,hue⟩ := hE Z
  let down : C(ULift.{u} E.Space,E.Space) := ⟨ULift.down,continuous_uliftDown⟩
  let up : C(E.Space,ULift.{u} E.Space) := ⟨ULift.up,continuous_uliftUp⟩
  refine ⟨⟨f.prodMk (down.comp e),fun g z => Prod.ext (hf g z) (congrArg ULift.down (he g z))⟩,
    fun k k' hk hk' => ?_⟩
  obtain ⟨H,hH⟩ := huf ((⟨Prod.fst,continuous_fst⟩ : C(S × E.Space,S)).comp k)
    ((⟨Prod.fst,continuous_fst⟩ : C(S × E.Space,S)).comp k')
    (fun g z => congrArg Prod.fst (hk g z)) (fun g z => congrArg Prod.fst (hk' g z))
  obtain ⟨F,hF⟩ := hue (up.comp ((⟨Prod.snd,continuous_snd⟩ : C(S × E.Space,E.Space)).comp k))
    (up.comp ((⟨Prod.snd,continuous_snd⟩ : C(S × E.Space,E.Space)).comp k'))
    (fun g z => congrArg (fun p => ULift.up p.2) (hk g z))
    (fun g z => congrArg (fun p => ULift.up p.2) (hk' g z))
  refine ⟨{ toContinuousMap := H.toContinuousMap.prodMk (down.comp F.toContinuousMap)
            map_zero_left := fun z => Prod.ext (H.apply_zero z)
              (congrArg ULift.down (F.apply_zero z))
            map_one_left := fun z => Prod.ext (H.apply_one z)
              (congrArg ULift.down (F.apply_one z)) },fun t g z => ?_⟩
  exact Prod.ext (hH t g z) (congrArg ULift.down (hF t g z))

variable (S) in
abbrev KtopZ (Z : Complex G V) (A : Obj.{u} 𝕜 G) := space (S × Z.Space) A

def modelInclusion {Z Z' : Ambient G V} (h : Z.faces ⊆ Z'.faces) :
    C(S × Z.Space,S × Z'.Space) :=
  (ContinuousMap.id S).prodMap (Ambient.inclusion h)

def extend {Z Z' : Complex G V} (h : Z ≤ Z') (A : Obj.{u} 𝕜 G) : KtopZ S Z A →+ KtopZ S Z' A :=
  push (modelInclusion (Z := Z.toAmbient) (Z' := Z'.toAmbient) h) (fun _ _ => rfl) A

def toModel (E : Ambient G V) {Z : Complex G V} (h : Z.faces ⊆ E.faces) (A : Obj.{u} 𝕜 G) :
    KtopZ S Z A →+ space (S × E.Space) A :=
  push (modelInclusion (Z := Z.toAmbient) h) (fun _ _ => rfl) A

theorem toModel_extend (E : Ambient G V) {Z Z' : Complex G V} (h : Z ≤ Z')
    (h' : Z'.faces ⊆ E.faces) (x : KtopZ S Z A) :
    toModel E h' A (extend h A x) = toModel E (Subset.trans h h') A x :=
  push_comp (modelInclusion (Z := Z.toAmbient) (Z' := Z'.toAmbient) h) _ _ _ x

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] in
theorem exists_subcomplex (E : Ambient G V) (X₀ : CocompactSubspace G (S × E.Space)) :
    ∃ Y : Complex G V, Y.faces ⊆ E.faces ∧
      ∀ z : X₀, z.val.2.val ∈ Y.toAmbient.points := by
  obtain ⟨C,hC,hcov⟩ := X₀.exists_isCompact_cover
  obtain ⟨W,hW⟩ := E.exists_vertices
    (hC.image (continuous_snd.comp continuous_subtype_val :
      Continuous fun z : X₀ => z.val.2))
  refine ⟨E.saturate W,E.saturate_subset W,fun z => ?_⟩
  obtain ⟨g,hg⟩ := hcov z
  refine E.mem_saturate z.val.2 g⁻¹ fun v hv => hW _ ⟨_,hg,rfl⟩ (g⁻¹ • v) ?_
  change z.val.2.val (g⁻¹⁻¹ • g⁻¹ • v) ≠ 0
  rwa [inv_inv,smul_inv_smul]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ContinuousSMul G S] [Countable V] in
theorem exists_restrictStage {E Y : Ambient G V} (h : Y.faces ⊆ E.faces)
    (X₀ : CocompactSubspace G (S × E.Space)) (hY : ∀ z : X₀, z.val.2.val ∈ Y.points)
    (W : CocompactSubspace G (S × Y.Space)) :
    ∃ (Q : CocompactSubspace G (S × Y.Space)) (q : StageMap X₀ Q), W ≤ Q ∧
      ∀ z : X₀, modelInclusion h (q.map z : S × Y.Space) = z.val := by
  let r : C(X₀,S × Y.Space) :=
    ⟨fun z => (z.val.1,⟨z.val.2.val,hY z⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  obtain ⟨Q,q,hW,hq⟩ := exists_stageMap X₀ r (fun _ _ => rfl) W
  refine ⟨Q,q,hW,fun z => ?_⟩
  rw [hq]
  rfl

theorem toModel_surjective (E : Ambient G V) (x : space (S × E.Space) A) :
    ∃ (Y : Complex G V) (h : Y.faces ⊆ E.faces) (y : KtopZ S Y A), toModel E h A y = x := by
  refine Top.induction (P := fun z => ∃ (Y : Complex G V) (h : Y.faces ⊆ E.faces)
    (y : KtopZ S Y A), toModel E h A y = z) ?_ x
  intro X₀ a
  obtain ⟨Y,h,hY⟩ := exists_subcomplex E X₀
  obtain ⟨Q,q,_,hq⟩ := exists_restrictStage (Y := Y.toAmbient) h X₀ hY
    ⟨∅,fun _ _ h => h,isClosed_empty,⟨∅,isCompact_empty,empty_subset _⟩⟩
  obtain ⟨X₁,p,hX,hp⟩ := exists_stageMap Q
    (onStage (modelInclusion (Z := Y.toAmbient) h) Q) (fun _ _ => rfl) X₀
  refine ⟨Y,h,stage Q A (ofHom q.pull ≫ a),?_⟩
  have he : q.thenMap p = StageMap.inclusion hX := by
    have k : (q.thenMap p).map = (StageMap.inclusion hX).map :=
      ContinuousMap.ext fun z => Subtype.ext ((hp (q.map z)).trans (hq z))
    cases hm : q.thenMap p
    cases hn : StageMap.inclusion hX
    rw [hm,hn] at k
    subst k
    rfl
  have k := congrArg (fun m : StageMap X₀ X₁ => ofHom (m.pull (𝕜 := 𝕜))) he
  simp only [StageMap.pull_thenMap,StageMap.pull_inclusion] at k
  refine (push_stage (modelInclusion (Z := Y.toAmbient) h) (fun _ _ => rfl) p hp _).trans ?_
  rw [← Category.assoc,k,← step hX]

theorem extend_eq_zero_of_toModel (E : Ambient G V) {Y : Complex G V} (h : Y.faces ⊆ E.faces)
    (x : KtopZ S Y A) (hx : toModel E h A x = 0) :
    ∃ (Y' : Complex G V) (k : Y ≤ Y'), Y'.faces ⊆ E.faces ∧ extend k A x = 0 := by
  revert hx
  refine Top.induction (P := fun z => toModel E h A z = 0 →
    ∃ (Y' : Complex G V) (k : Y ≤ Y'), Y'.faces ⊆ E.faces ∧ extend k A z = 0) ?_ x
  intro X₀ a ha
  obtain ⟨X₁,p₁,hp₁⟩ := exists_pushStage (modelInclusion (Z := Y.toAmbient) h)
    (fun _ _ => rfl) X₀
  obtain ⟨W,hW,hz⟩ := stage_zero (ofHom p₁.pull ≫ a)
    ((push_stage (modelInclusion (Z := Y.toAmbient) h) (fun _ _ => rfl) p₁ hp₁
      a).symm.trans ha)
  let p := p₁.thenMap (StageMap.inclusion hW)
  have hp : ofHom p.pull ≫ a = 0 := by
    rw [StageMap.pull_thenMap,StageMap.pull_inclusion,Category.assoc]
    exact hz
  have hps (z : X₀) : (p.map z : S × E.Space) = modelInclusion h z.val := hp₁ z
  obtain ⟨Y₁,h₁,hY₁⟩ := exists_subcomplex E W
  let Y' := Y.union Y₁
  have k : Y ≤ Y' := Y.le_union_left Y₁
  have h' : Y'.faces ⊆ E.faces := union_subset h h₁
  obtain ⟨Q,q,_,hq⟩ := exists_restrictStage (Y := Y'.toAmbient) h' W
    (fun z => by
      obtain ⟨h0,t,ht,ho,hsum⟩ := hY₁ z
      exact ⟨h0,t,Y.le_union_right Y₁ ht,ho,hsum⟩)
    ⟨∅,fun _ _ h => h,isClosed_empty,⟨∅,isCompact_empty,empty_subset _⟩⟩
  obtain ⟨T,i,hT,hi⟩ := exists_stageMap X₀
    (onStage (modelInclusion (Z := Y.toAmbient) (Z' := Y'.toAmbient) k) X₀) (fun _ _ => rfl) Q
  refine ⟨Y',k,h',?_⟩
  have he : i = p.thenMap (q.thenMap (StageMap.inclusion hT)) := by
    have m : i.map = (p.thenMap (q.thenMap (StageMap.inclusion hT))).map := by
      refine ContinuousMap.ext fun z => Subtype.ext ((hi z).trans ?_)
      have e := (hq (p.map z)).trans (hps z)
      change modelInclusion k z.val = (q.map (p.map z) : S × Y'.Space)
      refine Prod.ext (congrArg Prod.fst e).symm (Subtype.ext ?_)
      exact (congrArg (fun w : S × E.Space => w.2.val) e).symm
    cases hm : i
    cases hn : p.thenMap (q.thenMap (StageMap.inclusion hT))
    rw [hm,hn] at m
    subst m
    rfl
  have e := congrArg (fun m : StageMap X₀ T => ofHom (m.pull (𝕜 := 𝕜))) he
  simp only [StageMap.pull_thenMap] at e
  refine (push_stage (modelInclusion (Z := Y.toAmbient) (Z' := Y'.toAmbient) k)
    (fun _ _ => rfl) i hi a).trans ?_
  rw [e]
  simp only [Category.assoc,hp,Limits.comp_zero,map_zero]

def project (E : Ambient G V) (hS : IsEGModel G S) (hE : IsEGModel.{u} G (ULift.{u} E.Space))
    {Z : Complex G V} (h : Z.faces ⊆ E.faces) (A : Obj.{u} 𝕜 G) : KtopZ S Z A →+ space S A :=
  (modelEquiv (isEGModel_prod hS hE) hS A).toAddMonoidHom.comp (toModel E h A)

theorem project_extend (E : Ambient G V) (hS : IsEGModel G S)
    (hE : IsEGModel.{u} G (ULift.{u} E.Space)) {Z Z' : Complex G V} (k : Z ≤ Z')
    (h : Z'.faces ⊆ E.faces) (x : KtopZ S Z A) :
    project E hS hE h A (extend k A x) = project E hS hE (Subset.trans k h) A x :=
  congrArg (modelEquiv (isEGModel_prod hS hE) hS A) (toModel_extend E k h x)

theorem project_surjective (E : Ambient G V) (hS : IsEGModel G S)
    (hE : IsEGModel.{u} G (ULift.{u} E.Space)) (x : space S A) :
    ∃ (Y : Complex G V) (h : Y.faces ⊆ E.faces) (y : KtopZ S Y A),
      project E hS hE h A y = x := by
  obtain ⟨Y,h,y,hy⟩ := toModel_surjective E
    ((modelEquiv (isEGModel_prod hS hE) hS A).symm x)
  refine ⟨Y,h,y,?_⟩
  change modelEquiv (isEGModel_prod hS hE) hS A (toModel E h A y) = x
  rw [hy,AddEquiv.apply_symm_apply]

theorem extend_eq_zero_of_project (E : Ambient G V) (hS : IsEGModel G S)
    (hE : IsEGModel.{u} G (ULift.{u} E.Space)) {Y : Complex G V} (h : Y.faces ⊆ E.faces)
    (x : KtopZ S Y A) (hx : project E hS hE h A x = 0) :
    ∃ (Y' : Complex G V) (k : Y ≤ Y'), Y'.faces ⊆ E.faces ∧ extend k A x = 0 :=
  extend_eq_zero_of_toModel E h x
    ((modelEquiv (isEGModel_prod hS hE) hS A).injective (hx.trans (map_zero _).symm))

end Bost.Simplicial
