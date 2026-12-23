module

public import Bost.KK.Associativity.LinkingCreationContinuity
public import Bost.KK.Existence.Separable

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B C D : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [CompleteSpace D] [SeparableSpace D]
  [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [Fact (IsCStar 𝕜 D)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]

universe w

namespace SkandalisLinkingInput

variable {c : Uniqueness.Cyc.{w} α β} {d : Uniqueness.Cyc.{w} β γ} {b : Uniqueness.Cyc.{w} γ δ}
    {v : Uniqueness.Cyc.{w} α γ} {w : Uniqueness.Cyc.{w} β δ} {f : Uniqueness.Cyc.{w} α δ}
  (I : SkandalisLinkingInput c d b v w f)


local notation "M" => f.E.hilbert
local notation "N" => w.E.hilbert
local notation "P" => b.E.hilbert
local notation "H" => sumModule (sumModule M N) P
local notation "diag" => diag3 M N P


omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [SeparableSpace D] [δ.PreservesStar] [δ.StronglyContinuous] in
private theorem sumEquivariant_stronglyContinuous (E F : EquivariantHilbertModule δ)
    (hE : E.StronglyContinuous) (hF : F.StronglyContinuous) : (sumEquivariant E F).StronglyContinuous :=
  ⟨fun x => (sumCoordL E.hilbert F.hilbert).symm.continuous.comp
    ((hE.continuous_orbit x.1).prodMk (hF.continuous_orbit x.2))⟩

instance : I.E.StronglyContinuous :=
  sumEquivariant_stronglyContinuous (sumEquivariant f.E w.E) b.E
    (sumEquivariant_stronglyContinuous f.E w.E f.continuous_module w.continuous_module) b.continuous_module

local instance separableSumModule {M₀ N₀ : HilbertModule 𝕜 D} [SeparableSpace M₀.V] [SeparableSpace N₀.V] :
    SeparableSpace (sumModule M₀ N₀).V :=
  (sumCoordL M₀ N₀).symm.surjective.denseRange.separableSpace (sumCoordL M₀ N₀).symm.continuous

instance : SeparableSpace I.E.hilbert.V := by
  let : SeparableSpace (M).V := (M).separableSpace_of_generalCountablyGenerated f.countablyGenerated
  let : SeparableSpace (N).V := (N).separableSpace_of_generalCountablyGenerated w.countablyGenerated
  let : SeparableSpace (P).V := (P).separableSpace_of_generalCountablyGenerated b.countablyGenerated
  change SeparableSpace (H).V
  infer_instance

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem translate_diag (g : G) (a : (M).adjointable) (b' : (N).adjointable) (c' : (P).adjointable) :
    I.E.translate g (diag a b' c') = diag (f.E.translate g a) (w.E.translate g b') (b.E.translate g c') := by
  apply Subtype.ext
  ext x
  apply SumSpace.ext
  · apply SumSpace.ext <;> rfl
  · rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]
    [CStarRing A] [StarModule 𝕜 A] in
theorem T₀_translate (g : G) (x : c.E.hilbert.V) :
    I.E.translate g (I.T₀ x)=I.T₀ (c.E.act g x) := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · change f.E.act g (I.Tf x (w.E.act g⁻¹ z.1.2))=I.Tf (c.E.act g x) z.1.2
      rw [I.hf.2.2.2.2.1 g x (w.E.act g⁻¹ z.1.2),w.E.act_inv]
    · change w.E.act g 0=0; rw [map_zero]
  · change b.E.act g 0=0; rw [map_zero]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]
    [CStarRing A] [StarModule 𝕜 A] in
theorem T₁_translate (g : G) (x : v.E.hilbert.V) :
    I.E.translate g (I.T₁ x)=I.T₁ (v.E.act g x) := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · change f.E.act g (I.T x (b.E.act g⁻¹ z.2))=I.T (v.E.act g x) z.2
      rw [I.hG,b.E.act_inv]
    · change w.E.act g 0=0; rw [map_zero]
  · change b.E.act g 0=0; rw [map_zero]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]
    [CStarRing A] [StarModule 𝕜 A] in
theorem T₀_orbit (x : c.E.hilbert.V) : Continuous fun g : G => I.E.translate g (I.T₀ x) :=
  (I.T₀_continuous.comp (c.continuous_module.continuous_orbit x)).congr fun g => (I.T₀_translate g x).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]
    [CStarRing A] [StarModule 𝕜 A] in
theorem T₁_orbit (x : v.E.hilbert.V) : Continuous fun g : G => I.E.translate g (I.T₁ x) :=
  (I.T₁_continuous.comp (v.continuous_module.continuous_orbit x)).congr fun g => (I.T₁_translate g x).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem π_continuous : Continuous I.π := by
  apply diag3_continuous M N P _ _ _ _ continuous_const continuous_const
  apply Continuous.subtype_mk
  exact AddMonoidHomClass.continuous_of_bound f.representation 1 (fun a => by rw [one_mul]; exact f.representation_bound a)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem π_translate (g : G) (a : A) : I.E.translate g (I.π a)=I.π (α g a) := by
  unfold π
  rw [I.translate_diag]
  have h : f.E.translate g (repAdj f.toKasparovCycle a)=repAdj f.toKasparovCycle (α g a) :=
    Subtype.ext (f.representation_equivariant g a)
  rw [h,show w.E.translate g 0=0 from Subtype.ext (map_zero _),show b.E.translate g 0=0 from Subtype.ext (map_zero _)]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem π_orbit (a : A) : Continuous fun g : G => I.E.translate g (I.π a) :=
  (I.π_continuous.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a)).congr fun g => (I.π_translate g a).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Γ_orbit : Continuous fun g : G => I.E.translate g I.Γ := by
  apply continuous_const.congr
  intro g
  unfold Γ
  rw [I.translate_diag,f.grading_equivariant,w.grading_equivariant,b.grading_equivariant]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem e₀_orbit : Continuous fun g : G => I.E.translate g I.e₀ := by
  apply continuous_const.congr
  intro g
  unfold e₀
  rw [I.translate_diag,f.E.translate_one_generic,
    show w.E.translate g 0=0 from Subtype.ext (map_zero _),show b.E.translate g 0=0 from Subtype.ext (map_zero _)]



omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]
    [CStarRing A] in
theorem X_translate (g : G) : I.E.translate g I.X=diag (I.ampC (c.E.translate g c.operator)) 0 0 := by
  unfold X
  rw [I.translate_diag,show f.E.translate g (I.ampC c.operator)=_ from
    ampHom_translate I.hf.1 I.hf.2.1 I.hf.2.2.2.2.1 g c.operator,
    show w.E.translate g 0=0 from Subtype.ext (map_zero _),show b.E.translate g 0=0 from Subtype.ext (map_zero _)]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]
    [CStarRing A] in
theorem Y_translate (g : G) :
    I.E.translate g I.Y=diag (I.ampV (v.E.translate g v.operator)) (I.ampD (d.E.translate g d.operator)) 0 := by
  unfold Y
  rw [I.translate_diag,show f.E.translate g (I.ampV v.operator)=_ from ampHom_translate I.hI I.hD I.hG g v.operator,
    show w.E.translate g (I.ampD d.operator)=_ from ampHom_translate I.hw.1 I.hw.2.1 I.hw.2.2.2.2.1 g d.operator,
    show b.E.translate g 0=0 from Subtype.ext (map_zero _)]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Z_translate (g : G) :
    I.E.translate g I.Z=diag (f.E.translate g f.operator) (w.E.translate g w.operator) (b.E.translate g b.operator) :=
  I.translate_diag _ _ _ _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]
    [CStarRing A] in
theorem X_orbit (hc : Continuous fun g : G => c.E.translate g c.operator) :
    Continuous fun g : G => I.E.translate g I.X :=
  (diag3_continuous M N P _ _ _ ((ampHom_continuous I.hf.1 I.hf.2.1).comp hc) continuous_const continuous_const).congr
    fun g => (I.X_translate g).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]
    [CStarRing A] in
theorem Y_orbit (hv : Continuous fun g : G => v.E.translate g v.operator)
    (hd : Continuous fun g : G => d.E.translate g d.operator) :
    Continuous fun g : G => I.E.translate g I.Y :=
  (diag3_continuous M N P _ _ _ ((ampHom_continuous I.hI I.hD).comp hv)
    ((ampHom_continuous I.hw.1 I.hw.2.1).comp hd) continuous_const).congr fun g => (I.Y_translate g).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Z_orbit (hf : Continuous fun g : G => f.E.translate g f.operator)
    (hw : Continuous fun g : G => w.E.translate g w.operator)
    (hb : Continuous fun g : G => b.E.translate g b.operator) :
    Continuous fun g : G => I.E.translate g I.Z :=
  (diag3_continuous M N P _ _ _ hf hw hb).congr fun g => (I.Z_translate g).symm

end SkandalisLinkingInput

end Bost.KK.Associativity
