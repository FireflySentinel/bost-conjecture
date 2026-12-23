module

public import Bost.Proper.ProductCells
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

@[expose] public section

noncomputable section
open scoped Classical Topology
open TopologicalSpace

namespace Bost.Proper

universe u v w
variable {ι : Type u} {G : Type v} [Group G] {B : Type w} [TopologicalSpace B]

def Controlled (arrow : B → ι → G → ι → Prop) :=
  {p : (ι → Simplex G) × B // ∀ i g j, arrow p.2 i g j → p.1 i = g • p.1 j}

namespace Controlled

variable (arrow : B → ι → G → ι → Prop)

instance : TopologicalSpace (Controlled arrow) := inferInstanceAs (TopologicalSpace (Subtype _))
instance [T2Space B] : T2Space (Controlled arrow) := inferInstanceAs (T2Space (Subtype _))

def allowed (S : ProductCell ι G) : Set B :=
  {b | ∀ F ∈ S.val.sets, ∀ i g j, arrow b i g j →
    Layers.fiber i F = Flag.translate g (Layers.fiber j F)}

abbrev Cell (S : ProductCell ι G) := S.Points × allowed arrow S

def evaluateCell (S : ProductCell ι G) (p : Cell arrow S) : Controlled arrow :=
  ⟨(S.point p.1, p.2.val), fun i g j h => ((S.interior p.1).point_smul_iff i j g).mpr
    fun F hF => p.2.property F (S.val.active p.1 hF) i g j h⟩

theorem continuous_evaluateCell (S : ProductCell ι G) : Continuous (evaluateCell arrow S) :=
  ((S.continuous_point.comp continuous_fst).prodMk continuous_snd.subtype_val).subtype_mk _

theorem isClosed_allowed (S : ProductCell ι G) (h : ∀ i g j, IsClosed {b | ¬ arrow b i g j}) :
    IsClosed (allowed arrow S) := by
  unfold allowed
  simp only [Set.ofPred_forall]
  apply isClosed_iInter fun F => isClosed_iInter fun _ => ?_
  apply isClosed_iInter fun i => isClosed_iInter fun g => isClosed_iInter fun j => ?_
  by_cases he : Layers.fiber i F = Flag.translate g (Layers.fiber j F)
  · simp [he]
  · simpa [he] using h i g j

variable [Finite ι] [Nonempty ι]

omit [TopologicalSpace B] [Finite ι] [Nonempty ι] in
theorem allowed_of_positive (p : Controlled arrow) (S : ProductFlag ι G) (e : S.point = p.val.1) :
    p.val.2 ∈ allowed arrow (ProductCell.ofProductFlag S) := by
  intro F hF i g j h
  exact (S.point_smul_iff i j g).mp (by rw [e]; exact p.property i g j h) F hF

omit [TopologicalSpace B] in
theorem cover (p : Controlled arrow) : ∃ S q, evaluateCell arrow S q = p := by
  obtain ⟨S, hS⟩ := ProductFlag.point_surjective p.val.1
  refine ⟨ProductCell.ofProductFlag S, (ProductCell.coords S, ⟨p.val.2, allowed_of_positive arrow p S hS⟩), ?_⟩
  exact Subtype.ext (Prod.ext ((ProductCell.point_coords S).trans hS) rfl)

theorem continuous_comp_of_cells [T2Space B] (hc : ∀ i g j, IsClosed {b | ¬ arrow b i g j})
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Z]
    {f : Controlled arrow → Y} (hf : ∀ S, Continuous (f ∘ evaluateCell arrow S))
    {x : Z → Controlled arrow} (hx : Continuous x) : Continuous (f ∘ x) := by
  have hpos : Continuous fun z => (x z).val.1 := (continuous_fst.comp continuous_subtype_val).comp hx
  obtain ⟨C, hC⟩ := ProductCell.compact_cover hpos
  let K : Set B := Set.range fun z => (x z).val.2
  have hK : IsCompact K := isCompact_range ((continuous_snd.comp continuous_subtype_val).comp hx)
  let L (S : ProductCell ι G) := K ∩ allowed arrow S
  let beam (S : ProductCell ι G) (q : S.Points × L S) : Cell arrow S :=
    (q.1, ⟨q.2.val, q.2.property.2⟩)
  have hbeam (S : ProductCell ι G) : Continuous (beam S) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  apply continuous_iff_isClosed.mpr
  intro U hU
  let V := ⋃ S ∈ C, (evaluateCell arrow S ∘ beam S) '' ((f ∘ evaluateCell arrow S ∘ beam S) ⁻¹' U)
  have hV : IsClosed V := C.finite_toSet.isClosed_biUnion fun S _ => by
    letI : CompactSpace (L S) := isCompact_iff_compactSpace.mp
      (hK.of_isClosed_subset (hK.isClosed.inter (isClosed_allowed arrow S hc)) Set.inter_subset_left)
    exact (((hU.preimage ((hf S).comp (hbeam S))).isCompact.image
      ((continuous_evaluateCell arrow S).comp (hbeam S)))).isClosed
  have he : (f ∘ x) ⁻¹' U = x ⁻¹' V := by
    ext z
    constructor
    · intro hz
      obtain ⟨P, hP, hpos⟩ := hC z
      let S := ProductCell.ofProductFlag P
      let q : S.Points × L S := (ProductCell.coords P,
        ⟨(x z).val.2, ⟨⟨z, rfl⟩, allowed_of_positive arrow (x z) P hpos⟩⟩)
      have heq : evaluateCell arrow S (beam S q) = x z :=
        Subtype.ext (Prod.ext ((ProductCell.point_coords P).trans hpos) rfl)
      exact Set.mem_iUnion₂.mpr ⟨S, hP, q,
        show f (evaluateCell arrow S (beam S q)) ∈ U by rw [heq]; exact hz, heq⟩
    · intro hz
      obtain ⟨S, _, q, hq, heq⟩ := Set.mem_iUnion₂.mp hz
      exact show f (x z) ∈ U by rw [← heq]; exact hq
  rw [he]
  exact hV.preimage hx

def Realization := Quotient (Setoid.ker fun p : Σ S, Cell arrow S => evaluateCell arrow p.1 p.2)

instance : TopologicalSpace (Realization arrow) := inferInstanceAs (TopologicalSpace (Quotient _))

def realize (S : ProductCell ι G) (p : Cell arrow S) : Realization arrow := Quotient.mk _ ⟨S, p⟩

omit [Finite ι] [Nonempty ι] in
theorem continuous_realize (S : ProductCell ι G) : Continuous (realize arrow S) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

omit [TopologicalSpace B] in
omit [Finite ι] [Nonempty ι] in
theorem realize_eq_iff {S T : ProductCell ι G} (p : Cell arrow S) (q : Cell arrow T) :
    realize arrow S p = realize arrow T q ↔
      S.interior p.1 = T.interior q.1 ∧ p.2.val = q.2.val := by
  constructor
  · intro h
    have he := Quotient.exact h
    change evaluateCell arrow S p = evaluateCell arrow T q at he
    exact ⟨ProductFlag.point_injective (congrArg (fun r : Controlled arrow => r.val.1) he),
      congrArg (fun r : Controlled arrow => r.val.2) he⟩
  · rintro ⟨h₁, h₂⟩
    apply Quotient.sound
    change evaluateCell arrow S p = evaluateCell arrow T q
    exact Subtype.ext (Prod.ext (congrArg ProductFlag.point h₁) h₂)

def evaluationEquiv : Realization arrow ≃ Controlled arrow := by
  let eval (p : Σ S, Cell arrow S) := evaluateCell arrow p.1 p.2
  have he : Function.Surjective eval := fun p => by
    obtain ⟨S, q, h⟩ := cover arrow p
    exact ⟨⟨S, q⟩, h⟩
  exact Equiv.ofBijective (Quotient.lift eval fun _ _ h => h) ⟨
    fun p q h => Quotient.inductionOn₂ p q (fun _ _ h' => Quotient.sound h') h,
    fun p => by obtain ⟨q, hq⟩ := he p; exact ⟨Quotient.mk _ q, hq⟩⟩

@[simp] theorem evaluationEquiv_realize (S : ProductCell ι G) (p : Cell arrow S) :
    evaluationEquiv arrow (realize arrow S p) = evaluateCell arrow S p := rfl

theorem continuous_evaluationEquiv : Continuous (evaluationEquiv arrow) := by
  refine continuous_quot_lift _ ?_
  exact continuous_sigma_iff.mpr (continuous_evaluateCell arrow)

theorem continuous_inverse_compact [T2Space B] (hc : ∀ i g j, IsClosed {b | ¬ arrow b i g j})
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {x : Z → Controlled arrow}
    (hx : Continuous x) : Continuous ((evaluationEquiv arrow).symm ∘ x) := by
  apply continuous_comp_of_cells arrow hc _ hx
  intro S
  refine (continuous_realize arrow S).congr fun p => ?_
  exact (Equiv.symm_apply_apply (evaluationEquiv arrow) (realize arrow S p)).symm

def evaluationHomeomorph [T2Space B] (hc : ∀ i g j, IsClosed {b | ¬ arrow b i g j})
    [UCompactlyGeneratedSpace.{max u v w} (Controlled arrow)] : Realization arrow ≃ₜ Controlled arrow where
  toEquiv := evaluationEquiv arrow
  continuous_toFun := continuous_evaluationEquiv arrow
  continuous_invFun := continuous_from_uCompactlyGeneratedSpace _ fun _ f =>
    continuous_inverse_compact arrow hc f.continuous

theorem compact_probe_continuous {X : Type*} [TopologicalSpace X]
    (S : CompHaus.{u}) (f : C(S, X)) : Continuous[inferInstance, compactlyGenerated.{u} X] f := by
  change Continuous[inferInstance, compactlyGenerated.{u} X] (fun x => f x)
  let eval : (Σ (i : (S : CompHaus.{u}) × C(S, X)), i.fst) → X := fun ⟨⟨_, i⟩, s⟩ => i s
  have hc : Continuous[inferInstance, compactlyGenerated.{u} X] eval := continuous_coinduced_rng
  let j : (T : CompHaus.{u}) × C(T, X) := ⟨S, f⟩
  have hj : Continuous (fun x : S => (⟨j, x⟩ : Σ (i : (T : CompHaus.{u}) × C(T, X)), i.fst)) :=
    @continuous_sigmaMk ((T : CompHaus.{u}) × C(T, X)) (fun i => i.fst)
      (fun i => inferInstanceAs (TopologicalSpace i.fst)) j
  exact @Continuous.comp S _ X inferInstance inferInstance (compactlyGenerated.{u} X)
    _ eval hc hj

def evaluationKHomeomorph [T2Space B] (hc : ∀ i g j, IsClosed {b | ¬ arrow b i g j}) :
    @Homeomorph (Realization arrow) (Controlled arrow)
      (compactlyGenerated.{max u v w} _) (compactlyGenerated.{max u v w} _) := by
  refine @Homeomorph.mk _ _ (compactlyGenerated.{max u v w} (Realization arrow))
    (compactlyGenerated.{max u v w} (Controlled arrow)) (evaluationEquiv arrow) ?_ ?_
  · exact @continuous_from_compactlyGenerated _ _ inferInstance
      (compactlyGenerated.{max u v w} (Controlled arrow)) _ fun S f =>
      compact_probe_continuous S ⟨_, (continuous_evaluationEquiv arrow).comp f.continuous⟩
  · exact @continuous_from_compactlyGenerated _ _ inferInstance
      (compactlyGenerated.{max u v w} (Realization arrow)) _ fun S f =>
      compact_probe_continuous S ⟨_, continuous_inverse_compact arrow hc f.continuous⟩

end Controlled

end Bost.Proper
