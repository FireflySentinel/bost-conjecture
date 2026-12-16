import Bost.DL.Face
import Bost.DL.Product
import Bost.DL.BarMap
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


open ContinuousMap
namespace Chain
variable (J : Chain G ι)

omit [Fintype ι] in
theorem endpoints (u : J.times) :
    ∃ l r : J.Vertex, ∀ D : J.Vertex, l.1 ≤ D.1 ∧ D.1 ≤ r.1 := by
  obtain ⟨a,ha⟩ := u.2.1
  have hn : J.1.Nonempty := ⟨a,a.2⟩
  obtain ⟨l,hl,hl'⟩ := J.2.1.exists_minimalFor Diagram.arrows _ hn
  obtain ⟨r,hr,hr'⟩ := J.2.1.exists_maximalFor Diagram.arrows _ hn
  refine ⟨⟨l,hl⟩,⟨r,hr⟩,fun D => ⟨?_,?_⟩⟩
  · exact (J.2.2 l hl D D.2).elim id (hl' D.2)
  · exact (J.2.2 D D.2 r hr).elim id (hr' D.2)

/-- The coefficient comes from the initial vertex, and the fixed points from
the terminal vertex. -/
def endpointData (l r : J.Vertex) (h : ∀ D : J.Vertex, l.1 ≤ D.1 ∧ D.1 ≤ r.1) :
    (J.face (𝕜 := 𝕜)) ≃ₜ Weight (EFin G) r.1 × Coeff 𝕜 l.1 where
  toFun p := (⟨p.1.1.1,(Set.mem_iInter.mp p.2 r).1⟩,⟨p.1.1.2,(Set.mem_iInter.mp p.2 l).2⟩)
  invFun y := ⟨⟨(y.1.1,y.2.1),y.2.2.trans (Set.Subset.trans (h l).2 y.1.2)⟩,
    Set.mem_iInter.mpr fun D => ⟨Set.Subset.trans (h D).2 y.1.2,y.2.2.trans (h D).1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (continuous_subtype_val.comp continuous_subtype_val).fst.subtype_mk _
    · exact (continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)

def orbitFace (l r : J.Vertex) (h : ∀ D : J.Vertex, l.1 ≤ D.1 ∧ D.1 ≤ r.1) :
    (J.face (𝕜 := 𝕜)) ≃ₜ Diagram.Weights (EFin G) r.1 × Diagram.Factors 𝕜 l.1 :=
  (J.endpointData l r h).trans (r.1.fixedWeight.prodCongr l.1.coeffHomeo)

def projection : SimplicialBar 𝕜 G ι ≃ₕ ProperPoint 𝕜 G ι :=
  simplicialHomeo.toHomotopyEquiv.trans properResolution.equiv

end Chain
end Bost.DL
