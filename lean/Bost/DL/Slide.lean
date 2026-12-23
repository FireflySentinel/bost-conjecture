module

public import Bost.DL.Lift

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

open scoped Matrix.Norms.Operator

namespace Smoothing
open Classical
variable (S : Smoothing 𝕜 G ι)

def segment (s : I) (p q : Mat 𝕜 G ι) := p + (s : ℝ) • (q-p)

theorem almost {p q : Mat 𝕜 G ι} (s : I) (hp : p*p = p) (hq : Small p q) :
    4 * ‖segment s p q - segment s p q * segment s p q‖ < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_segment_le hp s.2.1 s.2.2) (by norm_num)) hq

def slide (s : I) (p : FinPair 𝕜 G ι) : Pair 𝕜 G ι :=
  ⟨(idemFix (segment s p.1.1.1 (S.b p).1),idemFix (segment s p.1.1.2 (S.b p).2)),
    idemFix_mul_self (almost _ p.1.2.1 (S.small p).1.1),
    idemFix_mul_self (almost _ p.1.2.2 (S.small p).1.2)⟩

theorem continuous_slide : Continuous fun z : I × FinPair 𝕜 G ι => S.slide z.1 z.2 := by
  have hc : Continuous fun z : I × FinPair 𝕜 G ι => z.2.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hs : Continuous fun z : I × FinPair 𝕜 G ι => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hb := S.b.continuous.comp (continuous_snd (X := I))
  apply Continuous.subtype_mk
  exact (continuous_idemFix_matrix (hc.fst.add (hs.smul (hb.fst.sub hc.fst)))
    (fun z => almost _ z.2.1.2.1 (S.small z.2).1.1)).prodMk
    (continuous_idemFix_matrix (hc.snd.add (hs.smul (hb.snd.sub hc.snd)))
    (fun z => almost _ z.2.1.2.2 (S.small z.2).1.2))

theorem slide_zero (p : FinPair 𝕜 G ι) : S.slide 0 p = p.1 := by
  apply Subtype.ext
  simp [slide,segment,idemFix_of_idem p.1.2.1,idemFix_of_idem p.1.2.2]

theorem slide_diag (s : I) (p : FinPair 𝕜 G ι) (h : p.1.1.1 = p.1.1.2) :
    (S.slide s p).1.1 = (S.slide s p).1.2 := by
  simp only [slide,h,(S.small p).2 h]

theorem ctrl_b (p : FinPair 𝕜 G ι) (D : Diagram G ι)
    (h : ∀ a, S.b p ∉ zeroAt a → a ∈ D.arrows) :
    Ctrl D.marks (S.b p).1 ∧ Ctrl D.marks (S.b p).2 :=
  ⟨fun i j g he => (D.transport i g j).mpr (h (i,g,j) (fun hh => he hh.1)),
   fun i j g he => (D.transport i g j).mpr (h (i,g,j) (fun hh => he hh.2))⟩

theorem slide_le (s : I) (p : FinPair 𝕜 G ι) (D : Diagram G ι)
    (h : supp p.1 ⊆ D.arrows) : supp (S.slide s p) ⊆ D.arrows := by
  have hp : Ctrl D.marks p.1.1.1 := fun i j g h' =>
    (D.transport i g j).mpr (h (a := (i,g,j)) (Or.inl h'))
  have hq : Ctrl D.marks p.1.1.2 := fun i j g h' =>
    (D.transport i g j).mpr (h (a := (i,g,j)) (Or.inr h'))
  have hb := S.ctrl_b p D fun a ha => S.bounded p a
    (zero_lt_one.trans_le (S.full p a ha)) D h
  rintro ⟨i,g,j⟩ (e|e)
  · exact (D.transport i g j).mp ((hp.add ((hb.1.sub hp).smul (s : ℝ))).idemFix i j g e)
  · exact (D.transport i g j).mp ((hq.add ((hb.2.sub hq).smul (s : ℝ))).idemFix i j g e)

theorem slide_full (p : FinPair 𝕜 G ι) : ∀ a ∈ supp (S.slide 1 p), 1 ≤ S.w p a := by
  let D := (S.flag p).level 1
  have hb := S.ctrl_b p D (S.full p)
  have he : (S.slide 1 p).1 = (idemFix (S.b p).1,idemFix (S.b p).2) := by
    simp [slide,segment]
  rintro ⟨i,g,j⟩ hm
  unfold supp at hm
  rw [Set.mem_ofPred_eq,he] at hm
  rcases hm with h|h
  · exact (D.transport i g j).mp (hb.1.idemFix i j g h)
  · exact (D.transport i g j).mp (hb.2.idemFix i j g h)

end Smoothing
end Bost.DL
