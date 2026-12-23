module

public import Bost.An.Channel.Pattern
public import Bost.An.Channel.Summary

@[expose] public section

noncomputable section
namespace Bost.An
variable {H : Type} [Group H] {L : WordLen H} {α β : Type} {P : α → β → H →₀ ℝ}
  {r m : ℕ} {r' N ε : ℝ}

theorem Probes.select (hp : Probes L P) (hr : 0 < r) (φ : ℝ → ℝ)
    (hφ : φ 0 = 0) (N θ : ℝ) (y : α → H) :
    Pattern fun x t => sel L r φ N θ (P x t) (y x) := by
  have hw (z : α → H) : Pattern fun x t => sW L r φ N θ (P x t) (z x) :=
    (hp.values r hr z).post fun f t => φ (f t) * Real.exp (N * (f t - θ))
  obtain ⟨s,hs⟩ := hp.cover r hr
  have hc : Covered fun x t z => sW L r φ N θ (P x t) z := by
    refine ⟨s,fun x t z h => hs x t z ?_⟩
    intro h0
    exact h (by simp [sW,h0,hφ])
  exact (hw y).pair (Pattern.finsum hc hw) fun f q t => f t * (1 + q t)⁻¹

namespace Ch.Summary
open Tests
variable (S : Summary L r r' N ε m)

theorem patternW (hp : Probes L P) (z : α → H) (w : Word L r m) :
    Pattern fun x t => S.W (z x) w (P x t) := by
  have hc (w : Word L r m) :
      Pattern fun x t => S.T.cost N w (tr (z x)⁻¹ (P x t)) := by
    have he (j : Bool × S.T.I) :
        Pattern fun x t => S.T.expTerm N w j (tr (z x)⁻¹ (P x t)) := by
      simp only [Tests.expTerm,score_tr',inv_inv]
      exact (hp.values _ S.hr fun x => z x * S.T.y j.2).post fun q t =>
        Real.exp (Sample.sign j.1 * N * (q t - S.T.obs w j.2))
    exact (Pattern.pi (F := fun x j t => S.T.expTerm N w j (tr (z x)⁻¹ (P x t))) he).post
      fun f t => ∑ j, f j t
  exact (Pattern.pi (F := fun x (w : Word L r m) t => S.T.cost N w (tr (z x)⁻¹ (P x t))) hc).post
    fun f t => (f w t)⁻¹ * (∑ i, (f i t)⁻¹)⁻¹

theorem patternY : PatternField L S.Y := by
  classical
  intro α β P hp
  constructor
  · obtain ⟨s,hs⟩ := hp.cover _ S.hr
    refine ⟨(s ×ˢ (Finset.univ : Finset (Option (Word L r m)))).image
      (fun p x => (p.1 x,p.2)),?_⟩
    rintro x t ⟨z,w⟩ h
    have hz : score L r (P x t) z ≠ 0 := by
      intro he
      apply h
      cases w <;> simp [Y,A,D,sel,sW,he,S.cuts.ha.zero 0 (by norm_num),
        S.cuts.hd.zero 0 (by norm_num)]
    obtain ⟨g,hg,rfl⟩ := hs x t z hz
    exact ⟨_,Finset.mem_image.mpr ⟨(g,w),Finset.mem_product.mpr ⟨hg,Finset.mem_univ _⟩,rfl⟩,rfl⟩
  · intro i
    have ha := hp.select S.hr _ (S.cuts.ha.zero _ (by norm_num)) N 0.8 fun x => (i x).1
    have hd := hp.select S.hr _ (S.cuts.hd.zero _ (by norm_num)) N 0.66 fun x => (i x).1
    have hw := Pattern.pi (F := fun x (w : Word L r m) t => S.W (i x).1 w (P x t))
      (S.patternW hp _)
    have hm : Pattern fun x => (i x).2 := (Set.finite_univ).subset (Set.subset_univ _)
    convert (hm.pair ha Prod.mk).pair (hd.pair hw Prod.mk) (fun a d t =>
      match a.1 with
      | none => a.2 t
      | some w => d.1 t * d.2 w t) using 1
    funext x t
    unfold Y
    cases (i x).2 <;> rfl

theorem patternK : Pattern (fun p : Lab L r m × Lab L r m => S.K p.1 p.2) := by
  have h : Pattern (fun p : Lab L r m × Lab L r m => S.cross p.1 p.2) := by
    refine ((Set.finite_range (fun p : Word L r m × S.T.I => S.T.obs p.1 p.2)).insert 0).subset ?_
    rintro _ ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,rfl⟩
    cases a <;> cases b <;> simp only [cross] <;> try exact Or.inl rfl
    unfold testK
    split
    · exact Or.inr ⟨(_, _),rfl⟩
    · exact Or.inl rfl
  exact h.pair (h.pre Prod.swap) (fun a b => (a+b)/2)

end Ch.Summary
end Bost.An
