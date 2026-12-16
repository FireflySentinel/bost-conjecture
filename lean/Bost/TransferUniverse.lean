import Bost.Transfer

/-! # Transport of the transfer theorem along a group isomorphism -/
open scoped ENNReal unitInterval
noncomputable section
namespace Bost
namespace Transport
variable {G H : Type*} [Group G] [Group H] (e : G ≃* H)

theorem card (s : Set H) : (e ⁻¹' s).ncard = s.ncard :=
  Set.ncard_preimage_of_injective_subset_range e.injective (by rw [e.surjective.range_eq]; exact Set.subset_univ _)

def length (L : WordLen G) : WordLen H where
  len h := L.len (e.symm h)
  len_one := by simp [L.len_one]
  eq_one_of_len h hh := e.symm.injective (by rw [map_one]; exact L.eq_one_of_len _ hh)
  len_inv h := by rw [map_inv,L.len_inv]
  len_mul g h := by rw [map_mul]; exact L.len_mul _ _
  finite_ball n := (L.finite_ball n).preimage e.symm.injective.injOn
  growth := by
    obtain ⟨c,hc⟩ := L.growth
    refine ⟨c,fun n => ?_⟩
    change ((e.symm ⁻¹' {g | L.len g ≤ n}).ncard : ℝ) ≤ _
    rw [card]; exact hc n

def label (x : EFin H) : EFin G :=
  ⟨fun g => x.1 (e g),fun _ => x.2.1 _,x.2.2.1.preimage e.injective.injOn,
    (finsum_comp_equiv e.toEquiv).trans x.2.2.2⟩

theorem label_dist (x y : EFin H) (l : List G) :
    dist1 (label e x) (l.prod • label e y) = dist1 x ((l.map e).prod • y) := by
  unfold dist1
  rw [← finsum_comp_equiv e.toEquiv]
  refine finsum_congr fun g => ?_
  change |x.1 (e g) - y.1 (e (l.prod⁻¹ * g))| = |x.1 (e g) - y.1 ((l.map e).prod⁻¹ * e g)|
  rw [map_mul,map_inv,map_list_prod]

theorem moment (L : WordLen G) (A : G → ℝ≥0∞) (a : ℝ) :
    ∑' h, A (e.symm h) * ENNReal.ofReal ((length e L).weight a h) =
      ∑' g, A g * ENNReal.ofReal (L.weight a g) :=
  e.symm.toEquiv.tsum_eq (fun g => A g * ENNReal.ofReal (L.weight a g))

variable {S : Type} [Fintype S]
def pull (κ : WordKer H S) : WordKer G S := fun l => κ (l.map e)

theorem rows (κ : WordKer H S) (A : G → ℝ≥0∞) (i : S) :
    (pull e κ).rowSum A i = κ.rowSum (fun h => A (e.symm h)) i := by
  unfold WordKer.rowSum
  rw [← (Equiv.listEquivOfEquiv e.toEquiv).tsum_eq
    (fun l => ∑ j, ‖κ l i j‖ₑ * (l.map fun h => A (e.symm h)).prod)]
  refine tsum_congr fun l => ?_
  change (∑ j, ‖κ (l.map e) i j‖ₑ * _) =
    ∑ j, ‖κ (l.map e) i j‖ₑ * ((l.map e).map fun h => A (e.symm h)).prod
  simp [List.map_map,Function.comp_def]

variable {R : Type} [NormedRing R] [CompleteSpace R]
abbrev push (e : G ≃* H) (R : Type) [NormedRing R] [CompleteSpace R] :=
  Ell1.mapDomain R e.toMonoidHom e.injective

theorem push_apply (p : Ell1 G R) (g : G) : push e R p (e g) = p g :=
  Ell1.mapDomain_apply e.toMonoidHom e.injective p g

theorem push_moment (L : WordLen G) (p : Ell1 G R) (a : ℝ) :
    ∑' h, ‖push e R p h‖ₑ * ENNReal.ofReal ((length e L).weight a h) =
      ∑' g, ‖p g‖ₑ * ENNReal.ofReal (L.weight a g) := by
  rw [← moment e L (fun g => ‖p g‖ₑ)]
  refine tsum_congr fun h => ?_
  obtain ⟨g,rfl⟩ := e.surjective h
  rw [push_apply,e.symm_apply_apply]

theorem push_word (p : Ell1 G R) (l : List G) :
    push e R (wordVal p l) = wordVal (push e R p) (l.map e) := by
  classical
  unfold wordVal
  refine (Ell1.mapDomain_single e.toMonoidHom e.injective l.prod (l.map p).prod).trans ?_
  rw [List.map_map]
  change Ell1.single (e l.prod) _ = Ell1.single _ ((l.map fun g => push e R p (e g)).prod)
  simp_rw [push_apply,map_list_prod]

variable [DecidableEq S]
attribute [local instance] Matrix.linftyOpNormedRing

theorem mat_norm (X : Matrix S S (Ell1 G R)) :
    ‖(push e R).mapMatrix X‖ = ‖X‖ := by
  have he (x : Ell1 G R) : ‖push e R x‖₊ = ‖x‖₊ :=
    Subtype.ext (Ell1.norm_mapDomain e.toMonoidHom e.injective x)
  rw [Matrix.linfty_opNorm_def,Matrix.linfty_opNorm_def]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,he]

theorem eval [NormedAlgebra ℝ R] (κ : WordKer H S) (p : Ell1 G R) :
    (push e R).mapMatrix ((pull e κ).eval p) = κ.eval (push e R p) := by
  ext i j : 1
  change push e R (∑' l, κ (l.map e) i j • wordVal p l) =
    ∑' l, κ l i j • wordVal (push e R p) l
  have he : Isometry (push e R) := Ell1.isometry_mapDomain _ _
  rw [he.isClosedEmbedding.map_tsum _ (g := push e R),
    ← (Equiv.listEquivOfEquiv e.toEquiv).tsum_eq (fun l => κ l i j • wordVal (push e R p) l)]
  refine tsum_congr fun l => ?_
  change push e R (_ • wordVal p l) = κ (l.map e) i j • wordVal (push e R p) (l.map e)
  rw [← push_word]
  exact Ell1.mapDomain_smul _ _ _ _

variable {L : WordLen G} {a M ε : ℝ} {N K : ℕ}

def data (D : TransferData (length e L) a M N K ε) : TransferData L a M N K ε where
  S := D.S
  pt := D.pt
  ref := D.ref
  pt_not_ref := D.pt_not_ref
  z i := label e (D.z i)
  card_supp i := (card e (D.z i).1.support).le.trans (D.card_supp i)
  κ s := pull e (D.κ s)
  Λ := D.Λ
  two_le := D.two_le
  Λ₁ := D.Λ₁
  bound s i A h := (rows e (D.κ s) A i).le.trans
    (D.bound s i _ ((moment e L A a).le.trans h))
  cont s₀ i A h := by
    have ht := D.cont s₀ i _ ((moment e L A a).le.trans h)
    exact ht.congr' (Filter.Eventually.of_forall fun s =>
      (rows e (fun l => D.κ s l - D.κ s₀ l) A i).symm)
  norm_le s R _ _ _ hR p hp h := by
    rw [← mat_norm e,eval]
    exact D.norm_le s R hR _ (by rw [← map_mul,hp]) ((push_moment e L p a).le.trans h)
  almost_idem s R _ _ _ hR p hp h := by
    rw [← mat_norm e,map_sub,map_mul,eval]
    exact D.almost_idem s R hR _ (by rw [← map_mul,hp]) ((push_moment e L p a).le.trans h)
  start_nil := D.start_nil
  start_single g := D.start_single (e g)
  start_long g h l := D.start_long (e g) (e h) (l.map e)
  prop l i j h := (label_dist e (D.z i) (D.z j) l).le.trans (D.prop (l.map e) i j h)

theorem transfer (L : WordLen G) (h : TransferStatement (length e L)) : TransferStatement L := by
  intro a M ha
  obtain ⟨N,hN⟩ := h a M ha
  refine ⟨N,fun K ε hε => ?_⟩
  exact (hN K ε hε).map (data e)

end Transport

theorem transfer_universe
    (h : ∀ (H : Type) [Group H] (L : WordLen H), TransferStatement L)
    (H : Type*) [Group H] (L : WordLen H) : TransferStatement L := by
  have : Countable H := by
    rw [← Set.countable_univ_iff]
    have he : Set.univ = ⋃ n : ℕ, {g | L.len g ≤ n} := by
      ext g
      simp only [Set.mem_univ,Set.mem_iUnion,Set.mem_ofPred_eq,true_iff]
      exact ⟨L.len g,le_rfl⟩
    rw [he]
    exact Set.countable_iUnion (fun n => (L.finite_ball n).countable)
  let e : H ≃* Shrink.{0} H := Shrink.mulEquiv.symm
  exact Transport.transfer e L (h _ _)

end Bost
