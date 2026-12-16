import Bost.KHomotopy

/-!
# Stable homotopy of compactly supported pairs

The presentation of `KC` is equivalent to a single homotopy after adding
degenerate summands. A null class is witnessed by two paths of projections
with equal final values.
-/
noncomputable section
open scoped unitInterval
namespace Bost.Fam

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] {V : Type*} [TopologicalSpace V]
  {ι κ ρ η : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype η]

/-- The auxiliary summands may be different at the two ends. -/
def SEq (c : Fam 𝕜 G X V ι) (d : Fam 𝕜 G X V κ) : Prop :=
  ∃ (n m : ℕ) (r : Fam 𝕜 G X V (Fin n)) (s : Fam 𝕜 G X V (Fin m)),
    r.p = r.q ∧ s.p = s.q ∧ Ht (c.add r) (d.add s)

namespace SEq
variable {c : Fam 𝕜 G X V ι} {d : Fam 𝕜 G X V κ} {a : Fam 𝕜 G X V ρ} {b : Fam 𝕜 G X V η}

theorem mk (r : Fam 𝕜 G X V ρ) (s : Fam 𝕜 G X V η) (hr : r.p = r.q) (hs : s.p = s.q)
    (h : Ht (c.add r) (d.add s)) : SEq c d := by
  let er := Fintype.equivFin ρ
  let es := Fintype.equivFin η
  refine ⟨_,_,(r.toCyc er).fam,(s.toCyc es).fam,?_,?_,
    ((Ht.refl c).add (Ht.toCyc r er)).symm.trans (h.trans ((Ht.refl d).add (Ht.toCyc s es)))⟩
  · simp [Cyc.fam,toCyc,hr]
  · simp [Cyc.fam,toCyc,hs]

omit [BottData 𝕜] in
theorem of_ht (h : Ht c d) : SEq c d :=
  ⟨0,0,zero _ _ _ _,zero _ _ _ _,rfl,rfl,h.add (Ht.refl _)⟩

omit [BottData 𝕜] in
@[refl] theorem refl (c : Fam 𝕜 G X V ι) : SEq c c := of_ht (Ht.refl _)

omit [BottData 𝕜] in
@[symm] theorem symm (h : SEq c d) : SEq d c := by
  obtain ⟨n,m,r,s,hr,hs,H⟩ := h
  exact ⟨m,n,s,r,hs,hr,H.symm⟩

omit [BottData 𝕜] in
theorem degen_add (hc : c.p = c.q) (hd : d.p = d.q) : (c.add d).p = (c.add d).q := by
  simp [Fam.add,hc,hd]

@[trans] theorem trans (h : SEq c d) (k : SEq d a) : SEq c a := by
  obtain ⟨_,_,r,s,hr,hs,H⟩ := h
  obtain ⟨_,_,t,u,ht,hu,K⟩ := k
  refine mk (r.add t) (u.add s) (degen_add hr ht) (degen_add hu hs) ?_
  exact (Ht.assoc c r t).symm.trans ((H.add (Ht.refl t)).trans
    ((Ht.flip d s t).trans ((K.add (Ht.refl s)).trans (Ht.assoc a u s))))

omit [BottData 𝕜] in
theorem add_right (h : SEq c d) (a : Fam 𝕜 G X V ρ) : SEq (c.add a) (d.add a) := by
  obtain ⟨n,m,r,s,hr,hs,H⟩ := h
  exact ⟨n,m,r,s,hr,hs,(Ht.flip c a r).trans ((H.add (Ht.refl a)).trans (Ht.flip d s a))⟩

theorem add (h : SEq c d) (k : SEq a b) : SEq (c.add a) (d.add b) :=
  (h.add_right a).trans ((of_ht (Ht.comm d a)).trans
    ((k.add_right d).trans (of_ht (Ht.comm b d))))

theorem degen (hc : c.p = c.q) : SEq c (zero 𝕜 G X V) :=
  mk (zero _ _ _ _) c rfl hc (Ht.comm _ _)

theorem cls_eq (h : SEq c d) : c.cls = d.cls := by
  obtain ⟨_,_,r,s,hr,hs,H⟩ := h
  simpa only [cls_add,cls_degen hr,cls_degen hs,add_zero] using H.cls_eq

end SEq

namespace Stable
variable (𝕜 G X V)

def rel : Setoid (Cyc 𝕜 G X V) where
  r x y := SEq x.fam y.fam
  iseqv := ⟨fun x => SEq.refl x.fam, fun h => SEq.symm h, fun h k => SEq.trans h k⟩

/-- Homotopy classes after stabilization. -/
def Q := Quotient (rel 𝕜 G X V)

variable {𝕜 G X V}

def ofC (c : Cyc 𝕜 G X V) : Q 𝕜 G X V := Quotient.mk (rel 𝕜 G X V) c

def ofF (c : Fam 𝕜 G X V ι) : Q 𝕜 G X V := ofC (c.toCyc (Fintype.equivFin ι))

theorem sound {c d : Cyc 𝕜 G X V} (h : SEq c.fam d.fam) : ofC c = ofC d :=
  Quotient.sound (s := rel 𝕜 G X V) (a := c) (b := d) h

theorem soundF {c : Fam 𝕜 G X V ι} {d : Fam 𝕜 G X V κ} (h : SEq c d) :
    ofF c = ofF d :=
  sound ((SEq.of_ht (Ht.toCyc c _).symm).trans (h.trans (SEq.of_ht (Ht.toCyc d _))))

theorem ofF_fam (c : Cyc 𝕜 G X V) : ofF c.fam = ofC c :=
  sound (SEq.of_ht (Ht.toCyc c.fam _).symm)

theorem ofF_path (H : Fam 𝕜 G X (V × I) ι) : ofF (H.at' 0) = ofF (H.at' 1) :=
  soundF (SEq.of_ht (Ht.of_path H))

instance : Zero (Q 𝕜 G X V) := ⟨ofF (zero 𝕜 G X V)⟩

theorem ofF_degen {c : Fam 𝕜 G X V ι} (h : c.p = c.q) : ofF c = 0 :=
  soundF (SEq.degen h)

instance : Add (Q 𝕜 G X V) where
  add := Quotient.lift₂ (s₁ := rel 𝕜 G X V) (s₂ := rel 𝕜 G X V)
    (fun x y => ofF (x.fam.add y.fam)) fun _ _ _ _ h k => soundF (SEq.add h k)

theorem ofF_add (c : Fam 𝕜 G X V ι) (d : Fam 𝕜 G X V κ) :
    ofF (c.add d) = ofF c + ofF d :=
  soundF (SEq.of_ht ((Ht.toCyc c _).add (Ht.toCyc d _)))

theorem ofC_add (x y : Cyc 𝕜 G X V) : ofC (x.add y) = ofC x + ofC y := by
  rw [← ofF_fam (x.add y), soundF (SEq.of_ht (Ht.cyc_add x y)), ofF_add, ofF_fam, ofF_fam]

theorem induction {motive : Q 𝕜 G X V → Prop} (q : Q 𝕜 G X V)
    (h : ∀ (n : ℕ) (c : Fam 𝕜 G X V (Fin n)), motive (ofF c)) : motive q := by
  refine Quotient.inductionOn q fun c => ?_
  exact (congrArg motive (ofF_fam c)).mp (h _ c.fam)

theorem add_comm' (x y : Q 𝕜 G X V) : x + y = y + x := by
  induction x using induction with | _ n c =>
  induction y using induction with | _ m d =>
  rw [← ofF_add,← ofF_add]
  exact soundF (SEq.of_ht (Ht.comm _ _))

theorem add_zero' (x : Q 𝕜 G X V) : x + 0 = x := by
  induction x using induction with | _ n c =>
  change ofF c + ofF (zero _ _ _ _) = _
  rw [← ofF_add]
  exact soundF (SEq.of_ht (Ht.add_zero _))

theorem neg_cancel' (c : Fam 𝕜 G X V ι) : ofF c.swap + ofF c = 0 := by
  rw [add_comm',← ofF_add,← rotH_zero]
  have h : Ht ((c.rotH.at' 0).reindex (sumEquivProd ι)) (c.rotH.at' 0) :=
    Ht.of_eq (sumEquivProd ι) rfl
  rw [soundF (SEq.of_ht h),ofF_path,ofF_degen c.rotH_one]

instance : Neg (Q 𝕜 G X V) where
  neg x := ofF (Quotient.out (s := rel 𝕜 G X V) x).fam.swap

instance : AddCommGroup (Q 𝕜 G X V) where
  add_assoc := by
    intro x y z
    induction x using induction with | _ n c =>
    induction y using induction with | _ m d =>
    induction z using induction with | _ l a =>
    simp only [← ofF_add]
    exact soundF (SEq.of_ht (Ht.assoc _ _ _))
  add_comm := add_comm'
  add_zero := add_zero'
  zero_add x := (add_comm' _ _).trans (add_zero' x)
  neg_add_cancel x := by
    let c := Quotient.out (s := rel 𝕜 G X V) x
    have e : ofF c.fam = x := (ofF_fam c).trans (Quotient.out_eq _)
    exact (congrArg (ofF c.fam.swap + ·) e.symm).trans (neg_cancel' c.fam)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The map from the presentation by generators and relations. -/
def fromKC : KC 𝕜 G X V →+ Q 𝕜 G X V :=
  KC.lift ofC (KC.lift_rel _ ofC_add (by
    rintro c d ⟨e,hp,hq,hl⟩
    exact sound (SEq.of_ht (Ht.of_iso e hp hq hl)))
    (fun H => sound (SEq.of_ht (Ht.of_path H.fam)))
    (fun c hc => (ofF_fam c).symm.trans (ofF_degen hc)))

theorem fromKC_cls (c : Fam 𝕜 G X V ι) : fromKC c.cls = ofF c := KC.lift_mk _ _ _

end Stable

theorem cls_eq_iff (c : Fam 𝕜 G X V ι) (d : Fam 𝕜 G X V κ) : c.cls = d.cls ↔ SEq c d := by
  refine ⟨fun h => ?_,SEq.cls_eq⟩
  have he := congrArg Stable.fromKC h
  rw [Stable.fromKC_cls, Stable.fromKC_cls] at he
  have hs : SEq (c.toCyc (Fintype.equivFin ι)).fam (d.toCyc (Fintype.equivFin κ)).fam :=
    Quotient.exact (s := Stable.rel 𝕜 G X V) he
  exact (SEq.of_ht (Ht.toCyc c _)).trans (hs.trans (SEq.of_ht (Ht.toCyc d _).symm))

/-- A class vanishes iff one can stabilize and deform to a degenerate pair. -/
theorem exists_htpy_of_cls_eq_zero (c : Fam 𝕜 G X V ι) (h : c.cls = 0) :
    ∃ (n : ℕ) (r : Fam 𝕜 G X V (Fin n)) (H : Fam 𝕜 G X (V × I) (ι ⊕ Fin n)),
      r.p = r.q ∧ H.at' 0 = c.add r ∧ (H.at' 1).p = (H.at' 1).q := by
  obtain ⟨n,m,r,s,hr,hs,e,H,h₀,h₁⟩ := (cls_eq_iff c (zero 𝕜 G X V)).mp (h.trans cls_zero.symm)
  refine ⟨n,r,H,hr,h₀,?_⟩
  rw [h₁]
  have h' : ((zero 𝕜 G X V).add s).p = ((zero 𝕜 G X V).add s).q := SEq.degen_add rfl hs
  simp only [reindex, h']

end Bost.Fam
