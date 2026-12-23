module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace Bost.Analytic

section SplitGroup

variable {E Q : Type*} [Group E] [Group Q]
    [TopologicalSpace E] [TopologicalSpace Q] [IsTopologicalGroup E]
    (q : E →* Q) (s : Q →* E) (hs : q.comp s = MonoidHom.id Q)

def kernelCoordinate (v : E) : q.ker :=
  ⟨v * (s (q v))⁻¹, by
    have h : q (s (q v)) = q v := DFunLike.congr_fun hs (q v)
    simp [h]⟩

def splitGroupHomeomorph (hq : Continuous q) (hs' : Continuous s) : E ≃ₜ q.ker × Q where
  toFun v := (kernelCoordinate q s hs v, q v)
  invFun v := v.1.val * s v.2
  left_inv v := by simp [kernelCoordinate, mul_assoc]
  right_inv v := by
    have hv : q v.1.val = 1 := v.1.property
    have hv' : q (s v.2) = v.2 := DFunLike.congr_fun hs v.2
    have h : q (v.1.val * s v.2) = v.2 := by simp [hv, hv']
    exact Prod.ext (Subtype.ext (by simp [kernelCoordinate, h, mul_assoc])) h
  continuous_toFun :=
    ((continuous_id.mul (hs'.comp hq).inv).subtype_mk _).prodMk hq
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).mul (hs'.comp continuous_snd)

@[simp] theorem splitGroupHomeomorph_fst_val (hq : Continuous q) (hs' : Continuous s)
    (v : E) : ((splitGroupHomeomorph q s hs hq hs' v).1 : E) = v * (s (q v))⁻¹ := rfl

@[simp] theorem splitGroupHomeomorph_snd (hq : Continuous q) (hs' : Continuous s)
    (v : E) : (splitGroupHomeomorph q s hs hq hs' v).2 = q v := rfl

@[simp] theorem splitGroupHomeomorph_symm_apply (hq : Continuous q) (hs' : Continuous s)
    (w : q.ker) (t : Q) : (splitGroupHomeomorph q s hs hq hs').symm (w, t) =
      w.val * s t := rfl

end SplitGroup

section Matrix

variable {E Q : Type*} [Ring E] [Ring Q] [TopologicalSpace E] [TopologicalSpace Q]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

def mapGL (q : E →+* Q) : (Matrix ι ι E)ˣ →* (Matrix ι ι Q)ˣ :=
  Units.map q.mapMatrix.toMonoidHom

theorem continuous_mapGL (q : E →+* Q) (hq : Continuous q) :
    Continuous (mapGL (ι := ι) q) := by
  apply Continuous.units_map
  exact continuous_pi (fun i => continuous_pi (fun j =>
    hq.comp ((continuous_apply j).comp (continuous_apply i))))

omit [TopologicalSpace E] [TopologicalSpace Q] in
@[simp] theorem mapGL_val (q : E →+* Q) (v : (Matrix ι ι E)ˣ) :
    ((mapGL q v : (Matrix ι ι Q)ˣ) : Matrix ι ι Q) = q.mapMatrix v.val := rfl

variable [ContinuousAdd E] [ContinuousMul E]

def splitGL (q : E →+* Q) (s : Q →+* E) (hs : q.comp s = RingHom.id Q)
    (hq : Continuous q) (hs' : Continuous s) :
    (Matrix ι ι E)ˣ ≃ₜ (mapGL (ι := ι) q).ker × (Matrix ι ι Q)ˣ :=
  splitGroupHomeomorph (mapGL q) (mapGL s) (by
    apply MonoidHom.ext
    intro v
    apply Units.ext
    ext i j
    exact DFunLike.congr_fun hs (v.val i j))
    (continuous_mapGL q hq) (continuous_mapGL s hs')

omit [TopologicalSpace E] [TopologicalSpace Q] [ContinuousAdd E] [ContinuousMul E] in
theorem mapMatrix_sub_one_eq_zero (q : E →+* Q) (v : (mapGL (ι := ι) q).ker) :
    q.mapMatrix (v.val.val - 1) = 0 := by
  have h := congrArg Units.val v.property
  simpa [map_sub] using sub_eq_zero.mpr h

omit [TopologicalSpace E] [TopologicalSpace Q] [ContinuousAdd E] [ContinuousMul E] in
theorem mapMatrix_inv_sub_one_eq_zero (q : E →+* Q) (v : (mapGL (ι := ι) q).ker) :
    q.mapMatrix ((v⁻¹).val.val - 1) = 0 :=
  mapMatrix_sub_one_eq_zero q v⁻¹

end Matrix

section Ideal

variable {F K E Q : Type*} [Ring F] [Ring K] [Ring E] [Ring Q]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : F →+* K) (q : E →+* Q) (f : F →+* E) (k : K →+* Q)
    (h : q.comp f = k.comp p)

def normalizedUnitsMap : (mapGL (ι := ι) p).ker →* (mapGL (ι := ι) q).ker where
  toFun v := ⟨mapGL f v.val, by
    have hv : mapGL p v.val = 1 := v.property
    change mapGL q (mapGL f v.val) = 1
    apply Units.ext
    have hz : p.mapMatrix v.val.val = 1 := congrArg Units.val hv
    change q.mapMatrix (f.mapMatrix v.val.val) = 1
    have hm : q.mapMatrix (f.mapMatrix v.val.val) = k.mapMatrix (p.mapMatrix v.val.val) := by
      apply Matrix.ext
      intro i j
      exact DFunLike.congr_fun h (v.val.val i j)
    rw [hm, hz, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' v w := Subtype.ext (map_mul (mapGL f) v.val w.val)

variable (hf : Function.Injective f)
    (liftZero : ∀ e, q e = 0 → ∃ a, p a = 0 ∧ f a = e)

include hf in
theorem injective_mapMatrix : Function.Injective (f.mapMatrix : Matrix ι ι F →+* Matrix ι ι E) := by
  intro a b hab
  apply Matrix.ext
  intro i j
  apply hf
  exact congrArg (fun m : Matrix ι ι E => m i j) hab

include liftZero in
theorem lift_normalized_matrix (v : Matrix ι ι E) (hv : q.mapMatrix v = 1) :
    ∃ w : Matrix ι ι F, p.mapMatrix w = 1 ∧ f.mapMatrix w = v := by
  classical
  have hz : q.mapMatrix (v - 1) = 0 := by rw [map_sub, hv, map_one, sub_self]
  have hentry (i j : ι) : ∃ a, p a = 0 ∧ f a = (v - 1) i j :=
    liftZero _ (congrArg (fun m : Matrix ι ι Q => m i j) hz)
  choose w hp hw using hentry
  let W : Matrix ι ι F := w
  have hp' : p.mapMatrix W = 0 := Matrix.ext hp
  have hw' : f.mapMatrix W = v - 1 := Matrix.ext hw
  exact ⟨W + 1, by rw [map_add, hp', map_one, zero_add],
    by rw [map_add, hw', map_one, sub_add_cancel]⟩

include hf liftZero in
theorem normalizedUnitsMap_bijective :
    Function.Bijective (normalizedUnitsMap (ι := ι) p q f k h) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    apply Units.ext
    apply injective_mapMatrix f hf
    exact congrArg (fun u : (mapGL q).ker => u.val.val) hab
  · intro v
    have hv : q.mapMatrix v.val.val = 1 := congrArg Units.val v.property
    have hv' : q.mapMatrix (v.val⁻¹).val = 1 := congrArg Units.val (v⁻¹).property
    obtain ⟨w, hwp, hwf⟩ := lift_normalized_matrix p q f liftZero _ hv
    obtain ⟨u, _, huf⟩ := lift_normalized_matrix p q f liftZero _ hv'
    have hw₁ : w * u = 1 := by
      apply injective_mapMatrix f hf
      rw [map_mul, hwf, huf, map_one]
      exact v.val.val_inv
    have hw₂ : u * w = 1 := by
      apply injective_mapMatrix f hf
      rw [map_mul, hwf, huf, map_one]
      exact v.val.inv_val
    let wUnit : (Matrix ι ι F)ˣ := ⟨w, u, hw₁, hw₂⟩
    have hUnit : mapGL p wUnit = 1 := Units.ext hwp
    exact ⟨⟨wUnit, hUnit⟩, Subtype.ext (Units.ext hwf)⟩

variable [TopologicalSpace F] [TopologicalSpace E]

noncomputable def normalizedUnitsHomeomorph (hf' : Topology.IsEmbedding (mapGL (ι := ι) f)) :
    (mapGL (ι := ι) p).ker ≃ₜ (mapGL (ι := ι) q).ker := by
  let e := Equiv.ofBijective (normalizedUnitsMap (ι := ι) p q f k h)
    (normalizedUnitsMap_bijective p q f k h hf liftZero)
  refine ⟨e, ?_, ?_⟩
  · exact (hf'.continuous.comp continuous_subtype_val).subtype_mk _
  · have hcomp : (mapGL f) ∘ (fun v => (e.symm v).val) = Subtype.val := by
      funext v
      exact congrArg Subtype.val (e.apply_symm_apply v)
    have he : Continuous (fun v => (e.symm v).val) :=
      hf'.continuous_iff.mpr (hcomp ▸ continuous_subtype_val)
    exact he.subtype_mk _

end Ideal

end Bost.Analytic
