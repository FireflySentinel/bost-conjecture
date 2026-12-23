module

public import Bost.CoefficientAssembly.TransportThickAppend
public import Bost.CoefficientAssembly.TransportThickCellComparison

@[expose] public section

noncomputable section
open scoped Classical Topology unitInterval
open CategoryTheory Matrix Bost.CoefficientAssembly

namespace Bost.CrossedProduct.TransportThickNerve

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [TopologicalSpace Y]
  {q : ℕ} {n : Fin (q+1) → ℕ}
  (f : C(Z, Realization α (Proper.Simplex G))) (e : C(Y,Z))
  (c : C(Y, Cell n α (Proper.Simplex G))) (hc : ∀ y, f (e y) = realize ⟨q,n,c y⟩)
  (b : Proper.Simplex G)

abbrev slots := Σ i : chartIndex f, Fin i.val.2

def slotNumbering : Fin (Fintype.card (slots f)) ≃ (slots f) := (Fintype.equivFin (slots f)).symm

def gluedNumbered : C(Z, CrossedPositioned α (Proper.Simplex G) (Fin (Fintype.card (slots f)))) :=
  reindexPositionedFamily (slotNumbering f) (gluedFamily f b)

def gluedObject (z : Z) : TransportIdempotents α (Proper.Simplex G) :=
  NerveCoordinates.objectOfPositioned (gluedNumbered f b z)

def numberedIso (i : Fin (q+1)) :=
  (cellVertexIso f e c hc b i).reindexTarget (slotNumbering f)

def newArrow (i : Fin (q+1)) (y : Y) : (c y).1.vertex i ⟶ gluedObject f b (e y) := by
  let u := numberedIso f e c hc b i
  refine transportIsoEquiv.symm ⟨(u.hom y, u.inv y), u.hom_positions y, u.inv_positions y, ?_, ?_,
    u.inv_hom y, u.hom_inv y⟩
  · exact (Matrix.mul_assoc _ _ _).symm.trans (u.hom_corner y)
  · exact (Matrix.mul_assoc _ _ _).symm.trans (u.inv_corner y)

def gluedCone (y : Y) : (c y).1.Cone (gluedObject f b (e y)) where
  toVertex i := newArrow f e c hc b i y
  coherent i j := by
    apply Core.hom_ext
    apply CategoryTheory.Idempotents.Karoubi.hom_ext
    apply Subtype.ext
    let u := cellVertexIso f e c hc b i
    let v := cellVertexIso f e c hc b j
    let T := (c y).1.val.2.val i j
    let d := slotNumbering f
    change (u.hom y).submatrix d id * T = (v.hom y).submatrix d id
    exact Matrix.ext fun a s => congrFun (congrFun (cellVertexIso_transition f e c hc b i j y) (d a)) s

def cellAppendPoint (t : I) (y : Y) : Realization α (Proper.Simplex G) :=
  appendPoint (gluedCone f e c hc b y) (c y).2 t

@[simp] theorem cellAppendPoint_zero (y : Y) : cellAppendPoint f e c hc b 0 y = f (e y) :=
  (appendPoint_zero _ _).trans (hc y).symm

@[simp] theorem cellAppendPoint_one (y : Y) :
    cellAppendPoint f e c hc b 1 y = vertex (gluedNumbered f b (e y)) :=
  appendPoint_one _ _

theorem continuous_cellAppendPoint : Continuous fun w : I × Y => cellAppendPoint f e c hc b w.1 w.2 := by
  let p : C(Y, NerveCoordinates (Proper.Simplex G) n α) := ⟨fun y => (c y).1, c.continuous.fst⟩
  let v := (gluedNumbered f b).comp e
  have h :=
    NerveCoordinates.continuous_append p v (gluedCone f e c hc b)
      (fun i => (numberedIso f e c hc b i).hom.continuous)
      (fun i => (numberedIso f e c hc b i).inv.continuous) 0
  have hw := (continuous_appendWeights q).comp (continuous_fst.prodMk (c.continuous.snd.comp continuous_snd))
  let s := NerveCoordinates.extendedSizes n (Fintype.card (slots f)) ∘ lastOption q
  let E : I × Y → Cell s α (Proper.Simplex G) := fun w =>
    ⟨((gluedCone f e c hc b w.2).append 0).precomp (lastOption q), appendWeights (c w.2).2 w.1⟩
  have hE : Continuous E := ((NerveCoordinates.continuous_precomp (lastOption q)).comp
      (h.comp continuous_snd)).prodMk hw
  exact continuous_quot_mk.comp ((continuous_sigmaMk (i := q+1)).comp
    ((continuous_sigmaMk (i := s)).comp hE))

def largerLift {r : ℕ} (g : Fin (r+1) ↪o Fin (q+1))
    (p : C(Y, NerveCoordinates (Proper.Simplex G) n α)) (w : C(Y, Weights r)) :
    C(Y, Cell n α (Proper.Simplex G)) :=
  ⟨fun y => (p y, pushWeights g (w y)), p.continuous.prodMk ((continuous_pushWeights g).comp w.continuous)⟩

def faceLift {r : ℕ} (g : Fin (r+1) ↪o Fin (q+1))
    (p : C(Y, NerveCoordinates (Proper.Simplex G) n α)) (w : C(Y, Weights r)) :
    C(Y, Cell (n ∘ g) α (Proper.Simplex G)) :=
  ⟨fun y => ((p y).precomp g, w y), ((NerveCoordinates.continuous_precomp g).comp p.continuous).prodMk w.continuous⟩

theorem cellAppendPoint_face {r : ℕ} (g : Fin (r+1) ↪o Fin (q+1))
    (p : C(Y, NerveCoordinates (Proper.Simplex G) n α)) (w : C(Y, Weights r))
    (h : ∀ y, f (e y) = realize ⟨q,n,largerLift g p w y⟩) (t : I) (y : Y) :
    cellAppendPoint f e (faceLift g p w)
      (fun x => (h x).trans (face_realize g (p x) (w x)).symm) b t y =
      cellAppendPoint f e (largerLift g p w) h b t y := by
  let h' : ∀ x, f (e x) = realize ⟨r,n ∘ g,faceLift g p w x⟩ :=
    fun x => (h x).trans (face_realize g (p x) (w x)).symm
  let F := gluedCone f e (largerLift g p w) h b y
  let F' := gluedCone f e (faceLift g p w) h' b y
  have hF : F' = F.restrict g := by
    apply NerveCoordinates.Cone.ext
    intro i
    apply Core.hom_ext
    apply CategoryTheory.Idempotents.Karoubi.hom_ext
    apply Subtype.ext
    exact congrArg (fun a => a.submatrix (slotNumbering f) id)
      (cellVertexIso_restrict f e (largerLift g p w) h g (faceLift g p w) h' b y i rfl rfl)
  change appendPoint F' (w y) t = appendPoint F (pushWeights g (w y)) t
  rw [hF]
  exact appendPoint_face F g (w y) t

end Bost.CrossedProduct.TransportThickNerve
