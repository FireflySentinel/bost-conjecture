module

public import Bost.KTheory.Lifting
public import Bost.KTheory.Suspension
public import Bost.Analytic.LinearSplitNonUnitalK

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic GenLoop Topology
open Bost.Period (changeAxes)

namespace Bost.KTheory

theorem onCubes_transAt {𝕜 : Type} [RCLike 𝕜] {A D : Type*} [NormedRing A] [NormedRing D]
    [NormedAlgebra 𝕜 A] [NormedAlgebra 𝕜 D] (f : A →A[𝕜] D) {ι N : Type} [Fintype ι]
    [DecidableEq ι] [DecidableEq N] (i : N) (p p' : Cubes A ι N) :
    onCubes f (transAt i p p') = transAt i (onCubes f p) (onCubes f p') := by
  apply GenLoop.ext
  intro y
  by_cases h : (y i : ℝ) ≤ 1 / 2
  · rw [transAt_left i (onCubes f p) (onCubes f p') y h]
    change onProj f (transAt i p p' y) = _
    rw [transAt_left i p p' y h]
    rfl
  · rw [transAt_right i (onCubes f p) (onCubes f p') y h]
    change onProj f (transAt i p p' y) = _
    rw [transAt_right i p p' y h]
    rfl

theorem onProj_scalar_comparison {𝕜 : Type} [RCLike 𝕜] {E R : Type*} [NonUnitalNormedRing E]
    [NonUnitalNormedRing R] [NormedSpace 𝕜 E] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 E E]
    [SMulCommClass 𝕜 E E] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] (g : E →ₙₐ[𝕜] R)
    (hg : Continuous g) {ι : Type} [Fintype ι] [DecidableEq ι] (v : Proj (BanachUnitization 𝕜 E) ι) :
    onProj (scalarQuotient 𝕜 («I» := R)) (onProj (unitizedComparisonContinuous g hg) v) =
      onProj (scalarQuotient 𝕜 («I» := E)) v := by
  apply Subtype.ext
  apply Matrix.ext
  intro a b
  exact unitizedComparison_square g (v.val a b)

theorem unitizedComparison_square_of {𝕜 : Type} [RCLike 𝕜] {A B C D : Type*}
    [NonUnitalNormedRing A] [NonUnitalNormedRing B] [NonUnitalNormedRing C] [NonUnitalNormedRing D]
    [NormedSpace 𝕜 A] [NormedSpace 𝕜 B] [NormedSpace 𝕜 C] [NormedSpace 𝕜 D]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
    {f : A →ₙₐ[𝕜] B} {g : B →ₙₐ[𝕜] D} {f' : A →ₙₐ[𝕜] C} {g' : C →ₙₐ[𝕜] D}
    (hf : Continuous f) (hg : Continuous g) (hf' : Continuous f') (hg' : Continuous g')
    (h : g.comp f = g'.comp f') :
    (unitizedComparisonContinuous g hg).comp (unitizedComparisonContinuous f hf) =
      (unitizedComparisonContinuous g' hg').comp (unitizedComparisonContinuous f' hf') := by
  apply ContinuousAlgHom.ext
  intro x
  apply WithLp.ofLp_injective 1
  change WithLp.ofLp (unitizedComparison g (unitizedComparison f x)) =
    WithLp.ofLp (unitizedComparison g' (unitizedComparison f' x))
  simp only [unitizedComparison_apply]
  exact Unitization.ext rfl (DFunLike.congr_fun h (WithLp.ofLp x).snd)

structure LinearSplitExtension (𝕜 : Type) [RCLike 𝕜] (J B Q : Type*)
    [NonUnitalNormedRing J] [NormedSpace 𝕜 J] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q] where
  incl : J →ₙₐ[𝕜] B
  proj : B →ₙₐ[𝕜] Q
  isEmbedding_incl : IsEmbedding incl
  continuous_proj : Continuous proj
  proj_incl : ∀ x, proj (incl x) = 0
  exact : ∀ x, proj x = 0 → ∃ y, incl y = x
  sect : Q → B
  continuous_sect : Continuous sect
  sect_zero : sect 0 = 0
  proj_sect : ∀ a, proj (sect a) = a

namespace LinearSplitExtension

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {J B Q : Type*} [NonUnitalNormedRing J] [NonUnitalNormedRing B] [NonUnitalNormedRing Q]
    [NormedSpace 𝕜 J] [NormedSpace 𝕜 B] [NormedSpace 𝕜 Q]
    [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]
    (X : LinearSplitExtension 𝕜 J B Q)

def projU : BanachUnitization 𝕜 B →A[𝕜] BanachUnitization 𝕜 Q :=
  unitizedComparisonContinuous X.proj X.continuous_proj

def inclU : BanachUnitization 𝕜 J →A[𝕜] BanachUnitization 𝕜 B :=
  unitizedComparisonContinuous X.incl X.isEmbedding_incl.continuous

def inclK (j : ℤ) : NonUnitalK 𝕜 («I» := J) j →+ NonUnitalK 𝕜 («I» := B) j :=
  nonUnitalKComparisonMap X.incl X.isEmbedding_incl.continuous j

def projK (j : ℤ) : NonUnitalK 𝕜 («I» := B) j →+ NonUnitalK 𝕜 («I» := Q) j :=
  nonUnitalKComparisonMap X.proj X.continuous_proj j

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem square : X.projU.comp X.inclU =
    (scalarSection 𝕜 («I» := Q)).comp (scalarQuotient 𝕜 («I» := J)) :=
  split_unitization_square X.incl X.proj X.isEmbedding_incl X.continuous_proj X.proj_incl

omit [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem isEmbedding_inclU : IsEmbedding X.inclU :=
  unitizedComparison_isEmbedding X.incl X.isEmbedding_incl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem liftZero (e : BanachUnitization 𝕜 B) (he : X.projU e = 0) :
    ∃ a, scalarQuotient 𝕜 («I» := J) a = 0 ∧ X.inclU a = e :=
  split_unitization_liftZero X.incl X.proj X.isEmbedding_incl X.continuous_proj X.exact e he

def sectU : BanachUnitization 𝕜 Q → BanachUnitization 𝕜 B := unitizedLift X.sect

omit [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J] in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem continuous_sectU : Continuous X.sectU := continuous_unitizedLift X.continuous_sect

omit [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J] in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem sectU_zero : X.sectU 0 = 0 := unitizedLift_zero X.sect_zero

omit [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J] in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem projU_sectU (z : BanachUnitization 𝕜 Q) : X.projU (X.sectU z) = z :=
  unitizedComparison_unitizedLift X.proj X.continuous_proj X.proj_sect z

section Cubes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Type}

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem onProj_projU_inclU (v : Proj (BanachUnitization 𝕜 J) ι) :
    onProj X.projU (onProj X.inclU v) =
      onProj (scalarSection 𝕜 («I» := Q)) (onProj (scalarQuotient 𝕜 («I» := J)) v) :=
  onProj_square (scalarQuotient 𝕜 («I» := J)) X.projU X.inclU (scalarSection 𝕜 («I» := Q))
    X.square v

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J] in
theorem onProj_scalar_projU (v : Proj (BanachUnitization 𝕜 B) ι) :
    onProj (scalarQuotient 𝕜 («I» := Q)) (onProj X.projU v) =
      onProj (scalarQuotient 𝕜 («I» := B)) v :=
  onProj_scalar_comparison X.proj X.continuous_proj v

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] in
theorem onProj_scalar_inclU (v : Proj (BanachUnitization 𝕜 J) ι) :
    onProj (scalarQuotient 𝕜 («I» := B)) (onProj X.inclU v) =
      onProj (scalarQuotient 𝕜 («I» := J)) v :=
  onProj_scalar_comparison X.incl X.isEmbedding_incl.continuous v

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J] in
theorem normalized_projU {p : Cubes (BanachUnitization 𝕜 B) ι N}
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := B)) p) :
    IsNormalized (scalarQuotient 𝕜 («I» := Q)) (onCubes X.projU p) :=
  fun x => (X.onProj_scalar_projU (p x)).trans (hp x)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J] in
theorem normalized_of_projU {p : Cubes (BanachUnitization 𝕜 B) ι N}
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := Q)) (onCubes X.projU p)) :
    IsNormalized (scalarQuotient 𝕜 («I» := B)) p :=
  fun x => (X.onProj_scalar_projU (p x)).symm.trans (hp x)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] in
theorem normalized_inclU {u : Cubes (BanachUnitization 𝕜 J) ι N}
    (hu : IsNormalized (scalarQuotient 𝕜 («I» := J)) u) :
    IsNormalized (scalarQuotient 𝕜 («I» := B)) (onCubes X.inclU u) :=
  fun x => (X.onProj_scalar_inclU (u x)).trans (hu x)

def toIdeal (v : Cubes (BanachUnitization 𝕜 B) ι N) (hv : IsNormalized X.projU v) :
    Cubes (BanachUnitization 𝕜 J) ι N :=
  liftNormalizedCube (scalarQuotient 𝕜 («I» := J)) X.projU X.inclU (scalarSection 𝕜 («I» := Q))
    X.square X.isEmbedding_inclU X.liftZero v hv

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem toIdeal_normalized (v : Cubes (BanachUnitization 𝕜 B) ι N) (hv : IsNormalized X.projU v) :
    IsNormalized (scalarQuotient 𝕜 («I» := J)) (X.toIdeal v hv) :=
  liftNormalizedCube_normalized _ _ _ _ X.square X.isEmbedding_inclU X.liftZero v hv

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem onCubes_toIdeal (v : Cubes (BanachUnitization 𝕜 B) ι N) (hv : IsNormalized X.projU v) :
    onCubes X.inclU (X.toIdeal v hv) = v :=
  liftNormalizedCube_apply _ _ _ _ X.square X.isEmbedding_inclU X.liftZero v hv

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem toIdeal_eq (v : Cubes (BanachUnitization 𝕜 B) ι N) (hv : IsNormalized X.projU v)
    (w : Cubes (BanachUnitization 𝕜 J) ι N) (hw : IsNormalized (scalarQuotient 𝕜 («I» := J)) w)
    (he : onCubes X.inclU w = v) : X.toIdeal v hv = w :=
  GenLoop.ext _ _ fun x => congrArg Subtype.val
    (liftNormalizedProj_eq _ _ _ _ X.square X.isEmbedding_inclU X.liftZero ⟨v x, hv x⟩ ⟨w x, hw x⟩
      (congrArg (fun c : Cubes (BanachUnitization 𝕜 B) ι N => c x) he))

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem toIdeal_nhom {v v' : Cubes (BanachUnitization 𝕜 B) ι N} (h : NHom X.projU v v')
    (hv : IsNormalized X.projU v) (hv' : IsNormalized X.projU v') :
    NHom (scalarQuotient 𝕜 («I» := J)) (X.toIdeal v hv) (X.toIdeal v' hv') :=
  NHom.post (liftNormalizedProj _ _ _ _ X.square X.isEmbedding_inclU X.liftZero)
    (continuous_liftNormalizedProj _ _ _ _ X.square X.isEmbedding_inclU X.liftZero)
    (liftNormalizedProj_ref _ _ _ _ X.square X.isEmbedding_inclU X.liftZero) h
    (fun _ _ => rfl) (fun _ _ => rfl)

end Cubes

section Lift

variable [CompleteSpace B] {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type}

def bdLift (w : Cubes (BanachUnitization 𝕜 Q) ι (Fin 1 ⊕ Y)) :
    I × (Y → I) → Proj (BanachUnitization 𝕜 B) ι :=
  Classical.choose (exists_lift X.projU X.sectU X.continuous_sectU X.sectU_zero X.projU_sectU w)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J] in
theorem isLift_bdLift (w : Cubes (BanachUnitization 𝕜 Q) ι (Fin 1 ⊕ Y)) :
    IsLift X.projU w (X.bdLift w) :=
  Classical.choose_spec
    (exists_lift X.projU X.sectU X.continuous_sectU X.sectU_zero X.projU_sectU w)

def bdOf (w : Cubes (BanachUnitization 𝕜 Q) ι (Fin 1 ⊕ Y)) : Cubes (BanachUnitization 𝕜 J) ι Y :=
  X.toIdeal (endCube (X.isLift_bdLift w)) (endCube_normalized _)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem bdOf_normalized (w : Cubes (BanachUnitization 𝕜 Q) ι (Fin 1 ⊕ Y)) :
    IsNormalized (scalarQuotient 𝕜 («I» := J)) (X.bdOf w) :=
  X.toIdeal_normalized _ _

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem onCubes_bdOf (w : Cubes (BanachUnitization 𝕜 Q) ι (Fin 1 ⊕ Y)) :
    onCubes X.inclU (X.bdOf w) = endCube (X.isLift_bdLift w) :=
  X.onCubes_toIdeal _ _

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem bdOf_eq {w : Cubes (BanachUnitization 𝕜 Q) ι (Fin 1 ⊕ Y)}
    {F : I × (Y → I) → Proj (BanachUnitization 𝕜 B) ι} (hF : IsLift X.projU w F)
    (u : Cubes (BanachUnitization 𝕜 J) ι Y) (hu : IsNormalized (scalarQuotient 𝕜 («I» := J)) u)
    (he : onCubes X.inclU u = endCube hF) : NHom (scalarQuotient 𝕜 («I» := J)) (X.bdOf w) u :=
  (X.toIdeal_nhom (lift_unique X.sectU X.continuous_sectU X.sectU_zero X.projU_sectU
    (X.isLift_bdLift w) hF) _ (endCube_normalized hF)).trans
      (NHom.of_eq (X.toIdeal_normalized _ _) (X.toIdeal_eq _ _ u hu he))

end Lift

section Transfer

variable [CompleteSpace B] (j : ℤ)

def bdTransfer : CubeTransfer (scalarQuotient 𝕜 («I» := Q)) (scalarQuotient 𝕜 («I» := J))
    (j + ((1 : ℕ) : ℤ)) j where
  sec := scalarSection 𝕜
  sec_spec := scalarQuotient_section 𝕜
  S b m := SuspS 𝕜 j 1 m b
  start := 1
  succ h := suspS_succ 1 h
  unique h h' := suspS_unique_left 1 h h'
  exists_stage hb := suspS_exists_left 1 hb
  T h := fun q _ => X.bdOf (changeAxes (shiftAxes 1 h).symm q)
  normalized h := fun q _ => X.bdOf_normalized _
  place h := fun e q _ => by
    rw [changeAxes_place]
    exact (X.bdOf_eq ((X.isLift_bdLift (changeAxes (shiftAxes 1 h).symm q)).place e) _
      (normalized_place _ e (X.bdOf_normalized _))
      (by rw [onCubes_place, X.onCubes_bdOf, endCube_place])).homotopic
  susp {b m} h := fun q _ => by
    have he : changeAxes (shiftAxes 1 (suspS_succ 1 h)).symm (Cubes.susp (𝕜 := 𝕜) q) =
        changeAxes (Equiv.sumAssoc (Fin 1) (axis 𝕜 j (m + 1)) (Spec.B 𝕜))
          (Cubes.susp (𝕜 := 𝕜) (changeAxes (shiftAxes 1 h).symm q)) :=
      (congrArg (fun e => changeAxes e (Cubes.susp (𝕜 := 𝕜) q))
        (shiftAxes_next_symm 1 h (suspS_succ 1 h))).trans
        ((changeAxes_trans (Equiv.sumCongr (shiftAxes 1 h).symm (Equiv.refl (Spec.B 𝕜)))
          (Equiv.sumAssoc (Fin 1) (axis 𝕜 j (m + 1)) (Spec.B 𝕜)) (Cubes.susp (𝕜 := 𝕜) q)).symm.trans
          (congrArg (changeAxes (Equiv.sumAssoc (Fin 1) (axis 𝕜 j (m + 1)) (Spec.B 𝕜)))
            (changeAxes_susp (shiftAxes 1 h).symm q)))
    change GenLoop.Homotopic (X.bdOf (changeAxes (shiftAxes 1 (suspS_succ 1 h)).symm
      (Cubes.susp (𝕜 := 𝕜) q))) (Cubes.susp (X.bdOf (changeAxes (shiftAxes 1 h).symm q)))
    rw [he]
    exact (X.bdOf_eq (X.isLift_bdLift (changeAxes (shiftAxes 1 h).symm q)).susp _
      (normalized_susp _ (X.bdOf_normalized _))
      (by rw [onCubes_susp, X.onCubes_bdOf, endCube_susp])).homotopic
  hom h := @fun _ _ _ p p' hp hp' H hc hn h0 h1 hb =>
    (X.toIdeal_nhom (lift_hom X.sectU X.continuous_sectU X.sectU_zero X.projU_sectU
      (Bost.Period.preservesHomotopy (shiftAxes 1 h).symm (post_hom H hc h0 h1 hb))
      (X.isLift_bdLift (changeAxes (shiftAxes 1 h).symm p))
      (X.isLift_bdLift (changeAxes (shiftAxes 1 h).symm p'))) _ _).homotopic

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem bdTransfer_T {b m : ℕ} (h : (X.bdTransfer j).S b m) {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Cubes (BanachUnitization 𝕜 Q) ι (axis 𝕜 (j + ((1 : ℕ) : ℤ)) (b + 1)))
    (hq : IsNormalized (scalarQuotient 𝕜 («I» := Q)) q) :
    (X.bdTransfer j).T h q hq = X.bdOf (changeAxes (shiftAxes 1 h).symm q) := rfl

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem bdTransfer_trans {b m : ℕ} (h : (X.bdTransfer j).S b m) (i : axis 𝕜 j (m + 1))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (q q' : Cubes (BanachUnitization 𝕜 Q) ι (axis 𝕜 (j + ((1 : ℕ) : ℤ)) (b + 1)))
    (hq : IsNormalized (scalarQuotient 𝕜 («I» := Q)) q)
    (hq' : IsNormalized (scalarQuotient 𝕜 («I» := Q)) q') :
    GenLoop.Homotopic ((X.bdTransfer j).T h (transAt (shiftAxes 1 h (.inr i)) q q')
        (normalized_transAt _ _ hq hq'))
      (transAt i ((X.bdTransfer j).T h q hq) ((X.bdTransfer j).T h q' hq')) := by
  rw [bdTransfer_T, bdTransfer_T, bdTransfer_T]
  have he : changeAxes (shiftAxes 1 h).symm (transAt (shiftAxes 1 h (.inr i)) q q') =
      transAt (.inr i) (changeAxes (shiftAxes 1 h).symm q) (changeAxes (shiftAxes 1 h).symm q') := by
    rw [Bost.Period.preservesTrans, Equiv.symm_apply_apply]
  rw [he]
  exact (X.bdOf_eq ((X.isLift_bdLift _).trans i (X.isLift_bdLift _)) _
    (normalized_transAt _ i (X.bdOf_normalized _) (X.bdOf_normalized _))
    (by rw [onCubes_transAt, X.onCubes_bdOf, X.onCubes_bdOf, endCube_trans])).homotopic

def boundary : NonUnitalK 𝕜 («I» := Q) (j + 1) →+ NonUnitalK 𝕜 («I» := J) j :=
  AddMonoidHom.mk' (X.bdTransfer j).map ((X.bdTransfer j).map_add
    (fun h => ⟨shiftAxes 1 h (.inr (Classical.arbitrary _)),
      fun p p' hp hp' => ⟨_, X.bdTransfer_trans j h _ p p' hp hp'⟩⟩))

theorem boundary_apply {b m : ℕ} (h : SuspS 𝕜 j 1 m b) (hb : 1 ≤ b) {ι : Type} [Fintype ι]
    [DecidableEq ι] (q : Cubes (BanachUnitization 𝕜 Q) ι (axis 𝕜 (j + ((1 : ℕ) : ℤ)) (b + 1)))
    (hq : IsNormalized (scalarQuotient 𝕜 («I» := Q)) q) (x : NonUnitalK 𝕜 («I» := Q) (j + 1))
    (hx : classAt b q = x.1) :
    (X.boundary j x).1 = classAt m (X.bdOf (changeAxes (shiftAxes 1 h).symm q)) :=
  (X.bdTransfer j).map_eq x hb h q hq hx

theorem incl_boundary (x : NonUnitalK 𝕜 («I» := Q) (j + 1)) :
    X.inclK j (X.boundary j x) = 0 := by
  obtain ⟨b, f, hb, hf, hc⟩ := (X.bdTransfer j).exists_family x
  obtain ⟨m, h⟩ := (X.bdTransfer j).exists_stage hb
  apply Subtype.ext
  change TopK.map X.inclU j (X.boundary j x).1 = 0
  rw [X.boundary_apply j h hb f hf x ((classAt_family b f).trans hc), map_classAt, X.onCubes_bdOf,
    classAt_hom m (endCube_null _), classAt_const]

theorem boundary_proj (y : NonUnitalK 𝕜 («I» := B) (j + 1)) :
    X.boundary j (X.projK (j + 1) y) = 0 := by
  obtain ⟨a, v, hv, hc⟩ := relativeK_normalized_family (scalarQuotient 𝕜 («I» := B))
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) y.1 y.2
  let v' := laterFamily (Nat.le_succ a) v
  have hv' : IsNormalized (scalarQuotient 𝕜 («I» := B)) v' := normalized_laterFamily _ hv _
  have hcv : classAt (a + 1) v' = y.1 :=
    (classAt_family (a + 1) v').trans ((classOf_laterFamily _ v).trans hc)
  have hb : (X.bdTransfer j).start ≤ a + 1 := Nat.le_add_left 1 a
  obtain ⟨m, h⟩ := (X.bdTransfer j).exists_stage hb
  have hx : classAt (a + 1) (onCubes X.projU v') = (X.projK (j + 1) y).1 := by
    change _ = TopK.map X.projU (j + 1) y.1
    rw [← hcv, map_classAt]
  apply Subtype.ext
  rw [X.boundary_apply j h hb _ (X.normalized_projU hv') _ hx]
  let W := changeAxes (shiftAxes 1 h).symm v'
  have hW : GenLoop.Homotopic (X.bdOf (onCubes X.projU W)) GenLoop.const :=
    (X.bdOf_eq (isLift_onCubes (q := X.projU) W) GenLoop.const (fun _ => onProj_ref _)
      (by rw [endCube_onCubes]; exact GenLoop.ext _ _ fun _ => onProj_ref _)).homotopic
  exact (classAt_hom m hW).trans (classAt_const m)

theorem exists_boundary_of_incl (u : NonUnitalK 𝕜 («I» := J) j) (hu : X.inclK j u = 0) :
    ∃ x, X.boundary j x = u := by
  obtain ⟨a, v, hv, hc⟩ := relativeK_normalized_family (scalarQuotient 𝕜 («I» := J))
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) u.1 u.2
  let v2 := laterFamily (Nat.le_add_right a 2) v
  have hv2 : IsNormalized (scalarQuotient 𝕜 («I» := J)) v2 := normalized_laterFamily _ hv _
  have hc2 : classOf v2 = u.1 := (classOf_laterFamily _ v).trans hc
  have hz : classOf (onFamily X.inclU v2) = 0 := by
    rw [← map_classOf, hc2]
    exact congrArg Subtype.val hu
  obtain ⟨c, hac, hnull⟩ := laterFamily_null _ hz
  rw [← onFamily_laterFamily] at hnull
  let r := laterFamily hac v2
  have hr : IsNormalized (scalarQuotient 𝕜 («I» := J)) r := normalized_laterFamily _ hv2 hac
  have hcr : classAt c r = u.1 := (classAt_family c r).trans ((classOf_laterFamily _ v2).trans hc2)
  have hc2le : 2 * 1 ≤ c := (Nat.le_add_left 2 a).trans hac
  obtain ⟨b, h⟩ := suspS_exists (𝕜 := 𝕜) (j := j) 1 ((Nat.le_succ 1).trans hc2le)
  have hb : 1 ≤ b := suspS_large 1 hc2le h
  have hrB : IsNormalized (scalarQuotient 𝕜 («I» := B)) (onCubes X.inclU r) := X.normalized_inclU hr
  obtain ⟨H, hHc, hHn, hH0, hH1, hHb⟩ := homotopic_normalizeCube (scalarQuotient 𝕜 («I» := B))
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) (p := onCubes X.inclU r) hnull
  rw [normalizeCube_eq_right _ _ _ hrB] at hH0
  rw [normalizeCube_eq_right _ _ _ (fun _ => onProj_ref _)] at hH1
  have h0 : ∀ y, onProj X.projU (H (0, y)) = reference (BanachUnitization 𝕜 Q) _ := by
    intro y
    rw [hH0]
    change onProj X.projU (blockSum (onProj X.inclU (r y)) (reference _ _)) = _
    rw [onBlockSum, X.onProj_projU_inclU, hr y, onProj_ref, onProj_ref, blockSum_ref]
  have h1 : ∀ y, H (1, y) = reference (BanachUnitization 𝕜 B) _ := by
    intro y
    rw [hH1]
    exact blockSum_ref
  let V := revCube (q := X.projU) H hHc h0 h1 hHb
  have hV : IsNormalized (scalarQuotient 𝕜 («I» := Q)) V :=
    fun z => (X.onProj_scalar_projU _).trans (hHn _)
  let P := changeAxes (shiftAxes 1 h) V
  have hP : IsNormalized (scalarQuotient 𝕜 («I» := Q)) P := normalized_changeAxes _ _ hV
  let x : NonUnitalK 𝕜 («I» := Q) (j + 1) := ⟨classAt b P, by
    rw [AddMonoidHom.mem_ker, map_classAt, onCubes_eq_const_of_normalized _ hP, classAt_const]⟩
  refine ⟨x, Subtype.ext ?_⟩
  rw [X.boundary_apply j h hb P hP x rfl, Bost.Period.inverse]
  have hN := X.bdOf_eq (isLift_rev (q := X.projU) H hHc h0 h1 hHb) (Cubes.right _ r)
    (normalized_right _ _ hr) (GenLoop.ext _ _ fun y => by
      rw [endCube_rev, hH0]
      change onProj X.inclU (blockSum (r y) (reference _ _)) = _
      rw [onBlockSum, onProj_ref]
      rfl)
  rw [classAt_hom c hN.homotopic, classAt_right, hcr]

theorem exists_proj_of_boundary (x : NonUnitalK 𝕜 («I» := Q) (j + 1)) (hx : X.boundary j x = 0) :
    ∃ y, X.projK (j + 1) y = x := by
  obtain ⟨b, m, h, g, hg, hcg, hnull⟩ := (X.bdTransfer j).exists_null x (congrArg Subtype.val hx)
  let w := changeAxes (shiftAxes 1 h).symm g
  have hw : IsNormalized (scalarQuotient 𝕜 («I» := Q)) w := normalized_changeAxes _ _ hg
  have hnull' : GenLoop.Homotopic (X.bdOf w) GenLoop.const := hnull
  obtain ⟨H, hHc, hHn, hH0, hH1, hHb⟩ := homotopic_normalizeCube (scalarQuotient 𝕜 («I» := J))
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) hnull'
  rw [normalizeCube_eq_right _ _ _ (X.bdOf_normalized w)] at hH0
  rw [normalizeCube_eq_right _ _ _ (fun _ => onProj_ref _)] at hH1
  let L := (X.isLift_bdLift w).right (Width 𝕜 m)
  let H' : I × (axis 𝕜 j (m + 1) → I) → Proj (BanachUnitization 𝕜 B) (Width 𝕜 m ⊕ Width 𝕜 m) :=
    fun z => onProj X.inclU (H z)
  have hc' : Continuous H' := (onProj_continuous _).comp hHc
  have h0' : ∀ y, H' (0, y) = blockSum (X.bdLift w (1, y)) (reference _ (Width 𝕜 m)) := by
    intro y
    change onProj X.inclU (H (0, y)) = _
    rw [hH0]
    change onProj X.inclU (blockSum (X.bdOf w y) (reference _ _)) = _
    rw [onBlockSum, onProj_ref]
    exact congrArg (fun p => blockSum p (reference _ (Width 𝕜 m)))
      (congrArg (fun c : Cubes _ _ _ => c y) (X.onCubes_bdOf w))
  have h1' : ∀ y, H' (1, y) = reference _ _ := by
    intro y
    change onProj X.inclU (H (1, y)) = _
    rw [hH1]
    change onProj X.inclU (blockSum (reference _ _) (reference _ _)) = _
    rw [blockSum_ref, onProj_ref]
  have hb' : ∀ t y, y ∈ Cube.boundary _ → H' (t, y) = reference _ _ := by
    intro t y hy
    change onProj X.inclU (H (t, y)) = _
    rw [hHb t y hy, onProj_ref]
  have hq : ∀ z, onProj X.projU (H' z) = reference _ _ := by
    intro z
    change onProj X.projU (onProj X.inclU (H z)) = _
    rw [X.onProj_projU_inclU, hHn z, onProj_ref]
  let Wc := concatCube L H' hc' h0' h1' hb'
  have hWc : onCubes X.projU Wc = transAt (.inl 0) (Cubes.right (Width 𝕜 m) w) GenLoop.const :=
    onCubes_concatCube L H' hc' h0' h1' hb' hq
  have hnWc : IsNormalized (scalarQuotient 𝕜 («I» := B)) Wc := by
    apply X.normalized_of_projU
    rw [hWc]
    exact normalized_transAt _ _ (normalized_right _ _ hw) (fun _ => onProj_ref _)
  let P := changeAxes (shiftAxes 1 h) Wc
  have hP : IsNormalized (scalarQuotient 𝕜 («I» := B)) P := normalized_changeAxes _ _ hnWc
  refine ⟨⟨classAt b P, by
    rw [AddMonoidHom.mem_ker, map_classAt, onCubes_eq_const_of_normalized _ hP, classAt_const]⟩, ?_⟩
  apply Subtype.ext
  change TopK.map X.projU (j + 1) (classAt b P) = x.1
  have e1 : onCubes X.projU P = changeAxes (shiftAxes 1 h) (onCubes X.projU Wc) :=
    GenLoop.ext _ _ fun _ => rfl
  have e2 : changeAxes (shiftAxes 1 h) (GenLoop.const :
      Cubes (BanachUnitization 𝕜 Q) (Width 𝕜 m ⊕ Width 𝕜 m) (Fin 1 ⊕ axis 𝕜 j (m + 1))) =
      GenLoop.const := GenLoop.ext _ _ fun _ => rfl
  have e3 : changeAxes (shiftAxes 1 h) (Cubes.right (Width 𝕜 m) w) = Cubes.right (Width 𝕜 m) g := by
    refine (GenLoop.ext _ _ fun _ => rfl : changeAxes (shiftAxes 1 h) (Cubes.right (Width 𝕜 m) w) =
      Cubes.right (Width 𝕜 m) (changeAxes (shiftAxes 1 h) w)).trans ?_
    exact congrArg (Cubes.right (Width 𝕜 m)) (Bost.Period.inverse (shiftAxes 1 h).symm g)
  rw [map_classAt, e1, hWc, Bost.Period.preservesTrans, e2, e3, classAt_trans, classAt_const,
    add_zero, classAt_right, hcg]

omit [NeZero (BottData.c 𝕜)] in
theorem exact_incl_proj : Function.Exact (X.inclK j) (X.projK j) := by
  intro y
  constructor
  · intro hy
    exact exists_nonUnitalK_preimage_of_linearSplit X.incl X.proj X.isEmbedding_incl
      X.continuous_proj X.proj_incl X.exact X.sect X.continuous_sect X.sect_zero X.proj_sect j hy
  · rintro ⟨u, rfl⟩
    apply Subtype.ext
    change TopK.map X.projU j (TopK.map X.inclU j u.1) = 0
    have hu : TopK.map (scalarQuotient 𝕜 («I» := J)) j u.1 = 0 := u.2
    rw [← AddMonoidHom.comp_apply, ← TopK.map_comp, X.square, TopK.map_comp, AddMonoidHom.comp_apply,
      hu, map_zero]

theorem exact_proj_boundary : Function.Exact (X.projK (j + 1)) (X.boundary j) := by
  intro x
  constructor
  · intro hx
    exact X.exists_proj_of_boundary j x hx
  · rintro ⟨y, rfl⟩
    exact X.boundary_proj j y

theorem exact_boundary_incl : Function.Exact (X.boundary j) (X.inclK j) := by
  intro u
  constructor
  · intro hu
    exact X.exists_boundary_of_incl j u hu
  · rintro ⟨x, rfl⟩
    exact X.incl_boundary j x

theorem boundary_bijective (h₁ : Subsingleton (NonUnitalK 𝕜 («I» := B) (j + 1)))
    (h₀ : Subsingleton (NonUnitalK 𝕜 («I» := B) j)) : Function.Bijective (X.boundary j) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (X.exact_proj_boundary j x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  · intro u
    exact (X.exact_boundary_incl j u).mp (Subsingleton.elim _ _)

section Natural

variable {J' B' Q' : Type*} [NonUnitalNormedRing J'] [NonUnitalNormedRing B'] [NonUnitalNormedRing Q']
    [NormedSpace 𝕜 J'] [NormedSpace 𝕜 B'] [NormedSpace 𝕜 Q']
    [IsScalarTower 𝕜 J' J'] [SMulCommClass 𝕜 J' J']
    [IsScalarTower 𝕜 B' B'] [SMulCommClass 𝕜 B' B']
    [IsScalarTower 𝕜 Q' Q'] [SMulCommClass 𝕜 Q' Q'] [CompleteSpace B']
    (X' : LinearSplitExtension 𝕜 J' B' Q')
    {φJ : J →ₙₐ[𝕜] J'} {φB : B →ₙₐ[𝕜] B'} {φQ : Q →ₙₐ[𝕜] Q'}
    (hJ : Continuous φJ) (hB : Continuous φB) (hQ : Continuous φQ)

include hB in
theorem boundary_natural (hincl : φB.comp X.incl = X'.incl.comp φJ)
    (hproj : X'.proj.comp φB = φQ.comp X.proj) (x : NonUnitalK 𝕜 («I» := Q) (j + 1)) :
    X'.boundary j (nonUnitalKComparisonMap φQ hQ (j + 1) x) =
      nonUnitalKComparisonMap φJ hJ j (X.boundary j x) := by
  obtain ⟨b, f, hb, hf, hc⟩ := (X.bdTransfer j).exists_family x
  obtain ⟨m, h⟩ := (X.bdTransfer j).exists_stage hb
  have hfQ : IsNormalized (scalarQuotient 𝕜 («I» := Q')) (onCubes (unitizedComparisonContinuous φQ hQ) f) :=
    fun z => (onProj_scalar_comparison φQ hQ (f z)).trans (hf z)
  have hx : classAt b (onCubes (unitizedComparisonContinuous φQ hQ) f) =
      (nonUnitalKComparisonMap φQ hQ (j + 1) x).1 := by
    change _ = TopK.map (unitizedComparisonContinuous φQ hQ) (j + 1) x.1
    rw [← hc, ← classAt_family b f, map_classAt]
  apply Subtype.ext
  rw [X'.boundary_apply j h hb _ hfQ _ hx]
  change _ = TopK.map (unitizedComparisonContinuous φJ hJ) j (X.boundary j x).1
  rw [X.boundary_apply j h hb f hf x ((classAt_family b f).trans hc), map_classAt]
  apply classAt_hom m
  let w := changeAxes (shiftAxes 1 h).symm f
  have hsqP : X'.projU.comp (unitizedComparisonContinuous φB hB) =
      (unitizedComparisonContinuous φQ hQ).comp X.projU :=
    unitizedComparison_square_of hB X'.continuous_proj X.continuous_proj hQ hproj
  have hsqI : X'.inclU.comp (unitizedComparisonContinuous φJ hJ) =
      (unitizedComparisonContinuous φB hB).comp X.inclU :=
    unitizedComparison_square_of hJ X'.isEmbedding_incl.continuous X.isEmbedding_incl.continuous hB
      hincl.symm
  have hL := (X.isLift_bdLift w).map (unitizedComparisonContinuous φB hB)
    (unitizedComparisonContinuous φQ hQ) hsqP
  refine (X'.bdOf_eq hL (onCubes (unitizedComparisonContinuous φJ hJ) (X.bdOf w))
    (fun y => (onProj_scalar_comparison φJ hJ _).trans (X.bdOf_normalized w y))
    (GenLoop.ext _ _ fun y => ?_)).homotopic
  change onProj X'.inclU (onProj (unitizedComparisonContinuous φJ hJ) (X.bdOf w y)) =
    onProj (unitizedComparisonContinuous φB hB) (endCube (X.isLift_bdLift w) y)
  rw [onProj_square X.inclU X'.inclU (unitizedComparisonContinuous φJ hJ)
    (unitizedComparisonContinuous φB hB) hsqI]
  exact congrArg (onProj (unitizedComparisonContinuous φB hB))
    (congrArg (fun c : Cubes _ _ _ => c y) (X.onCubes_bdOf w))

end Natural

end Transfer

end LinearSplitExtension

end Bost.KTheory
