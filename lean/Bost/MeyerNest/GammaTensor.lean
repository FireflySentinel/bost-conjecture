module

public import Bost.MeyerNest.GammaTensorInduced

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.MeyerNest

open Bost.KK Bost.KK.External Bost.KK.Orbit Bost.Analytic Bost.Statement Bost.Criterion.Haar
open Bost.Lafforgue.Dirac OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem tensorClassMap_eq_id_of_hom {D D' X : Obj.{max u v} ℂ G} (g : EquivHom D D')
    (g' : EquivHom D' D) (h : g.comp g' = EquivHom.id D) (x : X ⟶ X)
    (hx : tensorClassMap D' x = 𝟙 _) : tensorClassMap D x = 𝟙 _ := by
  have hs := tensorSquare (A := X) (B := X) g x
  change tensorClassMap D x ≫ ofHom (tensorLeftHom X g) =
    ofHom (tensorLeftHom X g) ≫ tensorClassMap D' x at hs
  rw [hx,Category.comp_id] at hs
  have hi : ofHom (tensorLeftHom X g) ≫ ofHom (tensorLeftHom X g') = 𝟙 _ := by
    rw [← ofHom_comp,← ofHom_id]
    apply congrArg ofHom
    apply EquivHom.ext
    intro z
    have he : g'.toHom.comp g.toHom = NonUnitalStarAlgHom.id ℂ _ := by
      apply NonUnitalStarAlgHom.ext
      intro a
      exact DFunLike.congr_fun (congrArg (fun f : EquivHom D D => f.toHom) h) a
    change ((External.tensorMap (NonUnitalStarAlgHom.id ℂ _) g'.toHom).comp
      (External.tensorMap (NonUnitalStarAlgHom.id ℂ _) g.toHom)) z = z
    rw [← External.tensorMap_comp,he,NonUnitalStarAlgHom.id_comp,External.tensorMap_id]
    rfl
  have := congrArg (fun m => m ≫ ofHom (tensorLeftHom X g')) hs
  simp only [Category.assoc,hi,Category.comp_id] at this
  exact this

section FibreInduction

variable (K : Subgroup G) [hK : IsClosed (K : Set G)]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

local instance : T1Space (G ⧸ K) := QuotientGroup.t1Space_iff.mpr hK

variable {X : Type (max u v)} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
  (Z : CocompactSubspace G X) (φ : C(Z, G ⧸ K)) (hφ : ∀ (g : G) (z : Z), φ (g • z) = g • φ z)

def fibreSet : Set Z := {z | φ z = QuotientGroup.mk 1}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ContinuousSMul G X] [ProperSMul G X] in
include hφ in
theorem fibreSet_smul (k : K) {z : Z} (hz : z ∈ fibreSet K Z φ) : (k : G) • z ∈ fibreSet K Z φ := by
  change φ ((k : G) • z) = _
  rw [hφ,show φ z = QuotientGroup.mk 1 from hz]
  change (QuotientGroup.mk ((k : G) * 1) : G ⧸ K) = QuotientGroup.mk 1
  rw [mul_one]
  exact QuotientGroup.eq.mpr (by simp)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [ContinuousSMul G X] [ProperSMul G X] in
theorem isClosed_fibreSet : IsClosed (fibreSet K Z φ) := by
  exact isClosed_singleton.preimage φ.continuous

variable {Z φ}

omit [ProperSMul G X] in
include hφ in
theorem exists_fibreObj_iso :
    ∃ (B : Obj.{max u v} ℂ K) (g : EquivHom (spaceObj ℂ Z) (B.ind K))
      (g' : EquivHom (B.ind K) (spaceObj ℂ Z)), g.comp g' = EquivHom.id _ := by
  classical
  let S : Set Z := fibreSet K Z φ
  have hS : IsClosed S := isClosed_fibreSet K Z φ
  have : LocallyCompactSpace S := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : MulAction K S :=
    { smul := fun k s => ⟨(k : G) • (s : Z), fibreSet_smul K Z φ hφ k s.2⟩
      one_smul := fun s => Subtype.ext (one_smul G (s : Z))
      mul_smul := fun k l s => Subtype.ext (mul_smul (k : G) (l : G) (s : Z)) }
  have : ContinuousSMul K S := ⟨Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
    (fun p : K × S => fibreSet_smul K Z φ hφ p.1 p.2.2)⟩
  let α : IsometricAction ℂ K C₀(S,ℂ) := zeroAtInftyAction (𝕜 := ℂ) (G := K) (X := S) (A := ℂ)
  have : α.PreservesStar := ⟨fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl⟩
  have : α.StronglyContinuous :=
    inferInstanceAs (zeroAtInftyAction (𝕜 := ℂ) (G := K) (X := S) (A := ℂ)).StronglyContinuous
  let B : Obj.{max u v} ℂ K :=
    { alg := GAlgebra.ofCStar C₀(S,ℂ) α
      admissible := GAlgebra.ofCStar_admissible _ _
      continuous := inferInstanceAs α.StronglyContinuous }
  let j (g : G) : CocompactMap S Z :=
    { toFun := fun s => g • (s : Z)
      continuous_toFun := continuous_subtype_val.const_smul g
      cocompact_tendsto' := ((Homeomorph.smul g).isClosedEmbedding.comp
        hS.isClosedEmbedding_subtypeVal).tendsto_cocompact }
  let res (g : G) (f : C₀(Z,ℂ)) : C₀(S,ℂ) := f.comp (j g)
  have hres (g : G) (f : C₀(Z,ℂ)) (s : S) : res g f s = f (g • (s : Z)) := rfl
  have hnorm (g : G) (f : C₀(Z,ℂ)) : ‖res g f‖ ≤ ‖f‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun s => f.toBCF.norm_coe_le_norm _
  have hcont (f : C₀(Z,ℂ)) : Continuous fun g : G => res g f := by
    let β := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Z) (A := ℂ)
    have hβ : Continuous fun g : G => β g⁻¹ f :=
      (IsometricAction.StronglyContinuous.continuous_orbit (α := β) f).comp continuous_inv
    have he (g : G) : res g f = res 1 (β g⁻¹ f) := by
      refine ZeroAtInftyContinuousMap.ext fun s => ?_
      change f (g • (s : Z)) = f ((g⁻¹)⁻¹ • ((1 : G) • (s : Z)))
      rw [inv_inv,one_smul]
    have hl : LipschitzWith 1 (fun f : C₀(Z,ℂ) => res 1 f) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
      have h : res 1 a - res 1 b = res 1 (a - b) := ZeroAtInftyContinuousMap.ext fun _ => rfl
      rw [h]
      exact hnorm 1 (a - b)
    exact (hl.continuous.comp hβ).congr fun g => (he g).symm
  have hvan (f : C₀(Z,ℂ)) (ε : ℝ) (hε : 0 < ε) : ∃ C : Set (G ⧸ K), IsCompact C ∧
      ∀ g : G, (g : G ⧸ K) ∉ C → ‖res g f‖ < ε := by
    let D : Set Z := {z | ε / 2 ≤ ‖f z‖}
    have hD : IsCompact D := isCompact_c0_superlevel f (half_pos hε)
    refine ⟨φ '' D, hD.image φ.continuous, fun g hg => ?_⟩
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun s => ?_)
      (half_lt_self hε)
    change ‖f (g • (s : Z))‖ ≤ ε / 2
    by_contra h
    refine hg ⟨g • (s : Z), (not_le.mp h).le, ?_⟩
    rw [hφ,show φ (s : Z) = QuotientGroup.mk 1 from s.2]
    change (QuotientGroup.mk (g * 1) : G ⧸ K) = QuotientGroup.mk g
    rw [mul_one]
  let F (f : C₀(Z,ℂ)) : Induced K α :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun g => res g f) (hcont f) ‖f‖
      (fun g => hnorm g f),
    fun g k => by
      refine ZeroAtInftyContinuousMap.ext fun s => ?_
      change f ((g * (k : G)) • (s : Z)) = f (g • ((k⁻¹)⁻¹ • s : S))
      rw [inv_inv,mul_smul]
      rfl,
    fun ε hε => hvan f ε hε⟩
  have hF (f : C₀(Z,ℂ)) (g : G) (s : S) : ((F f).val g : C₀(S,ℂ)) s = f (g • (s : Z)) := rfl
  have hmem (g : G) (z : Z) (hg : (g : G ⧸ K) = φ z) : g⁻¹ • z ∈ S := by
    change φ (g⁻¹ • z) = _
    rw [hφ,← hg]
    change (QuotientGroup.mk (g⁻¹ * g) : G ⧸ K) = QuotientGroup.mk 1
    rw [inv_mul_cancel]
  let lift (z : Z) : G := Function.surjInv QuotientGroup.mk_surjective (φ z)
  have hlift (z : Z) : (lift z : G ⧸ K) = φ z := Function.surjInv_eq QuotientGroup.mk_surjective (φ z)
  let back (a : Induced K α) (z : Z) : ℂ :=
    (show C₀(S,ℂ) from a.val (lift z)) ⟨(lift z)⁻¹ • z, hmem _ _ (hlift z)⟩
  have hback (a : Induced K α) (z : Z) (g : G) (hg : (g : G ⧸ K) = φ z) :
      back a z = (show C₀(S,ℂ) from a.val g) ⟨g⁻¹ • z, hmem g z hg⟩ := by
    have hk : (lift z)⁻¹ * g ∈ K := QuotientGroup.eq.mp ((hlift z).trans hg.symm)
    let k : K := ⟨_, hk⟩
    have he : g = lift z * (k : G) := (mul_inv_cancel_left (lift z) g).symm
    have h := a.apply_mul (lift z) k
    rw [← he] at h
    rw [h]
    change (show C₀(S,ℂ) from a.val (lift z)) _ =
      (show C₀(S,ℂ) from a.val (lift z)) ((k⁻¹)⁻¹ • ⟨g⁻¹ • z, hmem g z hg⟩)
    congr 1
    refine Subtype.ext ?_
    change (lift z)⁻¹ • z = (((k⁻¹)⁻¹ : K) : G) • g⁻¹ • z
    rw [inv_inv,← mul_smul]
    change (lift z)⁻¹ • z = ((lift z)⁻¹ * g * g⁻¹) • z
    rw [mul_inv_cancel_right]
  let P := {p : G × Z // (p.1 : G ⧸ K) = φ p.2}
  let π : P → Z := fun p => p.1.2
  have hπ : IsOpenQuotientMap π := by
    refine ⟨fun z => ⟨⟨(lift z, z), hlift z⟩, rfl⟩,
      continuous_snd.comp continuous_subtype_val, fun W hW => ?_⟩
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, U, hV, hU, hgV, hzU, hsub⟩ := isOpen_prod_iff.mp hW' p.1.1 p.1.2 hp
    refine ⟨U ∩ φ ⁻¹' (QuotientGroup.mk '' V), ?_,
      hU.inter ((QuotientGroup.isOpenMap_coe (N := K) V hV).preimage φ.continuous),
      hzU, p.1.1, hgV, p.2⟩
    rintro z ⟨hz, g, hg, he⟩
    exact ⟨⟨(g, z), he⟩, hsub ⟨hg, hz⟩, rfl⟩
  have cback (a : Induced K α) : Continuous (back a) := by
    apply hπ.continuous_comp_iff.mp
    have h : Continuous (fun p : P =>
        (show C₀(S,ℂ) from a.val p.1.1) ⟨p.1.1⁻¹ • p.1.2, hmem _ _ p.2⟩) := by
      have h₁ : Continuous (fun p : P => (show C₀(S,ℂ) from a.val p.1.1)) :=
        a.val.continuous.comp (continuous_fst.comp continuous_subtype_val)
      have h₂ : Continuous (fun p : P => (⟨p.1.1⁻¹ • p.1.2, hmem _ _ p.2⟩ : S)) :=
        Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).inv.smul
          (continuous_snd.comp continuous_subtype_val)) (fun p : P => hmem _ _ p.2)
      have h₃ : Continuous (fun q : C₀(S,ℂ) × S => q.1 q.2) := by
        have hb : Continuous (fun q : C₀(S,ℂ) => q.toBCF) :=
          ZeroAtInftyContinuousMap.isometry_toBCF.continuous
        exact (continuous_eval.comp ((hb.comp continuous_fst).prodMk continuous_snd) :
          Continuous fun q : C₀(S,ℂ) × S => q.1.toBCF q.2)
      exact h₃.comp (h₁.prodMk h₂)
    exact h.congr fun p => (hback a p.1.2 p.1.1 p.2).symm
  have vback (a : Induced K α) : Filter.Tendsto (back a) (Filter.cocompact Z) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨C, hC, hsmall⟩ := a.vanishes (ε / 2) (half_pos hε)
    obtain ⟨C', hC', hCC'⟩ : ∃ C' : Set G, IsCompact C' ∧ C ⊆ QuotientGroup.mk '' C' := by
      have h (x : G ⧸ K) : ∃ V : Set G, IsCompact V ∧ x ∈ interior (QuotientGroup.mk '' V) := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨V, hV, hgV⟩ := exists_compact_mem_nhds g
        exact ⟨V, hV, mem_interior_iff_mem_nhds.mpr (QuotientGroup.isOpenMap_coe.image_mem_nhds hgV)⟩
      choose V hV hxV using h
      obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x => interior (QuotientGroup.mk '' V x))
        (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
      refine ⟨⋃ x ∈ t, V x, t.isCompact_biUnion fun x _ => hV x, fun y hy => ?_⟩
      obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hy)
      obtain ⟨g, hg, he⟩ := interior_subset hyx
      exact ⟨g, mem_iUnion₂.mpr ⟨x, hxt, hg⟩, he⟩
    have hM : IsCompact ((fun g : G => (show C₀(S,ℂ) from a.val g)) '' C') :=
      hC'.image a.val.continuous
    obtain ⟨t, _, htf, htc⟩ := hM.finite_cover_balls (half_pos hε)
    let E : Set S := ⋃ h ∈ t, {s : S | ε / 2 ≤ ‖h s‖}
    have hE : IsCompact E := htf.isCompact_biUnion fun h _ => isCompact_c0_superlevel h (half_pos hε)
    let D : Set Z := (fun p : G × S => p.1 • (p.2 : Z)) '' C' ×ˢ E
    have hD : IsCompact D := (hC'.prod hE).image
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
    filter_upwards [hD.compl_mem_cocompact] with z hz
    rw [dist_zero_right]
    by_cases hzC : φ z ∈ C
    · obtain ⟨g, hg, he⟩ := hCC' hzC
      rw [hback a z g he]
      obtain ⟨h, hht, hh⟩ := mem_iUnion₂.mp (htc (mem_image_of_mem _ hg))
      have hs : (⟨g⁻¹ • z, hmem g z he⟩ : S) ∉ E := fun hs => hz ⟨(g, _), ⟨hg, hs⟩, smul_inv_smul g z⟩
      have h₁ : ‖h ⟨g⁻¹ • z, hmem g z he⟩‖ < ε / 2 := by
        apply lt_of_not_ge
        exact fun hb => hs (mem_iUnion₂.mpr ⟨h, hht, hb⟩)
      have h₂ : ‖(show C₀(S,ℂ) from a.val g) ⟨g⁻¹ • z, hmem g z he⟩ - h ⟨g⁻¹ • z, hmem g z he⟩‖ <
          ε / 2 := by
        refine lt_of_le_of_lt ?_ (show ‖(show C₀(S,ℂ) from a.val g) - h‖ < ε / 2 by
          rwa [Metric.mem_ball,dist_eq_norm] at hh)
        exact ((show C₀(S,ℂ) from a.val g) - h).toBCF.norm_coe_le_norm _
      have := norm_le_norm_sub_add ((show C₀(S,ℂ) from a.val g) ⟨g⁻¹ • z, hmem g z he⟩)
        (h ⟨g⁻¹ • z, hmem g z he⟩)
      linarith
    · have h : (lift z : G ⧸ K) ∉ C := by rwa [hlift]
      refine lt_of_le_of_lt ?_ ((hsmall (lift z) h).trans (half_lt_self hε))
      exact (show C₀(S,ℂ) from a.val (lift z)).toBCF.norm_coe_le_norm _
  let G' (a : Induced K α) : C₀(Z,ℂ) := ⟨⟨back a, cback a⟩, vback a⟩
  have hFG (a : Induced K α) : F (G' a) = a := by
    refine Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)
    refine ZeroAtInftyContinuousMap.ext fun s => ?_
    change back a (g • (s : Z)) = (show C₀(S,ℂ) from a.val g) s
    have hg : (g : G ⧸ K) = φ (g • (s : Z)) := by
      rw [hφ,show φ (s : Z) = QuotientGroup.mk 1 from s.2]
      change _ = (QuotientGroup.mk (g * 1) : G ⧸ K)
      rw [mul_one]
    rw [hback a _ g hg]
    congr 1
    exact Subtype.ext (inv_smul_smul g (s : Z))
  have hGF (f : C₀(Z,ℂ)) : G' (F f) = f := by
    refine ZeroAtInftyContinuousMap.ext fun z => ?_
    change f (lift z • (lift z)⁻¹ • z) = f z
    rw [smul_inv_smul]
  let Fh : C₀(Z,ℂ) →⋆ₙₐ[ℂ] Induced K α :=
    { toFun := F
      map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
      map_star' := fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl) }
  let e : C₀(Z,ℂ) ≃⋆ₐ[ℂ] Induced K α := StarAlgEquiv.ofBijective Fh
    ⟨fun a b h => (hGF a).symm.trans ((congrArg G' h).trans (hGF b)),
      fun a => ⟨G' a, hFG a⟩⟩
  have hFe (g : G) (f : C₀(Z,ℂ)) : F ((spaceObj ℂ Z).alg.action g f) = inducedAction K α g (F f) := by
    refine Subtype.ext (BoundedContinuousFunction.ext fun h => ?_)
    refine ZeroAtInftyContinuousMap.ext fun s => ?_
    change f (g⁻¹ • h • (s : Z)) = f ((g⁻¹ * h) • (s : Z))
    rw [mul_smul]
  let q : EquivHom (spaceObj ℂ Z) (B.ind K) := ⟨Fh, hFe⟩
  have hsymm (a : Induced K α) : e.symm a = G' a := by
    apply e.injective
    exact (e.apply_symm_apply a).trans (hFG a).symm
  let q' : EquivHom (B.ind K) (spaceObj ℂ Z) :=
    ⟨NonUnitalStarAlgHom.ofClass e.symm, fun g a => by
      change e.symm (inducedAction K α g a) = (spaceObj ℂ Z).alg.action g (e.symm a)
      apply e.injective
      refine (e.apply_symm_apply _).trans ?_
      change _ = F ((spaceObj ℂ Z).alg.action g (e.symm a))
      rw [hFe]
      exact congrArg (inducedAction K α g) (e.apply_symm_apply a).symm⟩
  refine ⟨B, q, q', EquivHom.ext fun f => ?_⟩
  exact e.symm_apply_apply f

attribute [local irreducible] Obj.tensor Obj.ind spaceObj tensorClassMap in
omit [ProperSMul G X] in
include hφ in
theorem tensorClassMap_spaceObj_eq_id (γ : (Obj.unit : Obj.{max u v} ℂ G) ⟶ Obj.unit)
    (hγ : (KK.res K).map γ = 𝟙 _) : tensorClassMap (spaceObj ℂ Z) γ = 𝟙 _ := by
  obtain ⟨B, g, g', h⟩ := exists_fibreObj_iso K hφ
  exact tensorClassMap_eq_id_of_hom g g' h γ (tensorClassMap_ind_eq_id K B γ hγ)

end FibreInduction

end Bost.MeyerNest
