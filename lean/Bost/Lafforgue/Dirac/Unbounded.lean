module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

open scoped InnerProductSpace
open LinearPMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem eq_zero_of_inner_self_add {x y : E} (h : ⟪x, x⟫_ℂ + ⟪y, y⟫_ℂ = 0) : x = 0 ∧ y = 0 := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 := by
    have h0 : ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h
    exact_mod_cast h0
  have hx : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have hy : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  exact ⟨norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx),
    norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hy)⟩

theorem adjoint_inner {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) (y : T†.domain)
    (x : T.domain) : ⟪T† y, (x : E)⟫_ℂ = ⟪(y : E), T x⟫_ℂ :=
  adjoint_isFormalAdjoint hT y x

theorem graph_decomp {T : E →ₗ.[ℂ] E} (hT : T.IsClosed) (hd : Dense (T.domain : Set E))
    (f g : E) : ∃ u : T.domain, ∃ b : T†.domain, f = u - T† b ∧ g = T u + b := by
  let K : Submodule ℂ (WithLp 2 (E × E)) :=
    T.graph.comap (WithLp.linearEquiv 2 ℂ (E × E)).toLinearMap
  have hK : IsClosed (K : Set (WithLp 2 (E × E))) :=
    hT.preimage (WithLp.prod_continuous_ofLp 2 E E)
  have : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨y, hy, w, hw, h⟩ := K.exists_add_mem_mem_orthogonal (WithLp.toLp 2 (f, g))
  obtain ⟨u, hu1, hu2⟩ := (T.mem_graph_iff).1 hy
  have hu1' : (u : E) = (WithLp.ofLp y).1 := hu1
  have hu2' : T u = (WithLp.ofLp y).2 := hu2
  set a := (WithLp.ofLp w).1
  set b := (WithLp.ofLp w).2
  have hf : f = (WithLp.ofLp y).1 + a := by
    have := congrArg (fun z : WithLp 2 (E × E) => (WithLp.ofLp z).1) h
    simpa [a] using this
  have hg : g = (WithLp.ofLp y).2 + b := by
    have := congrArg (fun z : WithLp 2 (E × E) => (WithLp.ofLp z).2) h
    simpa [b] using this
  have horth : ∀ x : T.domain, ⟪(x : E), a⟫_ℂ + ⟪T x, b⟫_ℂ = 0 := by
    intro x
    have hx : WithLp.toLp 2 ((x : E), T x) ∈ K := by
      change ((x : E), T x) ∈ T.graph
      exact T.mem_graph x
    have := (K.mem_orthogonal w).1 hw _ hx
    simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp] using this
  have hb : b ∈ T†.domain := by
    refine mem_adjoint_domain_of_exists b ⟨-a, fun x => ?_⟩
    have h1 := horth x
    have h2 : ⟪a, (x : E)⟫_ℂ + ⟪b, T x⟫_ℂ = 0 := by
      rw [← inner_conj_symm a, ← inner_conj_symm b, ← _root_.map_add, h1, _root_.map_zero]
    rw [inner_neg_left]
    linear_combination -h2
  have hTb : T† ⟨b, hb⟩ = -a := by
    refine adjoint_apply_eq hd ⟨b, hb⟩ fun x => ?_
    have h1 := horth x
    have h2 : ⟪a, (x : E)⟫_ℂ + ⟪b, T x⟫_ℂ = 0 := by
      rw [← inner_conj_symm a, ← inner_conj_symm b, ← _root_.map_add, h1, _root_.map_zero]
    rw [inner_neg_left]
    linear_combination -h2
  refine ⟨u, ⟨b, hb⟩, ?_, ?_⟩
  · rw [hf, hTb, sub_neg_eq_add, hu1']
  · rw [hg, hu2']

theorem adjoint_dense {T : E →ₗ.[ℂ] E} (hT : T.IsClosed) (hd : Dense (T.domain : Set E)) :
    Dense (T†.domain : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨u, b, h1, h2⟩ := graph_decomp hT hd 0 y
  have hyb : ⟪(b : E), y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ y).1 hy b b.2
  have hu : (u : E) = T† b := by rwa [eq_comm, sub_eq_zero] at h1
  have key : ⟪(b : E), y⟫_ℂ = ⟪(u : E), u⟫_ℂ + ⟪(b : E), b⟫_ℂ := by
    rw [h2, inner_add_right, ← adjoint_inner hd b u, ← hu]
  rw [hyb] at key
  obtain ⟨hu0, hb0⟩ := eq_zero_of_inner_self_add key.symm
  rw [h2, hb0, add_zero]
  have : T u = T 0 := by congr 1; exact Subtype.ext hu0
  rw [this, LinearPMap.map_zero]

theorem mem_domain_of_mem_adjoint_adjoint {T : E →ₗ.[ℂ] E} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set E)) (y : (T†)†.domain) :
    ∃ h : (y : E) ∈ T.domain, T ⟨y, h⟩ = (T†)† y := by
  have hd' := adjoint_dense hT hd
  obtain ⟨u, b, h1, h2⟩ := graph_decomp hT hd y ((T†)† y)
  have hle : T ≤ (T†)† := (adjoint_isFormalAdjoint hd).le_adjoint hd'
  have hu : (u : E) ∈ (T†)†.domain := hle.1 u.2
  have hTu : (T†)† ⟨u, hu⟩ = T u := (hle.2 (x := u) (y := ⟨u, hu⟩) rfl).symm
  set a : E := -T† b
  have ha : a = (y : E) - u := by rw [h1]; simp [a]
  have hamem : a ∈ (T†)†.domain := by rw [ha]; exact Submodule.sub_mem _ y.2 hu
  have hTa : (T†)† ⟨a, hamem⟩ = (b : E) := by
    have : (⟨a, hamem⟩ : (T†)†.domain) = y - ⟨u, hu⟩ := Subtype.ext (by simp [ha])
    rw [this, LinearPMap.map_sub, hTu, h2]
    abel
  have key : ⟪(b : E), b⟫_ℂ = -⟪a, a⟫_ℂ := by
    have := adjoint_isFormalAdjoint hd' ⟨a, hamem⟩ b
    rw [hTa] at this
    rw [this]
    simp [a, inner_neg_left]
  obtain ⟨hb', ha'⟩ := eq_zero_of_inner_self_add (x := (b : E)) (y := a) (by rw [key]; ring)
  have hyu : (y : E) = u := by rw [← sub_eq_zero, ← ha, ha']
  refine ⟨hyu ▸ u.2, ?_⟩
  rw [h2, hb', add_zero]
  congr 1
  exact Subtype.ext hyu

def pker (T : E →ₗ.[ℂ] E) : Submodule ℂ E := (LinearMap.ker T.toFun).map T.domain.subtype

omit [CompleteSpace E] in
theorem mem_pker {T : E →ₗ.[ℂ] E} {x : E} : x ∈ pker T ↔ ∃ h : x ∈ T.domain, T ⟨x, h⟩ = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

omit [CompleteSpace E] in
theorem isClosed_pker {T : E →ₗ.[ℂ] E} (hT : T.IsClosed) : IsClosed (pker T : Set E) := by
  have : (pker T : Set E) = (fun x : E => (x, (0 : E))) ⁻¹' (T.graph : Set (E × E)) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, mem_pker, LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨⟨x, h⟩, rfl, hx⟩
    · rintro ⟨y, hy, hy'⟩
      obtain ⟨y, hy0⟩ := y
      simp only at hy
      subst hy
      exact ⟨hy0, hy'⟩
  rw [this]
  exact hT.preimage (continuous_id.prodMk continuous_const)

omit [CompleteSpace E] in
theorem mem_of_dense_orthogonal {K S W : Submodule ℂ E} [K.HasOrthogonalProjection]
    (hS : Dense (S : Set E)) (hKS : K ≤ S) (hW : ∀ x ∈ S, x ∈ Kᗮ → x ∈ W) (y : E)
    (hy : ∀ w ∈ W, ⟪w, y⟫_ℂ = 0) : y ∈ K := by
  obtain ⟨yK, hyK, yP, hyP, rfl⟩ := K.exists_add_mem_mem_orthogonal y
  have hP : yP = 0 := by
    refine hS.eq_zero_of_inner_right ℂ fun x hx => ?_
    obtain ⟨xK, hxK, xP, hxP, rfl⟩ := K.exists_add_mem_mem_orthogonal x
    have hxPS : xP ∈ S := by
      have := S.sub_mem hx (hKS hxK)
      rwa [add_sub_cancel_left] at this
    have h1 := hy xP (hW xP hxPS hxP)
    rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal hyK hxP, zero_add] at h1
    rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal hxK hyP, h1, add_zero]
  rw [hP, add_zero]
  exact hyK

section Complex

variable {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
  (hsq : ∀ x : d.domain, ∃ h : (d x : E) ∈ d.domain, d ⟨d x, h⟩ = 0)

include hd hsq in
theorem adjoint_sq (y : d†.domain) : ∃ h : (d† y : E) ∈ d†.domain, d† ⟨d† y, h⟩ = 0 := by
  have hmem : (d† y : E) ∈ d†.domain := by
    refine mem_adjoint_domain_of_exists _ ⟨0, fun x => ?_⟩
    obtain ⟨hx, hx0⟩ := hsq x
    have h := adjoint_inner hd y ⟨d x, hx⟩
    rw [hx0, inner_zero_right] at h
    rw [inner_zero_left]
    exact h.symm
  refine ⟨hmem, adjoint_apply_eq hd _ fun x => ?_⟩
  obtain ⟨hx, hx0⟩ := hsq x
  have h := adjoint_inner hd y ⟨d x, hx⟩
  rw [hx0, inner_zero_right] at h
  change ⟪(0 : E), (x : E)⟫_ℂ = ⟪d† y, d x⟫_ℂ
  rw [inner_zero_left]
  exact h.symm

include hd hsq in
theorem orthogonal_pker_le (v : E) (hv : v ∈ (pker d)ᗮ) : ∃ h : v ∈ d†.domain, d† ⟨v, h⟩ = 0 := by
  have key : ∀ x : d.domain, ⟪(0 : E), (x : E)⟫_ℂ = ⟪v, d x⟫_ℂ := by
    intro x
    obtain ⟨hx, hx0⟩ := hsq x
    rw [inner_zero_left, eq_comm, ← inner_conj_symm, (Submodule.mem_orthogonal _ v).1 hv (d x)
      (mem_pker.2 ⟨hx, hx0⟩), _root_.map_zero]
  have hmem := mem_adjoint_domain_of_exists v ⟨0, key⟩
  exact ⟨hmem, adjoint_apply_eq hd ⟨v, hmem⟩ key⟩

include hc hd hsq in
theorem orthogonal_pker_adjoint_le (v : E) (hv : v ∈ (pker d†)ᗮ) :
    ∃ h : v ∈ d.domain, d ⟨v, h⟩ = 0 := by
  obtain ⟨u, b, h1, h2⟩ := graph_decomp hc hd v 0
  have hb : (b : E) = -d u := by rw [eq_comm, ← sub_eq_zero] at h2; rw [← sub_eq_zero]; simpa [add_comm] using h2
  have hdu_mem : (d u : E) ∈ d†.domain := by
    have := Submodule.neg_mem _ b.2
    rwa [hb, neg_neg] at this
  have hb' : b = -⟨d u, hdu_mem⟩ := Subtype.ext (by rw [hb]; rfl)
  set a : E := -d† b
  have hker : a ∈ pker d† := by
    obtain ⟨h0, h00⟩ := adjoint_sq hd hsq b
    refine mem_pker.2 ⟨by simpa [a] using Submodule.neg_mem _ h0, ?_⟩
    have : (⟨a, by simpa [a] using Submodule.neg_mem _ h0⟩ : d†.domain) = -⟨d† b, h0⟩ :=
      Subtype.ext rfl
    rw [this, LinearPMap.map_neg, h00, neg_zero]
  have hva : ⟪v, a⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal _ v).1 hv a hker, _root_.map_zero]
  have hva' : v = u + a := by rw [h1]; simp [a, sub_eq_add_neg]
  have hda : a = d† ⟨d u, hdu_mem⟩ := by
    simp only [a, hb', LinearPMap.map_neg, neg_neg]
  have key : ⟪(u : E), a⟫_ℂ = ⟪d u, d u⟫_ℂ := by
    rw [hda, ← inner_conj_symm, adjoint_inner hd, inner_conj_symm]
  rw [hva', inner_add_left, key] at hva
  obtain ⟨hdu, ha'⟩ := eq_zero_of_inner_self_add hva
  have hvu : v = u := by rw [hva', ha', add_zero]
  refine ⟨hvu ▸ u.2, ?_⟩
  have : (⟨v, hvu ▸ u.2⟩ : d.domain) = u := Subtype.ext hvu
  rw [this]
  exact hdu

include hc hd hsq in
theorem isSelfAdjoint_add_adjoint : IsSelfAdjoint (d + d†) := by
  have hd' := adjoint_dense hc hd
  have hN : IsClosed (pker d : Set E) := isClosed_pker hc
  have hM : IsClosed (pker d† : Set E) := isClosed_pker (adjoint_isClosed hd)
  have : CompleteSpace (pker d) := hN.completeSpace_coe
  have : CompleteSpace (pker d†) := hM.completeSpace_coe
  have hNd : pker d ≤ d.domain := fun x hx => (mem_pker.1 hx).1
  have hMd : pker d† ≤ d†.domain := fun x hx => (mem_pker.1 hx).1
  have hNM : ∀ x, x ∈ (pker d)ᗮ → x ∈ pker d† := fun x hx =>
    mem_pker.2 (orthogonal_pker_le hd hsq x hx)
  have hMN : ∀ x, x ∈ (pker d†)ᗮ → x ∈ pker d := fun x hx =>
    mem_pker.2 (orthogonal_pker_adjoint_le hc hd hsq x hx)
  set D := d + d†
  have hDdom : D.domain = d.domain ⊓ d†.domain := rfl
  have hDense : Dense (D.domain : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro y hy
    have hy' : ∀ w ∈ D.domain, ⟪w, y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ y).1 hy
    have h1 : y ∈ pker d := mem_of_dense_orthogonal hd hNd
      (fun x hx hxP => Submodule.mem_inf.2 ⟨hx, hMd (hNM x hxP)⟩) y hy'
    have h2 : y ∈ pker d† := mem_of_dense_orthogonal hd' hMd
      (fun x hx hxP => Submodule.mem_inf.2 ⟨hNd (hMN x hxP), hx⟩) y hy'
    exact inner_self_eq_zero.1 (hy' y (Submodule.mem_inf.2 ⟨hNd h1, hMd h2⟩))
  have hsymm : D.IsFormalAdjoint D := by
    intro x y
    have hx1 : (x : E) ∈ d.domain := x.2.1
    have hx2 : (x : E) ∈ d†.domain := x.2.2
    have hy1 : (y : E) ∈ d.domain := y.2.1
    have hy2 : (y : E) ∈ d†.domain := y.2.2
    have ex : D x = d ⟨x, hx1⟩ + d† ⟨x, hx2⟩ := LinearPMap.add_apply d d† x
    have ey : D y = d ⟨y, hy1⟩ + d† ⟨y, hy2⟩ := LinearPMap.add_apply d d† y
    have a1 : ⟪d† ⟨x, hx2⟩, (y : E)⟫_ℂ = ⟪(x : E), d ⟨y, hy1⟩⟫_ℂ :=
      adjoint_inner hd ⟨x, hx2⟩ ⟨y, hy1⟩
    have a2 : ⟪d† ⟨y, hy2⟩, (x : E)⟫_ℂ = ⟪(y : E), d ⟨x, hx1⟩⟫_ℂ :=
      adjoint_inner hd ⟨y, hy2⟩ ⟨x, hx1⟩
    have a3 : ⟪d ⟨x, hx1⟩, (y : E)⟫_ℂ = ⟪(x : E), d† ⟨y, hy2⟩⟫_ℂ := by
      rw [← inner_conj_symm, ← a2, inner_conj_symm]
    rw [ex, ey, inner_add_left, inner_add_right, a1, a3]
    ring
  have hle : D ≤ D† := hsymm.le_adjoint hDense
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ hle
  have hdom : D†.domain ≤ D.domain := by
    intro y hy
    set z := D† ⟨y, hy⟩
    have hz : ∀ x : D.domain, ⟪z, (x : E)⟫_ℂ = ⟪y, D x⟫_ℂ := fun x =>
      adjoint_inner hDense ⟨y, hy⟩ x
    refine ⟨?_, ?_⟩
    · obtain ⟨zN, hzN, zP, hzP, hzz⟩ := (pker d†).exists_add_mem_mem_orthogonal z
      have hy2 : y ∈ (d†)†.domain := by
        refine mem_adjoint_domain_of_exists y ⟨zP, fun x => ?_⟩
        obtain ⟨xM, hxM, xQ, hxQ, hxx⟩ := (pker d†).exists_add_mem_mem_orthogonal (x : E)
        have hxQd : xQ ∈ d†.domain := by
          have := Submodule.sub_mem _ x.2 (hMd hxM)
          rwa [hxx, add_sub_cancel_left] at this
        have hxQD : xQ ∈ D.domain := Submodule.mem_inf.2 ⟨hNd (hMN xQ hxQ), hxQd⟩
        have eD : D ⟨xQ, hxQD⟩ = d† x := by
          have e1 : D ⟨xQ, hxQD⟩ = d ⟨xQ, hNd (hMN xQ hxQ)⟩ + d† ⟨xQ, hxQd⟩ :=
            LinearPMap.add_apply d d† ⟨xQ, hxQD⟩
          obtain ⟨_, h0⟩ := mem_pker.1 (hMN xQ hxQ)
          obtain ⟨_, h0'⟩ := mem_pker.1 hxM
          have e2 : (⟨xQ, hxQd⟩ : d†.domain) = x - ⟨xM, hMd hxM⟩ :=
            Subtype.ext (by simp [hxx])
          rw [e1, h0, zero_add, e2, LinearPMap.map_sub, h0', sub_zero]
        rw [← eD, ← hz ⟨xQ, hxQD⟩, hzz, inner_add_left,
          Submodule.inner_right_of_mem_orthogonal hzN hxQ, zero_add]
        change _ = ⟪zP, xQ⟫_ℂ
        rw [hxx, inner_add_right, Submodule.inner_left_of_mem_orthogonal hxM hzP, zero_add]
      exact (mem_domain_of_mem_adjoint_adjoint hc hd ⟨y, hy2⟩).1
    · obtain ⟨zN, hzN, zP, hzP, hzz⟩ := (pker d).exists_add_mem_mem_orthogonal z
      refine mem_adjoint_domain_of_exists y ⟨zP, fun x => ?_⟩
      obtain ⟨xN, hxN, xP, hxP, hxx⟩ := (pker d).exists_add_mem_mem_orthogonal (x : E)
      have hxPd : xP ∈ d.domain := by
        have := Submodule.sub_mem _ x.2 (hNd hxN)
        rwa [hxx, add_sub_cancel_left] at this
      have hxPD : xP ∈ D.domain := Submodule.mem_inf.2 ⟨hxPd, hMd (hNM xP hxP)⟩
      have eD : D ⟨xP, hxPD⟩ = d x := by
        have e1 : D ⟨xP, hxPD⟩ = d ⟨xP, hxPd⟩ + d† ⟨xP, hMd (hNM xP hxP)⟩ :=
          LinearPMap.add_apply d d† ⟨xP, hxPD⟩
        obtain ⟨_, h0⟩ := mem_pker.1 (hNM xP hxP)
        obtain ⟨_, h0'⟩ := mem_pker.1 hxN
        have e2 : (⟨xP, hxPd⟩ : d.domain) = x - ⟨xN, hNd hxN⟩ :=
          Subtype.ext (by simp [hxx])
        rw [e1, h0, add_zero, e2, LinearPMap.map_sub, h0', sub_zero]
      rw [← eD, ← hz ⟨xP, hxPD⟩, hzz, inner_add_left,
        Submodule.inner_right_of_mem_orthogonal hzN hxP, zero_add]
      change _ = ⟪zP, xP⟫_ℂ
      rw [hxx, inner_add_right, Submodule.inner_left_of_mem_orthogonal hxN hzP, zero_add]
  exact ⟨hdom, fun x y hxy => (hle.2 (x := y) (y := x) hxy.symm).symm⟩

end Complex

end Bost.Lafforgue.Dirac
