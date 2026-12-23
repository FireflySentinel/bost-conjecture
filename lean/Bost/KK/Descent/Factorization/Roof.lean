module

public import Bost.KK.Descent.Factorization.Matrix2Morita
public import Bost.KK.Descent.Factorization.Basic
public import Bost.MeyerNest.KKCone.Projection
public import Bost.KK.Descent.Factorization.SplitExactGeneral

@[expose] public noncomputable section

open CategoryTheory Limits

namespace Bost.KK.Factorization

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
 [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
 {X Y Z : Obj.{u} 𝕜 G}


abbrev IsRoof (a : X ⟶ Y) := Nonempty (SkandalisFactorization a)

theorem roof_ofHom (f : EquivHom X Y) : IsRoof (ofHom f) := by
  refine ⟨⟨X,EquivHom.id X,f,𝟙 X,?_,?_,?_⟩⟩ <;> simp [ofHom_id]

theorem roof_inv (f : EquivHom X Y) [IsIso (ofHom f)] : IsRoof (inv (ofHom f)) := by
  exact ⟨⟨X,f,EquivHom.id X,inv (ofHom f),IsIso.hom_inv_id _,IsIso.inv_hom_id _,
    (IsIso.hom_inv_id _).trans (ofHom_id X).symm⟩⟩

theorem roof_comp {a : X⟶Y} {b : Y⟶Z} (ha : IsRoof a) (hb : IsRoof b) : IsRoof (a≫b) := by
  obtain ⟨s⟩ := ha
  obtain ⟨t⟩ := hb
  have : IsIso (ofHom s.θ) := ⟨s.inv,s.hom_inv,s.inv_hom⟩
  have : IsIso (ofHom t.θ) := ⟨t.inv,t.hom_inv,t.inv_hom⟩
  have : IsIso (ofHom (pr s.η t.θ)) := MeyerNest.KKCone.projection_isIso _ _
  let θ := (pr s.η t.θ).comp s.θ
  let η := (ev s.η t.θ).comp t.η
  have hθ : ofHom θ=ofHom (pr s.η t.θ)≫ofHom s.θ := ofHom_comp _ _
  have : IsIso (ofHom θ) := by rw [hθ]; infer_instance
  refine ⟨⟨_,θ,η,inv (ofHom θ),IsIso.hom_inv_id _,IsIso.inv_hom_id _,?_⟩⟩
  rw [hθ,Category.assoc,← Category.assoc (ofHom s.θ),s.fac,← Category.assoc,
    ← ofHom_comp,ofHom_pr_comp,ofHom_comp,Category.assoc,t.fac,ofHom_comp]

theorem roof_zero : IsRoof (0 : X⟶Y) := by rw [← ofHom_zero X Y]; exact roof_ofHom _

theorem roof_add {a b : X⟶Y} (ha : IsRoof a) (hb : IsRoof b) : IsRoof (a+b) := by
  obtain ⟨s⟩ := ha
  obtain ⟨t⟩ := hb
  have : IsIso (ofHom s.θ) := ⟨s.inv,s.hom_inv,s.inv_hom⟩
  have : IsIso (ofHom t.θ) := ⟨t.inv,t.hom_inv,t.inv_hom⟩
  let p := pr s.θ t.θ
  let q := ev s.θ t.θ
  have : IsIso (ofHom p) := MeyerNest.KKCone.projection_isIso _ _
  let θ := p.comp s.θ
  let η₁ := p.comp s.η
  let η₂ := q.comp t.η
  let η := (prodLift Y Y η₁ η₂).comp (Matrix2.matrixSum Y (EquivHom.id Y) (EquivHom.id Y))
  let ι := Matrix2.corner Y 0
  have : IsIso (ofHom ι) := Matrix2.corner_isIso Y 0
  have hθ : ofHom θ = ofHom p≫ofHom s.θ := ofHom_comp _ _
  have : IsIso (ofHom θ) := by rw [hθ]; infer_instance
  have hθ' : ofHom θ=ofHom q≫ofHom t.θ := by rw [← ofHom_comp]; exact ofHom_pr_comp _ _
  have hη : ofHom η = (ofHom η₁+ofHom η₂)≫ofHom ι := by
    let w := prodLift Y Y η₁ η₂
    have h₁ : ofHom w ≫ ofHom (prodFst Y Y) = ofHom η₁ :=
      (ofHom_comp w (prodFst Y Y)).symm.trans (congrArg ofHom (EquivHom.ext fun _ => rfl))
    have h₂ : ofHom w ≫ ofHom (prodSnd Y Y) = ofHom η₂ :=
      (ofHom_comp w (prodSnd Y Y)).symm.trans (congrArg ofHom (EquivHom.ext fun _ => rfl))
    change ofHom (w.comp (Matrix2.matrixSum Y (EquivHom.id Y) (EquivHom.id Y))) = _
    rw [ofHom_comp, Matrix2.matrixSum_class, ofHom_id, Category.id_comp, Category.id_comp,
      ← Matrix2.corner_eq Y, Preadditive.comp_add]
    have h₁' := (Category.assoc (ofHom w) (ofHom (prodFst Y Y)) (ofHom ι)).symm.trans
      (congrArg (fun g : obj s.θ t.θ ⟶ Y => g ≫ ofHom ι) h₁)
    have h₂' := (Category.assoc (ofHom w) (ofHom (prodSnd Y Y)) (ofHom ι)).symm.trans
      (congrArg (fun g : obj s.θ t.θ ⟶ Y => g ≫ ofHom ι) h₂)
    exact (congrArg₂ (·+·) h₁' h₂').trans (Preadditive.add_comp _ _ _ (ofHom η₁) (ofHom η₂) (ofHom ι)).symm
  have hf : ofHom θ≫(a+b)≫ofHom ι=ofHom η := by
    have e₁ : ofHom θ≫a=ofHom η₁ := by rw [hθ,Category.assoc,s.fac,ofHom_comp]
    have e₂ : ofHom θ≫b=ofHom η₂ := by rw [hθ',Category.assoc,t.fac,ofHom_comp]
    rw [← Category.assoc,Preadditive.comp_add,e₁,e₂,hη]
  have : IsIso (ofHom (pr η ι)) := MeyerNest.KKCone.projection_isIso _ _
  let θ' := (pr η ι).comp θ
  have hθ'': ofHom θ'=ofHom (pr η ι)≫ofHom θ:=ofHom_comp _ _
  have : IsIso (ofHom θ') := by rw [hθ'']; infer_instance
  refine ⟨⟨_,θ',ev η ι,inv (ofHom θ'),IsIso.hom_inv_id _,IsIso.inv_hom_id _,?_⟩⟩
  apply (cancel_mono (ofHom ι)).mp
  rw [hθ'',Category.assoc,Category.assoc,hf,← ofHom_comp,ofHom_pr_comp,ofHom_comp]

theorem roof_neg_id (X : Obj.{u} 𝕜 G) : IsRoof (-(𝟙 X)) := by
  let W := prodObj X X
  let d := Matrix2.matrixSum X (EquivHom.id X) (EquivHom.id X)
  let C := MeyerNest.KKCone.obj d
  let θ := (MeyerNest.KKCone.proj d).comp (prodFst X X)
  let η := (MeyerNest.KKCone.proj d).comp (prodSnd X X)
  let i := Matrix2.corner X 0
  have : IsIso (ofHom i) := Matrix2.corner_isIso X 0
  have hd : ofHom d = (ofHom (prodFst X X)+ofHom (prodSnd X X))≫ofHom i := by
    rw [Matrix2.matrixSum_class,ofHom_id,Category.id_comp,Category.id_comp,← Matrix2.corner_eq X,Preadditive.add_comp]
  have hθ : ofHom θ = ofHom (MeyerNest.KKCone.proj d)≫ofHom (prodFst X X) := ofHom_comp _ _
  have hη : ofHom η = ofHom (MeyerNest.KKCone.proj d)≫ofHom (prodSnd X X) := ofHom_comp _ _
  have hrel : ofHom θ+ofHom η=0 := by
    apply (cancel_mono (ofHom i)).mp
    rw [hθ,hη,← Preadditive.comp_add,Category.assoc,← hd,MeyerNest.KKCone.proj_comp,zero_comp]
  let x : X⟶W := ofHom (prodInl X X)-ofHom (prodInr X X)
  have hx : x≫ofHom d=0 := by
    rw [hd,← Category.assoc]
    change ((ofHom (prodInl X X)-ofHom (prodInr X X))≫(ofHom (prodFst X X)+ofHom (prodSnd X X)))≫ofHom i=0
    rw [Preadditive.comp_add,Preadditive.sub_comp,Preadditive.sub_comp,prod_inl_fst,prod_inr_fst,
      prod_inl_snd,prod_inr_snd,sub_zero,zero_sub,add_neg_cancel,zero_comp]
  obtain ⟨s,hs⟩ := MeyerNest.KKCone.cone_exact d x hx
  have hsθ : s≫ofHom θ=𝟙 X := by
    rw [hθ,← Category.assoc,hs,Preadditive.sub_comp,prod_inl_fst,prod_inr_fst,sub_zero]
  have hi : ofHom (MeyerNest.KKCone.incl d)=0 := by
    have hbase : ofHom (prodInl X X) ≫ ofHom d = ofHom i := by
      rw [← ofHom_comp, Matrix2.matrixSum_inl, ofHom_comp, ofHom_id, Category.id_comp]
    let F : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G := suspension
    have e : ofHom (prodInl X X).susp≫ofHom d.susp=ofHom i.susp :=
      (congrArg₂ (· ≫ ·) (suspension_map_ofHom (prodInl X X)).symm
        (suspension_map_ofHom d).symm).trans
        ((F.map_comp (ofHom (prodInl X X)) (ofHom d)).symm.trans
          ((congrArg (fun b : X ⟶ Matrix2.obj X => F.map b) hbase).trans (suspension_map_ofHom i)))
    have hm : IsIso (F.map (ofHom i)) := F.map_isIso (ofHom i)
    have : IsIso (ofHom i.susp) := (suspension_map_ofHom i) ▸ hm
    apply (cancel_epi (ofHom i.susp)).mp
    rw [← e,Category.assoc,MeyerNest.KKCone.susp_incl,comp_zero,comp_zero]
  have hθs : ofHom θ≫s=𝟙 C := by
    let δ : C⟶C := ofHom θ≫s-𝟙 C
    have hδ : δ≫ofHom θ=0 := by
      dsimp [δ]
      rw [Preadditive.sub_comp,Category.assoc,hsθ,Category.comp_id,Category.id_comp,sub_self]
    have hδ' : δ≫ofHom η=0 := by
      have h := congrArg (fun w : C⟶X => δ≫w) hrel
      rw [Preadditive.comp_add,comp_zero,hδ,zero_add] at h
      exact h
    have he₁ : (δ≫ofHom (MeyerNest.KKCone.proj d))≫ofHom (prodFst X X)=0 :=
      (Category.assoc _ _ _).trans ((congrArg (fun g => δ≫g) hθ.symm).trans hδ)
    have he₂ : (δ≫ofHom (MeyerNest.KKCone.proj d))≫ofHom (prodSnd X X)=0 :=
      (Category.assoc _ _ _).trans ((congrArg (fun g => δ≫g) hη.symm).trans hδ')
    have hδp : δ≫ofHom (MeyerNest.KKCone.proj d)=0 := by
      rw [← Category.comp_id (δ≫ofHom (MeyerNest.KKCone.proj d)),← prod_sum X X,Preadditive.comp_add,
        ← Category.assoc (δ≫ofHom (MeyerNest.KKCone.proj d)) (ofHom (prodFst X X)),
        ← Category.assoc (δ≫ofHom (MeyerNest.KKCone.proj d)) (ofHom (prodSnd X X)),
        he₁,he₂,zero_comp,zero_comp,zero_add]
    obtain ⟨t,ht⟩ := MeyerNest.KKCone.cone_exact (MeyerNest.KKCone.proj d) δ hδp
    have hz : δ=0 := by rw [← ht,← MeyerNest.KKCone.retract_proj,hi,comp_zero,comp_zero]
    exact sub_eq_zero.mp hz
  refine ⟨⟨C,θ,η,s,hθs,hsθ,?_⟩⟩
  rw [Preadditive.comp_neg,Category.comp_id]
  exact neg_eq_of_add_eq_zero_right hrel

theorem roof_neg {a : X⟶Y} (ha : IsRoof a) : IsRoof (-a) := by
  have h := roof_comp ha (roof_neg_id Y)
  rwa [Preadditive.comp_neg,Category.comp_id] at h

theorem roof_sub {a b : X⟶Y} (ha : IsRoof a) (hb : IsRoof b) : IsRoof (a-b) := by
  rw [sub_eq_add_neg]
  exact roof_add ha (roof_neg hb)

theorem splitRetract_roof {I E Q : Obj.{u} 𝕜 G} (i : EquivHom I E) (p : EquivHom E Q) (s : EquivHom Q E)
    (r : E⟶I) (hir : ofHom i≫r=𝟙 I) (hsr : ofHom s≫r=0) (hip : ofHom i≫ofHom p=0)
    (hsp : ofHom s≫ofHom p=𝟙 Q) (hri : r≫ofHom i+ofHom p≫ofHom s=𝟙 E) : IsRoof r := by
  let W := prodObj I Q
  let u : W⟶E := ofHom (prodFst I Q)≫ofHom i+ofHom (prodSnd I Q)≫ofHom s
  let v : E⟶W := r≫ofHom (prodInl I Q)+ofHom p≫ofHom (prodInr I Q)
  have huv : u≫v=𝟙 W := by
    dsimp [u,v]
    simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,← Category.assoc (ofHom i),
      ← Category.assoc (ofHom s),hir,hsr,hip,hsp,Category.id_comp,comp_zero,zero_comp,add_zero,zero_add]
    exact prod_sum I Q
  have hvu : v≫u=𝟙 E := by
    dsimp [u,v]
    simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,← Category.assoc (ofHom (prodInl I Q)),
      ← Category.assoc (ofHom (prodInr I Q)),prod_inl_fst,prod_inl_snd,prod_inr_fst,prod_inr_snd,
      Category.id_comp,comp_zero,zero_comp,add_zero,zero_add]
    exact hri
  have : IsIso u := ⟨v,huv,hvu⟩
  let j := Matrix2.matrixSum E i s
  let k := Matrix2.corner E 0
  have : IsIso (ofHom k) := Matrix2.corner_isIso E 0
  have hj : ofHom j=u≫ofHom k := by
    rw [Matrix2.matrixSum_class,← Matrix2.corner_eq E,Preadditive.add_comp,Category.assoc,Category.assoc]
  have : IsIso (ofHom j) := by rw [hj]; infer_instance
  have hv : ofHom k≫inv (ofHom j)=v := by
    apply (cancel_mono (ofHom j)).mp
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id,hj,← Category.assoc,hvu,Category.id_comp]
  have hr : ofHom k≫inv (ofHom j)≫ofHom (prodFst I Q)=r := by
    rw [← Category.assoc,hv,Preadditive.add_comp,Category.assoc,Category.assoc,prod_inl_fst,prod_inr_fst,
      Category.comp_id,comp_zero,add_zero]
  rw [← hr]
  exact roof_comp (roof_ofHom k) (roof_comp (roof_inv j) (roof_ofHom _))

end Bost.KK.Factorization
