import Bost.DL.OrbitMap
import Bost.DL.Endpoints
import Bost.Main1
import Bost.BottInst

/-! # Assembly for the additive coend of marked orbit diagrams -/

noncomputable section
namespace Bost.DL

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ)

/-- The homomorphism induced by the collapse of the proper classifying space. -/
def assembly : Periodic 𝕜 G (EFin G) j →+ Periodic 𝕜 G Pt j :=
  map (fun _ => default) continuous_const (fun _ _ => rfl) j

theorem assembly_mk (a : ℕ) (c : Cycle 𝕜 G (EFin G) (LV 𝕜 j a)) :
    assembly 𝕜 G j (mk a c) =
      mk a (c.map (fun _ => (default : Pt)) continuous_const (fun _ _ => rfl)) :=
  map_mk _ _ _ _ _

/-- The action of assembly on arbitrary families in the product of single-orbit
fixed-point weights with the coefficients of their transport groupoids. -/
theorem assembly_orbit (a : ℕ) (c : OrbitCycle 𝕜 G (EFin G) (LV 𝕜 j a)) :
    assembly 𝕜 G j (mk a (orbitCycles c)) =
      mk a ((orbitCycles c).map (fun _ => (default : Pt)) continuous_const (fun _ _ => rfl)) :=
  assembly_mk _ _ _ _ _

theorem orbit_ext {A : Type*} [AddCommGroup A]
    {f g : Periodic 𝕜 G (EFin G) j →+ A}
    (h : ∀ (a : ℕ) (c : OrbitCycle 𝕜 G (EFin G) (LV 𝕜 j a)),
      f (mk a (orbitCycles c)) = g (mk a (orbitCycles c))) : f = g := by
  apply hom_ext
  intro a c
  obtain ⟨d,rfl⟩ := orbitCycles.surjective c
  exact h a d

theorem comparison_assembly (x : Periodic 𝕜 G (EFin G) j) :
    comparison (assembly 𝕜 G j x) = Bost.assembly 𝕜 G j (comparison x) :=
  comparison_map _ _ _ _

theorem assembly_bijective_of_transfer
    (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) :
    Function.Bijective (assembly 𝕜 G j) :=
  comparison.symm.bijective.comp
    ((Bost.assembly_bijective_of_transfer 𝕜 G hT j).comp comparison.bijective)

/-- Point collapse on flags, keeping both the coefficient and the heights unchanged. -/
def barAssembly : BarCycle.GroupK 𝕜 G (EFin G) j →+ BarCycle.GroupK 𝕜 G Pt j :=
  BarCycle.map (fun _ => default) continuous_const (fun _ _ => rfl) j

theorem barAssembly_bijective_of_transfer
    (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) :
    Function.Bijective (barAssembly 𝕜 G j) := by
  let u : BarCycle.GroupK 𝕜 G (EFin G) j ≃+ KGeom 𝕜 G (EFin G) j :=
    BarCycle.comparison fun _ => properResolution
  let v : BarCycle.GroupK 𝕜 G Pt j ≃+ KGeom 𝕜 G Pt j :=
    BarCycle.comparison fun _ => ptResolution
  have h : (⇑v) ∘ barAssembly 𝕜 G j = (⇑(Bost.assembly 𝕜 G j)) ∘ u := by
    exact funext (DFunLike.congr_fun (BarCycle.natural _ _ _))
  have hh : Function.Bijective ((⇑v) ∘ barAssembly 𝕜 G j) := by
    rw [h]
    exact (Bost.assembly_bijective_of_transfer 𝕜 G hT j).comp u.bijective
  exact ⟨fun _ _ e => hh.1 (congrArg v e),fun y => by
    obtain ⟨x,hx⟩ := hh.2 (v y)
    exact ⟨x,v.injective hx⟩⟩

/-- Assembly from the simplicial flag model into the topological K-group of the group algebra. -/
def assemblyToPoint : BarCycle.GroupK 𝕜 G (EFin G) j →+ KGeom 𝕜 G Pt j :=
  BarCycle.toGeom.comp (barAssembly 𝕜 G j)

theorem assemblyToPoint_cls (a : ℕ) (c : BarCycle 𝕜 G (EFin G) (LV 𝕜 j a)) :
    assemblyToPoint 𝕜 G j (BarCycle.cls a c) =
      incl a (KC.mk (c.proj.map (fun _ => (default : Pt)) continuous_const (fun _ _ => rfl))) := by
  simp only [assemblyToPoint,barAssembly,AddMonoidHom.comp_apply,
    BarCycle.map_cls,BarCycle.toGeom_cls]
  rfl

theorem assemblyToPoint_bijective_of_transfer
    (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) :
    Function.Bijective (assemblyToPoint 𝕜 G j) := by
  have hv : Function.Bijective
      (BarCycle.toGeom : BarCycle.GroupK 𝕜 G Pt j →+ KGeom 𝕜 G Pt j) :=
    (BarCycle.comparison (𝕜 := 𝕜) (G := G) (X := Pt) (j := j) fun _ => ptResolution).bijective
  exact hv.comp (barAssembly_bijective_of_transfer 𝕜 G j hT)

end Bost.DL
