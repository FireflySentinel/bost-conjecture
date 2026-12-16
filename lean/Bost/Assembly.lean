import Bost.Basic
import Bost.TopK.Cosets
import Bost.TopK.Nerve
import Bost.Telescope.Lifting

/-!
# The Bost assembly map

The source is the equivariant homology of the infinite simplex on G with
the weak topology on finite faces. The coefficient functor uses controlled
idempotents over the ℓ¹ transport groupoid. The map is induced by collapse
of the simplex to one point. The target is expressed using the stable
homotopy groups of the idempotent spaces of the Banach algebra ℓ¹(G).

The instances for ℂ and ℝ use the maps in Bost.BottInst in dimensions 2
and 8. The integer j indexes the stable homotopy group.
-/
noncomputable section
namespace Bost

theorem OrHom.assembly_bijective (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (OrHom.assembly 𝕜 G j) :=
  OrHom.assembly_bijective_of_strict (Strict.assembly_bijective 𝕜 G j)

theorem OrHom.collapse_bijective (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective ((OrHom.collapse G (Proper.Simplex G)).map 𝕜 j) :=
  OrHom.collapse_bijective_of_assembly (OrHom.assembly_bijective 𝕜 G j)

def bostOrbitEquiv (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    OrHom.H 𝕜 G (Proper.Simplex G) j ≃+ Spec.StablePi 𝕜 G Pt j :=
  AddEquiv.ofBijective (OrHom.assembly 𝕜 G j) (OrHom.assembly_bijective 𝕜 G j)

theorem bostOrbitEquiv_apply (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ)
    (x : OrHom.H 𝕜 G (Proper.Simplex G) j) :
    bostOrbitEquiv 𝕜 G j x = OrHom.terminalEquiv ((OrHom.collapse G (Proper.Simplex G)).map 𝕜 j x) :=
  rfl

/-- The complex and real ℓ¹ assembly maps for every discrete group, in every integer degree. -/
theorem bost_orbit (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (OrHom.assembly ℂ G j) ∧ Function.Bijective (OrHom.assembly ℝ G j) :=
  ⟨OrHom.assembly_bijective ℂ G j,OrHom.assembly_bijective ℝ G j⟩

/-- The same assembly on the geometric realization of the nerve of the poset
of nonempty finite subsets of G. -/
theorem bost_orbit_on_nerve (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (OrHom.nerveAssembly ℂ G j) ∧
    Function.Bijective (OrHom.nerveAssembly ℝ G j) :=
  ⟨OrHom.nerveAssembly_bijective_of_assembly (bost_orbit G j).1,
    OrHom.nerveAssembly_bijective_of_assembly (bost_orbit G j).2⟩

namespace Telescope
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type*} [Group G] {j : ℤ} {a : ℕ}

theorem assembly_bijective (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (assembly 𝕜 G j) :=
  assembly_bijective_of_assembly (OrHom.assembly_bijective 𝕜 G j)

theorem eventual_surjectivity (p : CubeAt 𝕜 G Pt j a) :
    ∃ b, ∃ h : a ≤ b, ∃ q : CubeAt 𝕜 G (Proper.Simplex G) j b,
      GenLoop.Homotopic (later h p) ((OrHom.collapse G (Proper.Simplex G)).loop q) :=
  lift_after (OrHom.collapse G (Proper.Simplex G)) (assembly_bijective 𝕜 G j).2 p

theorem eventual_injectivity (p q : CubeAt 𝕜 G (Proper.Simplex G) j a)
    (e : GenLoop.Homotopic ((OrHom.collapse G (Proper.Simplex G)).loop p)
      ((OrHom.collapse G (Proper.Simplex G)).loop q)) :
    ∃ b, ∃ h : a ≤ b, GenLoop.Homotopic (later h p) (later h q) :=
  detect_same (OrHom.collapse G (Proper.Simplex G)) (assembly_bijective 𝕜 G j).1 p q e

end Telescope

/-- Collapse induces an isomorphism on the direct limits of the ordinary homotopy groups. -/
theorem bost_directLimit (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (Telescope.assembly ℂ G j) ∧
    Function.Bijective (Telescope.assembly ℝ G j) :=
  ⟨Telescope.assembly_bijective ℂ G j,Telescope.assembly_bijective ℝ G j⟩

theorem TopK.assembly_bijective (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (TopK.assembly 𝕜 G j) :=
  TopK.assembly_bijective_of_collapse (Telescope.assembly_bijective 𝕜 G j)

/-- The assembly isomorphism, with target the topological K-group of the algebra. -/
def bostEquiv (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] (G : Type*) [Group G] (j : ℤ) :
    Telescope.Limit 𝕜 G (Proper.Simplex G) j ≃+ TopK.K 𝕜 (Ell1 G 𝕜) j :=
  AddEquiv.ofBijective (TopK.assembly 𝕜 G j) (TopK.assembly_bijective 𝕜 G j)

theorem bostEquiv_apply {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] {G : Type*} [Group G] {j : ℤ} {a : ℕ}
    (p : Telescope.CubeAt 𝕜 G (Proper.Simplex G) j a) :
    bostEquiv 𝕜 G j (Telescope.enter a p) = TopK.classOf (TopK.image p) :=
  TopK.assembly_enter p

/-- The Bost conjecture for discrete groups with real and complex coefficients. -/
theorem bost (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (TopK.assembly ℂ G j) ∧ Function.Bijective (TopK.assembly ℝ G j) :=
  ⟨TopK.assembly_bijective ℂ G j,TopK.assembly_bijective ℝ G j⟩

/-- The direct limit over the geometric realization of the nerve of finite subsets. -/
theorem bost_on_nerve (G : Type*) [Group G] (j : ℤ) :
    Function.Bijective (TopK.evaluate ℂ G (Proper.Flag.Nerve G) j) ∧
    Function.Bijective (TopK.evaluate ℝ G (Proper.Flag.Nerve G) j) :=
  ⟨TopK.nerve_bijective_of_assembly (bost G j).1,TopK.nerve_bijective_of_assembly (bost G j).2⟩

end Bost
