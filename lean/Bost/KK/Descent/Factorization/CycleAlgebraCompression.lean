module

public import Bost.KK.Descent.Factorization.CycleAlgebraCompressionCore

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c

set_option backward.isDefEq.respectTransparency false

local instance cycleCompressionFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleCompressionNormedAlgebraReal : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleCompressionStarModuleReal : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

section Abstract

variable {U R : Type*} [NonUnitalRing U] [StarRing U] [Ring R] [StarRing R]

structure CompressionRelations (l r : U → U) : Prop where
  left_idem : ∀ a, l (l a) = l a
  right_idem : ∀ a, r (r a) = r a
  left_right : ∀ a, l (r a) = r (l a)
  left_mul : ∀ a b, l (a*b) = l a*b
  right_mul : ∀ a b, r (a*b) = a*r b
  balanced : ∀ a b, r a*b = a*l b
  star_left : ∀ a, star (l a) = r (star a)
  star_right : ∀ a, star (r a) = l (star a)

theorem compressionRelations (e : U →ₙ+* R) (he : Function.Injective e)
    (hs : ∀ b, e (star b) = star (e b)) (p : R) (hp : p*p=p) (hps : star p=p)
    (l r : U → U) (hl : ∀ b, e (l b)=p*e b) (hr : ∀ b, e (r b)=e b*p) :
    CompressionRelations l r where
  left_idem a := he (by rw [hl,hl,← mul_assoc,hp])
  right_idem a := he (by rw [hr,hr,mul_assoc,hp])
  left_right a := he (by rw [hl,hr,hr,hl,mul_assoc])
  left_mul a b := he (by rw [hl,map_mul,map_mul,hl,mul_assoc])
  right_mul a b := he (by rw [hr,map_mul,map_mul,hr,mul_assoc])
  balanced a b := he (by rw [map_mul,map_mul,hr,hl,mul_assoc])
  star_left a := he (by rw [hs,hl,star_mul,hps,hr,hs])
  star_right a := he (by rw [hs,hr,star_mul,hps,hl,hs])

end Abstract

private def ambientEmbed : A →ₙ+*
    (↥((Matrix2.E X).hilbert.adjointable) × ↥D) where
  toFun a := (a.val.1.val,a.val.2)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem ambientEmbed_injective : Function.Injective (ambientEmbed c hc) := by
  intro a b h
  change (a.val.1.val,a.val.2) = (b.val.1.val,b.val.2) at h
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst h)
  · exact congrArg (fun p : ↥((Matrix2.E X).hilbert.adjointable) × ↥D => p.2) h

private def cornerProjection : ↥((Matrix2.E X).hilbert.adjointable) × ↥D :=
  (Matrix2.projection X,P)

private theorem cornerProjection_sq : cornerProjection c * cornerProjection c = cornerProjection c :=
  Prod.ext (Matrix2.projection_square X) (evenProjection_sq c)

private theorem cornerProjection_star : star (cornerProjection c) = cornerProjection c :=
  Prod.ext (Matrix2.projection_star X) (evenProjection_star c)

private theorem embed_left (a : A) :
    ambientEmbed c hc (cycleLeftCLM c hc a) = cornerProjection c * ambientEmbed c hc a := rfl

private theorem embed_right (a : A) :
    ambientEmbed c hc (cycleRightCLM c hc a) = ambientEmbed c hc a * cornerProjection c := rfl

theorem cycleCompressionRelations : CompressionRelations (cycleLeftCLM c hc) (cycleRightCLM c hc) :=
  compressionRelations (ambientEmbed c hc) (ambientEmbed_injective c hc) (fun _ => rfl)
    (cornerProjection c) (cornerProjection_sq c) (cornerProjection_star c)
    (cycleLeftCLM c hc) (cycleRightCLM c hc) (embed_left c hc) (embed_right c hc)

end Bost.KK.Factorization
