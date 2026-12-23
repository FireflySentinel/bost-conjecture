module

public import Bost.An.Conn.TracePair

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn.Par
open Var
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} {p : Par L f}
  {b : ℤ → H} {v : Path} {n : ℕ}

def trC (p : Par L f) := 4*p.trSize*p.pointC

def trMat (p : Par L f) (n : ℕ) (b : ℤ → H) (v : Path) (s : ℝ) (i j : ℤ) :=
  -((n:ℝ)^(9/8:ℝ)) * cenM p.cF (p.endE n) v b s i j

namespace Adm
theorem trRep (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s₀ : ℝ) :
    Nonempty (Rep.{0} (Icc s₀ (s₀+9)) (fun _ => p.trC*(n:ℝ)^(9/8:ℝ)) 121 (p.trMat n b v)) := by
  let : MeasurableSpace H := ⊤
  let : MeasurableSingletonClass H := ⟨fun _ => trivial⟩
  obtain ⟨S,hS⟩ := J_labels (E := p.endE n) p.cF hb
  let T : Finset H := S
  have ht : p.labels n b v T := fun l u o ho => hS l v u o ho
  have hd : 1 ≤ p.trSize := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hd' : 0 < p.trSize := zero_lt_one.trans_le hd
  let c := √((n:ℝ)^(9/8:ℝ)*p.trSize)
  let w := -(p.trSize)⁻¹
  have he : c^2 = (n:ℝ)^(9/8:ℝ)*p.trSize := Real.sq_sqrt (by positivity)
  have hX := hn.trCol_norm hb hv ht s₀ c
  refine ⟨⟨(Bool × T) × ℝ,Sheet.vol (Bool × T),p.trCol n b v T s₀ c,
    fun s => trKer (active p n b v T s) s₀ w s,?_,?_,?_⟩⟩
  · intro i
    refine ⟨(hX i).1,(hX i).2.trans (le_of_eq ?_)⟩
    rw [he,trC]; ring
  · intro s hs
    have h := trKer_norm (active p n b v T s) w hs
    refine ⟨h.1,h.2.trans ?_⟩
    have ht' := mul_le_mul_of_nonneg_right (hn.active_le hb hv T s) (sq_nonneg w)
    have hw : p.trSize*w^2 = p.trSize⁻¹ := by unfold w; field_simp
    exact mul_le_of_le_one_left (by norm_num)
      (ht'.trans (hw.le.trans (inv_le_one_of_one_le₀ hd)))
  · intro s hs i j
    have hh := hn.trPair hb ht hs c w (fun i => (hX i).1)
    rw [hh,hh,trMat,hn.cenM_sum hb ht,he]
    unfold w
    field_simp
    ring

end Adm
end Bost.An.Cn.Par
