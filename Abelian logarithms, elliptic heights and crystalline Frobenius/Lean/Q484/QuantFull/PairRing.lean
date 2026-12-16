import Mathlib

namespace Q484.QuantTheta
noncomputable section

private theorem pair_ultra {F : Type*} [NormedField F] [IsUltrametricDist F] (a b : F) :
    ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (a+b) b 0

/-- Integral pairs congruent up to a fixed absolute error at the receiving place. -/
def PairRing (F : Type*) [NormedField F] [IsUltrametricDist F]
    {ε : ℝ} (hε : 0 ≤ ε) : Subring (F × F) where
  carrier := {x | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1 ∧ ‖x.1 - x.2‖ ≤ ε}
  zero_mem' := by change ‖(0:F)‖ ≤ 1 ∧ ‖(0:F)‖ ≤ 1 ∧ ‖(0:F) - 0‖ ≤ ε; simp [hε]
  one_mem' := by change ‖(1:F)‖ ≤ 1 ∧ ‖(1:F)‖ ≤ 1 ∧ ‖(1:F) - 1‖ ≤ ε; simp [hε]
  neg_mem' := by
    rintro ⟨a,b⟩ ⟨ha,hb,h⟩
    change ‖-a‖ ≤ 1 ∧ ‖-b‖ ≤ 1 ∧ ‖-a - -b‖ ≤ ε
    rw [norm_neg,norm_neg,show -a - -b = -(a-b) by ring,norm_neg]
    exact ⟨ha,hb,h⟩
  add_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb,h⟩ ⟨hc,hd,g⟩
    change ‖a+c‖ ≤ 1 ∧ ‖b+d‖ ≤ 1 ∧ ‖a+c-(b+d)‖ ≤ ε
    rw [add_sub_add_comm]
    exact ⟨(pair_ultra _ _).trans (max_le ha hc), (pair_ultra _ _).trans (max_le hb hd),
      (pair_ultra _ _).trans (max_le h g)⟩
  mul_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb,h⟩ ⟨hc,hd,g⟩
    change ‖a*c‖ ≤ 1 ∧ ‖b*d‖ ≤ 1 ∧ ‖a*c-b*d‖ ≤ ε
    rw [norm_mul,norm_mul,show a*c-b*d = (a-b)*c + b*(c-d) by ring]
    refine ⟨(mul_le_of_le_one_right (norm_nonneg _) hc).trans ha,
      (mul_le_of_le_one_right (norm_nonneg _) hd).trans hb, ?_⟩
    refine (pair_ultra _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans h
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans g

namespace PairRing
variable (F : Type*) [NormedField F] [IsUltrametricDist F] {ε : ℝ} (hε : 0 ≤ ε)

def fst : PairRing F hε →+* F := (RingHom.fst F F).comp (PairRing F hε).subtype
def snd : PairRing F hε →+* F := (RingHom.snd F F).comp (PairRing F hε).subtype

variable {F}
def mk (a b : F) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖a-b‖ ≤ ε) :
    PairRing F hε := ⟨(a,b),ha,hb,hd⟩

@[simp] theorem fst_mk (a b : F) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖a-b‖ ≤ ε) :
    fst F hε (mk hε a b ha hb hd) = a := rfl
@[simp] theorem snd_mk (a b : F) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖a-b‖ ≤ ε) :
    snd F hε (mk hε a b ha hb hd) = b := rfl

theorem fst_norm (x : PairRing F hε) : ‖fst F hε x‖ ≤ 1 := x.property.1
theorem snd_norm (x : PairRing F hε) : ‖snd F hε x‖ ≤ 1 := x.property.2.1
theorem sub_norm (x : PairRing F hε) : ‖fst F hε x - snd F hε x‖ ≤ ε := x.property.2.2

end PairRing
end
end Q484.QuantTheta
