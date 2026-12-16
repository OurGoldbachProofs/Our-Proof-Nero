import Mathlib

namespace Q473Plus.Lie.Grid
open Matrix
variable {V L G : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [Field L] [Algebra V L] [IsFractionRing V L] {d : ℕ}

theorem primitive_eigen (A : G → Matrix (Fin d) (Fin d) V)
    (w : Fin d → L) (hw : w ≠ 0)
    (he : ∀ g, ∃ c : L, (A g).map (algebraMap V L) *ᵥ w = c • w) :
    ∃ u : Fin d → V, (∃ i, u i = 1) ∧ ∀ g, ∃ c : V, A g *ᵥ u = c • u := by
  classical
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hw
  change w k ≠ 0 at hk
  have pick (S : Finset (Fin d)) : ∃ i, w i ≠ 0 ∧
      ∀ j ∈ S, ∃ a : V, algebraMap V L a * w i = w j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨k,hk,by simp⟩
    | @insert j S _ ih =>
      obtain ⟨i,hi,h⟩ := ih
      by_cases hj : w j = 0
      · refine ⟨i,hi,?_⟩
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact ⟨0,by simp [hj]⟩
        · exact h l hl
      rcases ValuationRing.isInteger_or_isInteger V (w j / w i) with ⟨a,ha⟩ | ⟨a,ha⟩
      · refine ⟨i,hi,?_⟩
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact ⟨a,(eq_div_iff hi).mp ha⟩
        · exact h l hl
      · rw [inv_div,eq_div_iff hj] at ha
        refine ⟨j,hj,?_⟩
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact ⟨1,by simp⟩
        obtain ⟨b,hb⟩ := h l hl
        exact ⟨b*a,by rw [map_mul,mul_assoc,ha,hb]⟩
  obtain ⟨i,hi,h⟩ := pick Finset.univ
  choose u hu using fun j => h j (Finset.mem_univ j)
  have ui : u i = 1 := by
    apply IsFractionRing.injective V L
    apply mul_right_cancel₀ hi
    rw [hu,map_one,one_mul]
  refine ⟨u,⟨i,ui⟩,?_⟩
  intro g
  obtain ⟨c,hc⟩ := he g
  have eig (j : Fin d) : algebraMap V L ((A g *ᵥ u) j) = c * algebraMap V L (u j) := by
    apply mul_right_cancel₀ hi
    rw [mul_assoc c,hu]
    have hj := congrFun hc j
    simp only [mulVec,dotProduct,Matrix.map_apply,Pi.smul_apply,smul_eq_mul] at hj
    simp only [mulVec,dotProduct,map_sum,map_mul,Finset.sum_mul,mul_assoc,hu]
    exact hj
  refine ⟨(A g *ᵥ u) i,?_⟩
  funext j
  apply IsFractionRing.injective V L
  rw [Pi.smul_apply,smul_eq_mul,map_mul,eig,eig,ui,map_one,mul_one]

end Q473Plus.Lie.Grid
