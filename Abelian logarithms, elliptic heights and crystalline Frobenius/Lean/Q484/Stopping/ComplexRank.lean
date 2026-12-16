import Q484.Stopping.Complexify
import Q484.Main.StageLattice

namespace Q484.Stopping
open Q484.Main Module

theorem complex_basis_span {κ ι : Type} [Fintype κ] [Fintype ι]
    (F : Set (κ → ℤ)) (b : Module.Basis ι ℤ (integralSolutions F)) :
    equationSpace ℂ F = Submodule.span ℂ
      (Set.range fun j => fun i => ((b j : κ → ℤ) i : ℂ)) := by
  let V := Submodule.span ℂ (Set.range fun j => fun i => ((b j : κ → ℤ) i : ℂ))
  apply le_antisymm
  · rw [equationSpace_complexify]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    rw [saturatedSpan F (integralSolutions F) (integralSolutions_iff F) b] at hv
    change (fun i => (v i : ℂ)) ∈ V
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      simp only [Rat.cast_intCast]
      exact Submodule.subset_span (Set.mem_range_self j)
    | zero =>
      simp only [Pi.zero_apply, Rat.cast_zero]
      exact V.zero_mem
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply,Rat.cast_add]
      exact V.add_mem hx hy
    | smul a x _ hx =>
      simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul]
      exact V.smul_mem (a : ℂ) hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (integralSolutions_complex F _).mp (b j).property

theorem complex_rank_le_integral {κ : Type} [Fintype κ] (F : Set (κ → ℤ)) :
    finrank ℂ (equationSpace ℂ F) ≤ finrank ℤ (integralSolutions F) := by
  classical
  let b := Module.Free.chooseBasis ℤ (integralSolutions F)
  rw [complex_basis_span F b, Module.finrank_eq_card_basis b,
    ← Fintype.range_linearCombination]
  simpa using LinearMap.finrank_range_le (Fintype.linearCombination ℂ
    (fun j => fun i => ((b j : κ → ℤ) i : ℂ)))

end Q484.Stopping
