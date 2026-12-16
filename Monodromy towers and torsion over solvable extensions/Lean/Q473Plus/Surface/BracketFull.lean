import Q473Plus.Surface.BracketAction
import Q473Plus.Surface.BracketBounds
import Q473Plus.Surface.BracketGenerate

namespace Q473Plus.Surface
open Matrix
variable {R : Type*} [CommRing R] [IsDomain R]

def traceLie (D : R) (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ∀ X Y, surfaceTrace D (M *ᵥ X) Y + surfaceTrace D X (M *ᵥ Y) = 0

theorem traceLie_coords (D : R) (h₂ : IsUnit (2 : R)) (hD : IsUnit D)
    {M : Matrix (Fin 4) (Fin 4) R} (h : traceLie D M) :
    M 1 1 = -(M 0 0) ∧ M 3 3 = -(M 2 2) ∧ M 0 2 = -(D*M 3 1) ∧
    M 0 3 = D*M 2 1 ∧ M 1 2 = D*M 3 0 ∧ M 1 3 = -(D*M 2 0) := by
  have raw (i j : Fin 4) :
      ((M 0 i * (Pi.single j 1 : Fin 4 → R) 1 + D*M 2 i*(Pi.single j 1 : Fin 4 → R) 3) -
        ((Pi.single j 1 : Fin 4 → R) 0 * M 1 i + D*(Pi.single j 1 : Fin 4 → R) 2*M 3 i)) +
      (((Pi.single i 1 : Fin 4 → R) 0 * M 1 j + D*(Pi.single i 1 : Fin 4 → R) 2*M 3 j) -
        (M 0 j*(Pi.single i 1 : Fin 4 → R) 1 + D*M 2 j*(Pi.single i 1 : Fin 4 → R) 3)) = 0 := by
    have e := h (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one,mulVec_single_one,surfaceTrace,surfaceTrace,← mul_add] at e
    exact mul_left_cancel₀ h₂.ne_zero (e.trans (mul_zero _).symm)
  have A := raw 0 1
  have B := raw 2 3
  have C := raw 1 2
  have E := raw 1 3
  have F := raw 0 2
  have G := raw 0 3
  simp [Pi.single_apply] at A B C E F G
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination A
  · apply mul_left_cancel₀ hD.ne_zero
    linear_combination B
  · linear_combination -C
  · linear_combination -E
  · linear_combination F
  · linear_combination G

set_option maxHeartbeats 1400000 in
theorem traceLie_decomposition (D q : R) (hq : 2*q = 1) (hD : IsUnit D)
    {M : Matrix (Fin 4) (Fin 4) R} (h : traceLie D M) :
    M = linMat D 1 0 (q*(M 0 0+M 2 2)) (q*(M 0 1+M 2 3)) (q*(M 1 0+M 3 2)) +
      linMat D 0 1 (q*(M 2 0-M 3 1)) (M 2 1) (M 3 0) +
      semiMat D (q*(M 0 0-M 2 2)) (q*(M 0 1-M 2 3)) (q*(M 1 0-M 3 2)) (q*(M 2 0+M 3 1)) := by
  obtain ⟨A,B,C,E,F,G⟩ := traceLie_coords D (isUnit_iff_exists_inv.mpr ⟨q,hq⟩) hD h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linMat,semiMat,A,B,C,E,F,G]
  all_goals first
    | ring1
    | linear_combination -M 0 0*hq
    | linear_combination -M 0 1*hq
    | linear_combination -M 1 0*hq
    | linear_combination M 0 0*hq
    | linear_combination D*M 3 1*hq
    | linear_combination D*M 2 0*hq
    | linear_combination -M 2 0*hq
    | linear_combination -M 3 1*hq
    | linear_combination -M 2 2*hq
    | linear_combination -M 2 3*hq
    | linear_combination -M 3 2*hq
    | linear_combination M 2 2*hq

theorem surface_reference_iff (D : R) (h₂ : IsUnit (2 : R)) (hD : IsUnit D)
    {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ surfaceF D 1 1 1 0 ↔ traceLie D M := by
  refine ⟨fun hm => surfaceTrace_lie D 1 1 1 0 hm,?_⟩
  intro h
  obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp h₂
  rw [traceLie_decomposition D q hq hD h]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact lin_main_mem D 1 1 1 0 _ _ _
    · simpa using lin_mem D 1 1 1 0 0 0 1 (q*(M 2 0-M 3 1)) (M 2 1) (M 3 0)
  · simpa using semi_mem D 1 1 1 0 (q*(M 0 0-M 2 2)) (q*(M 0 1-M 2 3))
      (q*(M 1 0-M 3 2)) (q*(M 2 0+M 3 1))

theorem surface_contains_traceLie (D t c a b : R) (h₂ : IsUnit (2 : R)) (hD : IsUnit D)
    (hc : c ∣ t) {M : Matrix (Fin 4) (Fin 4) R} (h : traceLie D M) :
    t^2 • M ∈ surfaceF D t c a b :=
  surface_bound_below D t c a b hc ⟨M,(surface_reference_iff D h₂ hD).mpr h,rfl⟩

end Q473Plus.Surface
