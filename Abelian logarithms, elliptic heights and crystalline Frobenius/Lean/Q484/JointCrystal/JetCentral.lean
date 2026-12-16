import Q484.JointCrystal.JetSample

namespace Q484.JointCrystal
open Matrix Q484.Crystal
noncomputable section

variable {ι κ K : Type} [Field K]

/-- The central increment of §7.3. The two maps select the ordered
pair indexing a central coordinate, including diagonal pairs. -/
def centralCross (i j : κ → ι) (χ q : ι → K) : Cross ι κ K where
  toFun v t := -χ (j t) * v (i t, 0) + q (j t) * v (i t, 1)
  map_add' v w := by funext t; simp; ring
  map_smul' a v := by funext t; simp; ring

def scaledMarks (n₀ : K) (l : ι → Fin 2 → K) (g : κ → K) : MarkIndex ι κ → K
  | .inl (i, a) => -n₀ * l i a
  | .inr t => -n₀ * g t

theorem jetMap_log (B : Matrix (Fin 2) (Fin 2) K) (n₀ : K)
    (l : ι → Fin 2 → K) (g : κ → K) (c : Cross ι κ K) (x : Col ι κ → K)
    (i : ι) (a : Fin 2) :
    jetMap B (scaledMarks n₀ l g) c x (.log i a) =
      (B *ᵥ (fun b => x (.log i b) - n₀ * x .scalar * l i b)) a := by
  simp [jetMap, scaledMarks, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem jetMap_center (B : Matrix (Fin 2) (Fin 2) K) (n₀ : K)
    (l : ι → Fin 2 → K) (g : κ → K) (i j : κ → ι) (χ q : ι → K)
    (x : Col ι κ → K) (t : κ) :
    jetMap B (scaledMarks n₀ l g) (centralCross i j χ q) x (.center t) =
      x (.center t) - χ (j t) * x (.log (i t) 0) + q (j t) * x (.log (i t) 1)
        - n₀ * x .scalar * g t := by
  simp [jetMap, scaledMarks, centralCross, logPart]
  ring

end
end Q484.JointCrystal
