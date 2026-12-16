import Q484.Compression.Blocks
import Q484.Compression.Taylor

namespace Q484.Compression

variable {G : Type*} [AddCommGroup G] {m : ℕ}

/-- Lines 698–700. On a retained frequency the coupling acts by a
column translation times the scalar evaluated at the coset representative. -/
theorem rectangleColumns_translate (nodes : AddChar G ℂ → Fin m → ℂ)
    (j j' : AddChar G ℂ × Fin m) (χ : AddChar G ℂ) (c delta : ℂ)
    (hχ : ∀ x, j'.1 x = j.1 x * χ x)
    (hnode : nodes j'.1 j'.2 = nodes j.1 j.2 + delta) (x : G) :
    truncatedProduct (fun i => rectangleColumns nodes (x,i) j)
      (fun i => c * χ x * delta ^ i.val / (i.val.factorial : ℂ)) =
    c • (fun i => rectangleColumns nodes (x,i) j') := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, rectangleColumns, Matrix.of_apply,
    taylorVandermonde_apply]
  rw [hχ x, hnode, ← taylorCoefficient_add, Finset.mul_sum, Finset.mul_sum,
    truncatedProduct]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkm : k < m := lt_of_le_of_lt
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) i.isLt
  rw [dif_pos hkm]
  ring

end Q484.Compression
