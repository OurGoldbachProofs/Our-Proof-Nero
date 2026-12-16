import Q484.Smooth.GlobalSubboxBound
import Q484.Compression.Selections

namespace Q484.Upper
open Q484.Smooth Q484.Compression

theorem subboxProduct {α β : Type} [Fintype α] [Fintype β] {d k N J : ℕ}
    (e : Fin k ≃ α × β × Fin d) (side : ℕ) (hN : 0 < N) (hJ : 0 < J)
    (p : (α × β → JetIndex d J) × (Fin k → Fin N))
    (q : ↥(allSelections α (β × Fin d))) :
    ‖∏ j ∈ q.val, ((subboxOrigin e side p j : ℂ) + (subboxOffset e side p j : ℂ))‖ ≤
      ((N : ℝ) * J)^Fintype.card α := by
  classical
  have hv := (mem_allSelections _).mp q.property
  have hi : Function.Injective (fun j : ↥q.val => j.val.1) := by
    rintro ⟨⟨a,b⟩, hb⟩ ⟨⟨a',b'⟩, hb'⟩ ha
    change a = a' at ha
    subst a'
    exact Subtype.ext (Prod.ext rfl (hv a b b' hb hb'))
  have hc : q.val.card ≤ Fintype.card α := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hi
  have hbase : (1 : ℝ) ≤ (N : ℝ) * J := by
    exact_mod_cast (show 1 ≤ N * J from Nat.mul_pos hN hJ)
  rw [norm_prod]
  refine le_trans ?_ (pow_le_pow_right₀ hbase hc)
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro j _
  rw [← Int.cast_add]
  have he : subboxOrigin e side p j + subboxOffset e side p j =
      subboxOrigin e 1 p j := by simp [subboxOrigin, subboxOffset]
  rw [he]
  exact subboxOrigin_bound e 1 p j

end Q484.Upper
