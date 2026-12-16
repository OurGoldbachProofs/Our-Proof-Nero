import Q484.Rank.KernelFraction
import Q484.Rank.KernelLimit

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj Classical

theorem kernel_log {K L : Type} [Field K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    {ρ : Type} [Fintype ρ] (D : E.parameters ρ) (hD : E.goodParameters D)
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (log : E.points →+ (ρ → L)) (hn : E.normalizedLog p D log)
    (x : E.points) (hx : E.project (fieldSource K) x = 0) :
    ∃ c : ρ → K, log x = algebraMap K L ∘ c := by
  obtain ⟨n, hn', ht⟩ := hn x
  have hcoord (i : ρ) : ∃ c : K, log x i = algebraMap K L c := by
    obtain ⟨a,b,ha,hb,hf⟩ := kernel_fraction E D hD x hx i
    refine kernel_limit p hp hc a b ha hb n hn' (log x i)
      (fun m => E.parameterValues (L := L) D (m • x) i) ?_ ?_
    · intro m hm
      obtain ⟨hy, he⟩ := hf m hm
      rw [VectorExtension.parameterValues, dite_eq_left hy, he]
    · have hi := (tendsto_pi_nhds.mp (ht 1 Nat.one_pos)) i
      simpa only [one_mul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, mul_smul] using hi
  choose c hc' using hcoord
  exact ⟨c, funext hc'⟩

end Q484.Rank
