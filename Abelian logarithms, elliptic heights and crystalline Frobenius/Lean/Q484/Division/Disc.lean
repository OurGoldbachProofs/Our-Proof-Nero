import Q484.Division.DiscBudget
import Q484.Division.ClearIdeal
import Q484.Division.IdealBalls
import Q484.Division.ArchCost
import Q484.Local.FullBall
import Q484.Tensor.Centered

namespace Q484.Division
open NumberField Module Q484.Local Q484.Readout Q484.Criterion
variable {F : Type} [Field F] [NumberField F]

theorem discCover_of_fw (fw : complexBallApproximation F) : DiscCover F := by
  intro I hI b r hr hcost
  obtain ⟨d, hd, J, hJ, hmem, hn⟩ := clearFractionalIdeal I hI
  obtain ⟨s, rad, hrep, hlog, hcoset⟩ := idealBalls J hJ ((d : F) * b)
  obtain ⟨x, away, near, arch⟩ := fw.real s (fun _ => (d : F) * b) rad (fun _ => 0)
    (fun w => (d : ℝ) * (2 : ℝ) ^ r w.embedding.toRatAlgHom) hrep
    (fun w => by positivity) (by
      rw [arch_cost d hd r hr, ← Finset.sum_div, hlog]
      exact disc_budget I hI d hd J hn _ hcost)
  refine ⟨x / (d : F), (hmem _).mp ?_, ?_⟩
  · rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
    exact hcoset x away near
  · intro σ
    have ha := arch (InfinitePlace.mk σ.toRingHom)
    rw [Complex.ofReal_zero, sub_zero, InfinitePlace.norm_embedding_eq] at ha
    have hrr : r (InfinitePlace.mk σ.toRingHom).embedding.toRatAlgHom = r σ := by
      rcases InfinitePlace.embedding_mk_eq σ.toRingHom with he | he
      · rw [he]
        rfl
      · rw [he]
        exact hr σ
    rw [hrr] at ha
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), mul_comm]
    exact ha

theorem centeredDiscCover_of_fw (fw : complexBallApproximation F) : CenteredDiscCover F :=
  (Q484.Tensor.centered_iff_disc F).mpr (discCover_of_fw fw)

end Q484.Division
