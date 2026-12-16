import Q484.Signed.BernardiUniformMultiple
import Q484.Height.BernardiRegular

namespace Q484.Signed
open Filter Topology Q484.Height

theorem bernardi_cm_multiple {G M K : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] [Field K] [CharZero K]
    (loc : G →+ M) (log : K → K) (x : G → ℚ) (s : G → K)
    (h : G → K) (hh : BernardiNormalized (bernardiHeight log x s) h)
    (u : G →+ K) (l μ : K) (r : ℕ)
    {D : Type*} (val : G → D → K) (good : G → D → Prop)
    (near : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → ∃ d : D, good A d ∧
      val A d = (r : K) * (2 * log ((Nat.sqrt (x A).den : K) / s A)) + l * μ * (u A)^2) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ A : G, m • A ≠ 0 →
      ∃ d : D, good (m • A) d ∧ val (m • A) d =
        (m : K)^2 * ((r : K) * h A + l * μ * (u A)^2) := by
  obtain ⟨n,hn,all⟩ := bernardi_uniform_multiple loc _ h hh _ near
  refine ⟨n,hn,?_⟩
  intro m hm A ha
  obtain ⟨eq,hs⟩ := all m hm A
  obtain ⟨d,hg,hd⟩ := hs ha
  refine ⟨d,hg,?_⟩
  simp only [bernardiHeight,if_neg ha,Rat.cast_natCast] at eq
  rw [hd,eq,map_nsmul,nsmul_eq_mul]
  ring

end Q484.Signed
