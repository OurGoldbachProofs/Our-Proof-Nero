import Q484.Height.BernardiLocalPair
import Q484.Height.BernardiLogValue

namespace Q484.JointCrystal
open Filter Topology Q484.Height Q484.Signed
set_option maxHeartbeats 2100000

theorem curveBoxBernardiPair {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M]
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] [Algebra ℚ_[p] K]
    (loc : G →+ M) (b h : G → ℚ_[p]) (hh : BernardiNormalized b h)
    (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p])
    (d σ : G → ℚ_[p]) (q : G →+ ℚ_[p]) (b₂ : ℤ)
    (near : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 →
      d A ≠ 0 ∧ σ A ≠ 0 ∧ b A = 2*(bernardiLogValue f (d A / σ A) - (b₂ : ℚ_[p])*q A^2/24)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ x y : G,
      m • x ≠ 0 → m • y ≠ 0 → m • (x+y) ≠ 0 → ∀ t : ℚ_[p],
      (m : K)^2 * heightPolar (algebraMap ℚ_[p] K ∘ h) x y =
        algebraMap ℚ_[p] K (bernardiLogValue f (d (m • (x+y))*σ (m • x)*σ (m • y) /
          (d (m • x)*d (m • y)*σ (m • (x+y)))) + t*q (m • y)) -
        algebraMap ℚ_[p] K t * algebraMap ℚ_[p] K (q (m • y)) -
        (b₂ : K)/12*algebraMap ℚ_[p] K (q (m • x))*algebraMap ℚ_[p] K (q (m • y)) := by
  obtain ⟨n,hn,all⟩ := bernardi_local_pair loc b h hh (bernardiLogValue f)
    (bernardiLogValue_mul f) d σ q b₂ near
  refine ⟨n,hn,?_⟩
  intro m hm x y hx hy hs t
  have eq := all m hm x y hx hy hs t _ rfl
  simpa only [heightPolar,Function.comp_apply,map_mul,map_pow,map_natCast,map_sub,map_div₀,
    map_add,map_intCast,map_ofNat] using congrArg (algebraMap ℚ_[p] K) eq

end Q484.JointCrystal
