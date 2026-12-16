import Q484.Main.SimultaneousLevel
import Q484.HeightGrid.TestCount
import Q484.Local.ReceivingAcceptance

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Main
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Q484.Scales

/-- Choose the exceptional count before the level, the incidence
constant and the varying number field. -/
theorem simultaneous_grid {K : Type} [Field K] [NumberField K]
    (place : Ideal (𝓞 K)) [place.IsMaximal] (n g : ℕ) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℕ, Fintype.card (Option (Fin n)) * g ≤ c ∧ ∀ C B : ℕ, ∀ᶠ m : ℕ in atTop,
      let N := m^k
      let q := ⌊(N:ℝ)^ε⌋₊
      let L := ⌈smoothR m^31⌉₊^2
      0 < q ∧ c ≤ L ∧ 3 * (L.choose (g+1) * (Fintype.card (Option (Fin n))*C)) < N^2 ∧
      3 * (L*L) < N ∧ (n+1)*(2*B)*q ≤ N^2 ∧
      ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F],
        Module.finrank K F ≤ N^(n^2+n+1) →
        3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
          Fintype.card (FullGrid (Fin n) N)) * L.choose c) < q^c := by
  obtain ⟨c,hc,sim⟩ := simultaneous_level hk hε hε' n g
    (1 + (n^2+n+1) + (n^2+n+1))
  refine ⟨c,by simpa only [Fintype.card_option,Fintype.card_fin] using hc,?_⟩
  intro C B
  filter_upwards [sim C B,eventually_ge_atTop (6 * Module.finrank ℚ K)] with m hm hK
  intro N q L
  obtain ⟨hq,hL,hinc,hrep,hfin,hall⟩ := hm
  refine ⟨hq,hL,by simpa only [Fintype.card_option,Fintype.card_fin] using hinc,hrep,hfin,?_⟩
  intro _ F _ _ _ hF
  exact hall _ (grid_test_count place n N (hK.trans (Nat.le_self_pow hk.ne' m)) hF)

end Q484.Main
