import Q484.Height.BernardiLocalPair
import Q484.Height.BernardiRegular
import Q484.Height.PairGrid

namespace Q484.Height
open Filter Topology
noncomputable section

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M]
    {K I : Type} [Field K] [CharZero K] [LinearOrder I]

def bernardiGridHeight (h : G → K) (P : I → G) (z : Sym2 I) : K :=
  heightPolar h (P ((pairIndexEquiv I).symm z).val.1) (P ((pairIndexEquiv I).symm z).val.2)

theorem bernardiGridHeight_apply (h : G → K) (P : I → G) (j : PairIndex I) :
    bernardiGridHeight h P (pairIndexEquiv I j) = heightPolar h (P j.val.1) (P j.val.2) := by
  simp only [bernardiGridHeight, Equiv.symm_apply_apply]

theorem bernardiGridHeight_mk {b h : G → K} (hh : BernardiNormalized b h)
    (P : I → G) (i j : I) : bernardiGridHeight h P s(i,j) = heightPolar h (P i) (P j) := by
  have he : s(((pairIndexEquiv I).symm s(i,j)).val.1,
      ((pairIndexEquiv I).symm s(i,j)).val.2) = s(i,j) :=
    (pairIndexEquiv I).apply_symm_apply _
  unfold bernardiGridHeight
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,hh.polar.1]

def bernardiGridMark (log : K → K) (x : G → ℚ) (σ : G → K) (q : G →+ K)
    (P : I → G) (m : ℕ) (t : I → K) (j : PairIndex I) : K :=
  let d := fun A : G => (Nat.sqrt (x A).den : K)
  let X := P j.val.1
  let Y := P j.val.2
  log (d (m • (X+Y))*σ (m • X)*σ (m • Y) /
      (d (m • X)*d (m • Y)*σ (m • (X+Y)))) + t j.val.1*q (m • Y)

/-- The common multiple works for all marked points and their pairwise sums.
The denominator is taken on the original rational model. -/
theorem bernardi_grid_formula (F : Type) [Field F] [CharZero F] [Algebra F K]
    (loc : G →+ M) (log : K → K) (mulLog : ∀ a b, a ≠ 0 → b ≠ 0 → log (a*b) = log a + log b)
    (x : G → ℚ) (s h : G → K) (hh : BernardiNormalized (bernardiHeight log x s) h)
    (q : G →+ K) (b₂ : ℤ) (σ E : G → K)
    (near : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 →
      σ A ≠ 0 ∧ E A ≠ 0 ∧ s A = σ A * E A ∧ log (E A) = (b₂ : K)*q A^2/24)
    (P : I → G)
    (nt : ∀ m : ℕ, 0 < m → ∀ i j, m • P i ≠ 0 ∧ m • (P i + P j) ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m → ∀ (t : I → K) (j : PairIndex I),
      algebraMap F K ((m : F)^2) * bernardiGridHeight h P (pairIndexEquiv I j) =
        bernardiGridMark log x σ q P m t j - t j.val.1 * (algebraMap F K (m : F) * q (P j.val.2)) -
        algebraMap F K ((b₂ : F)/12) * (algebraMap F K (m : F) * q (P j.val.1)) *
          (algebraMap F K (m : F) * q (P j.val.2)) := by
  classical
  let d := fun A : G => (Nat.sqrt (x A).den : K)
  have hb : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 →
      d A ≠ 0 ∧ σ A ≠ 0 ∧ bernardiHeight log x s A =
        2*(log (d A / σ A) - (b₂ : K)*q A^2/24) := by
    filter_upwards [near] with A ha hn
    obtain ⟨hs,he,eq,hl⟩ := ha hn
    have hd : d A ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sqrt_pos.mpr (x A).den_pos).ne'
    refine ⟨hd,hs,?_⟩
    simp only [bernardiHeight,if_neg hn,Rat.cast_natCast,eq]
    exact bernardi_correction log mulLog _ _ _ _ _ hd hs he hl
  obtain ⟨n,hn,H⟩ := bernardi_local_pair loc _ h hh log mulLog d σ q b₂ hb
  refine ⟨n,hn,?_⟩
  intro m hm hd t j
  obtain ⟨hx,hs⟩ := nt m hm j.val.1 j.val.2
  have hy := (nt m hm j.val.2 j.val.1).1
  simpa only [bernardiGridHeight_apply,map_pow,map_natCast,map_div₀,map_intCast,map_ofNat,
    map_nsmul,nsmul_eq_mul] using
    H m hd _ _ hx hy hs (t j.val.1) (bernardiGridMark log x σ q P m t j) rfl

end
end Q484.Height
