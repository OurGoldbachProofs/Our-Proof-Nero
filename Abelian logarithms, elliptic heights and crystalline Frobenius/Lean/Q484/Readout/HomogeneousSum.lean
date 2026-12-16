import Q484.Readout.WordDegree

namespace Q484.Readout

variable {d : ℕ}

theorem collectWords_degree_sum (a : (Σ n : ℕ, Fin n → Fin d) → ℂ)
    (z : Fin d → ℂ) (n : ℕ) :
    (∑' k : ↥((fun k : Fin d → ℕ => ∑ i, k i) ⁻¹' {n}),
      collectWords a k.val * ∏ i, z i ^ k.val i) =
      ∑ u : Fin n → Fin d, a ⟨n,u⟩ * ∏ j, z (u j) := by
  classical
  let s := Finset.univ.image (fun u : Fin n → Fin d => wordIndex ⟨n,u⟩)
  have hs (u : Fin n → Fin d) : wordIndex ⟨n,u⟩ ∈ s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hc (k : Fin d → ℕ) (hk : (∑ i, k i) = n) :
      collectWords a k = wordCoefficient (fun u : Fin n → Fin d => a ⟨n,u⟩) k := by
    subst n
    exact collectWords_eq_wordCoefficient a k
  let f := fun k : Fin d → ℕ => collectWords a k * ∏ i, z i ^ k i
  change (∑' k : ↥((fun k : Fin d → ℕ => ∑ i, k i) ⁻¹' {n}), f k.val) = _
  rw [tsum_subtype]
  unfold f
  refine (tsum_eq_sum (s := s) ?_).trans ?_
  · intro k hk
    by_cases he : (∑ i, k i) = n
    · rw [Set.indicator_of_mem (show k ∈ (fun l : Fin d → ℕ => ∑ i, l i) ⁻¹' {n} from he),
        hc k he, wordCoefficient]
      have hne (u : Fin n → Fin d) : wordIndex ⟨n,u⟩ ≠ k := fun h => hk (h ▸ hs u)
      simp [hne]
    · exact Set.indicator_of_notMem he _
  · refine Eq.trans ?_ (wordCoefficient_sum (fun u : Fin n → Fin d => a ⟨n,u⟩) s hs z)
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hk
    have he : (∑ i, wordIndex ⟨n,u⟩ i) = n := wordIndex_sum ⟨n,u⟩
    rw [Set.indicator_of_mem (show wordIndex ⟨n,u⟩ ∈
      (fun l : Fin d → ℕ => ∑ i, l i) ⁻¹' {n} from he), hc _ he]

theorem homogeneousSum (a : (Σ n : ℕ, Fin n → Fin d) → ℂ) (z : Fin d → ℂ)
    {x : ℂ} (hs : Summable (fun k => collectWords a k * ∏ i, z i ^ k i))
    (hx : HasSum (fun n => ∑ u : Fin n → Fin d, a ⟨n,u⟩ * ∏ j, z (u j)) x) :
    HasSum (fun k => collectWords a k * ∏ i, z i ^ k i) x := by
  have he := hs.hasSum.tsum_fiberwise (fun k => ∑ i, k i)
  rw [funext (collectWords_degree_sum a z)] at he
  exact (he.unique hx) ▸ hs.hasSum

end Q484.Readout


