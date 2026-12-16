import Q484.Crystal.DefectLocalGalois

namespace Q484.Crystal
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

variable {p : ℕ} [Fact p.Prime] {α ι : Type}
    [MulAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) α] [DecidableEq α]
    (M : α → ι → Matrix (Fin 2) (Fin 2) ℂ_[p])
    (act : endoTransport (cpGalois (p := p)) M)
    (bounds : periodBounds (algebraicClosure ℚ ℂ_[p]) (endoEntries M))

include act bounds

theorem local_galois_period_escape (s : Finset α)
    (escape : ∀ x ∈ s, ∃ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, g • x ∉ s) :
    Algebra.trdeg (algebraicClosure ℚ ℂ_[p])
      (periodField (algebraicClosure ℚ ℂ_[p]) (endoEntries M) s) =
      ((3 * s.card : ℕ) : Cardinal) := by
  apply local_galois_period_full M act bounds
  rintro ⟨x,hx⟩
  obtain ⟨g,hg⟩ := escape x (by simpa using hx 1)
  exact hg (hx g)

theorem local_galois_moved_period (x : α)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (hg : g • x ≠ x) :
    Algebra.trdeg (algebraicClosure ℚ ℂ_[p])
      (IntermediateField.adjoin (algebraicClosure ℚ ℂ_[p]) (endoEntries M x)) = 3 := by
  have h := local_galois_period_escape M act bounds {x} (by
    intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨g, fun h => hg (Finset.mem_singleton.mp h)⟩)
  have he : (⋃ i ∈ ({x} : Finset α), endoEntries M i) = endoEntries M x := by
    ext z
    simp
  unfold periodField at h
  rw [he] at h
  simpa using h

end Q484.Crystal

