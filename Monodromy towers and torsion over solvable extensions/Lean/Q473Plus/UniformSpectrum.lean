import Q473Plus.FilteredPrimary

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Filter
variable {g d p : ℕ}

theorem spectrum_bound_of_local (i : Member g d) (law : LocalSpectrum i.variety p) :
    ∃ n, SpectrumBound i p n := by
  unfold LocalSpectrum at law
  rw [i.dimension] at law
  obtain ⟨a,r,b,q,hq,hb,ha,hr,he⟩ := law
  obtain ⟨m,hm⟩ := eventually_atTop.1 he
  refine ⟨max m (max q (Finset.univ.sup (fun t => (r t).den))), a,r,b,q,hq,
    (le_max_left _ _).trans (le_max_right _ _),hb,ha,?_,?_⟩
  · intro j
    exact ⟨hr j, (Finset.le_sup (f := fun t => (r t).den) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  · exact fun k hk => hm k ((le_max_left _ _).trans hk)

theorem uniform_spectrum_on_support (fin : FilteredFiniteness g d) (S : Finset ℕ)
    (law : ∀ i : Member g d, ∀ p ∈ S, LocalSpectrum i.variety p) :
    ∃ n, ∀ i : Member g d, ∀ p ∈ S, SpectrumBound i p n := by
  classical
  obtain ⟨T,hT,rep⟩ := fin
  letI := hT.fintype
  choose c h using (fun j : T => fun p : ↥S => spectrum_bound_of_local j.val (law j.val p p.property))
  refine ⟨Finset.univ.sup (fun j => Finset.univ.sup (c j)),?_⟩
  intro i p hp
  obtain ⟨j,hj,⟨e⟩⟩ := rep i
  apply (h ⟨j,hj⟩ ⟨p,hp⟩).transfer _ e
  exact (Finset.le_sup (f := c ⟨j,hj⟩) (Finset.mem_univ (⟨p,hp⟩ : ↥S))).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup (c j)) (Finset.mem_univ (⟨j,hj⟩ : T)))

end Q473Plus

