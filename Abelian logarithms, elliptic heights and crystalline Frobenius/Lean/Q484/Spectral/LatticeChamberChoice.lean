import Q484.Spectral.SweepChamber

namespace Q484.Spectral

variable {r R : ℕ} {A : Type*} (P : A → FixedPorts r R)

theorem latticeChamberChoice (h : Fin r → ℝ)
    (hne : ∀ a, (P a).sites.Nonempty) (hinj : Function.Injective h) :
    Nonempty (PortChoice P h) := by
  classical
  choose star hmem hmax using fun a => Finset.exists_max_image (P a).sites h (hne a)
  refine ⟨⟨star, hmem, ?_⟩⟩
  intro a j hj hne'
  exact lt_of_le_of_ne (hmax a j hj) (fun he => hne' (hinj he))

variable {P} {h g : Fin r → ℝ}

theorem PortChoice.star_eq_of_order (c : PortChoice P h) (d : PortChoice P g)
    (ho : ∀ i j, h i < h j ↔ g i < g j) : c.star = d.star := by
  funext a
  by_contra hn
  exact (lt_asymm ((ho _ _).mp (c.largest a _ (d.mem a) (Ne.symm hn))))
    (d.largest a _ (c.mem a) hn)

end Q484.Spectral
